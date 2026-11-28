"""Replay the odd-cycle proof, working from clean source and regenerated inputs."""
from pathlib import Path
import os, subprocess, sys, tempfile

ROOT = Path(__file__).resolve().parent
SRC = ROOT / 'math_research'
sys.path.insert(0, str(SRC))
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def run(args, capture=False):
    print('+', ' '.join(map(str,args)), flush=True)
    return subprocess.run(list(map(str,args)), check=True, cwd=ROOT, text=True,
                          stdout=subprocess.PIPE if capture else None).stdout

def main(tasks):
    if tasks == ['all']:
        tasks = ['lower', 'adjacent', 'large', 'small', 'boxes', 'prices']
    require(sys.flags.optimize == 0, 'Run ordinary Python without -O: some source checkers use assertions.')
    require(not os.environ.get('PYTHONOPTIMIZE'), 'Unset PYTHONOPTIMIZE before running.')
    with tempfile.TemporaryDirectory(prefix='odd-cycles-') as tmpdir:
        tmp = Path(tmpdir)
        for mode in tasks:
            if mode == 'lower':
                run([sys.executable, SRC/'odd_cert.py'])
            elif mode == 'adjacent':
                from adjacent_check import instance
                from improve_slack import more
                from smtcheck import query
                for case in ['M','one-low','one-half','one-full','two-low','two-half','two-large']:
                    for label, text in [('ordinary',instance(case)), ('one-third bonus',more(case,3))]:
                        result = query(text).strip()
                        print(case, label, result, flush=True)
                        require(result == 'unsat', 'Purse lemma not verified')
            elif mode == 'large':
                run([sys.executable, SRC/'cutoff.py'])
            elif mode == 'small':
                exe = tmp/'losers'
                run([os.environ.get('CXX','g++'), '-std=c++17','-O3', SRC/'losers.cpp','-o',exe])
                for N,t in zip([3,5,7,9,11],[4,8,17,37,77]):
                    rows = run([exe,N],True).splitlines()
                    s,count = map(int,rows[-1].split()[:2])
                    require((s,count) == (t,0) and int(rows[-2].split()[1])>0, 'Unexpected small terminal layers')
                    print('C',N,'stack =',t,flush=True)
            elif mode == 'boxes':
                exe = tmp/'boxunion'
                run([os.environ.get('CXX','g++'), '-std=c++17', '-O3', SRC/'boxunion.cpp','-o',exe])
                gen = tmp/'inputs'
                run([sys.executable, SRC/'direct_box_data.py',gen,6,7,8,9])
                for n in [6,7,8,9]:
                    ip = gen/f'allbun{n}.txt'
                    cap = gen/f'bcap{n}.txt'
                    ids = {int(row.split()[0]) for row in ip.read_text().splitlines()}
                    require(ids == set(range(26)), 'Unexpected regenerated bin IDs')
                    rows = [row.split() for row in run([exe,n,ip,cap],True).splitlines()]
                    require(len(rows) == len(ids) and {int(a[0]) for a in rows} == ids and
                            all(a[1] == 'OK' for a in rows), 'Some generated bins not fully verified')
                    print(n,len(ids),sum(int(a[3]) for a in rows),'nodes',
                          sum(int(a[-1]) for a in rows),'exact leaves',flush=True)
            elif mode == 'prices':
                for script,ns in [('geom_linear.py',[10,11]),('profile_cert.py',list(range(12,21)))]:
                    out = run([sys.executable, SRC/script,*ns],True)
                    print(out,flush=True)
                    require([int(a.split()[1]) for a in out.splitlines() if a.startswith('PROVED ')] == ns,
                            'At least one size lacks a complete price certificate')
            else:
                raise ValueError('Unknown verifier: ' + mode)
    print('Requested verification steps completed.', flush=True)

if __name__ == '__main__':
    main(sys.argv[1:] or ['all'])
