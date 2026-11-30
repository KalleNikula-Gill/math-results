"""Deterministic, wordless comparison of the exact 114-triangle boards."""
from contextlib import redirect_stdout
import io
from itertools import combinations
from math import sqrt
from pathlib import Path
with redirect_stdout(io.StringIO()):
    from verify import boards, verts

def coord(v):
    x,y=v
    return (x+y/2,-y*sqrt(3)/2)

def outline(board):
    edges={}
    for cell in board:
        for e in combinations(verts(cell),2):
            e=tuple(sorted(e)); edges[e]=edges.get(e,0)+1
    return [e for e,c in sorted(edges.items()) if c==1]

def fmt(p):
    return ' '.join(f'{x:.4f}' for x in p)
out=['<svg xmlns="http://www.w3.org/2000/svg" width="1580" height="480" viewBox="0 0 50 15.2">','<rect x="0" y="0" width="50" height="15.2" fill="#101723"/>']
for i,(board,fill,line) in enumerate(zip(boards,('#41cabe','#f59476'),('#baf5ec','#ffd6bf'))):
    xs=[coord(v)[0] for c in board for v in verts(c)]
    mid=(min(xs)+max(xs))/2
    out.append(f'<g transform="translate({25-mid:.4f} {4.1+7*i:.4f})">')
    for c in sorted(board):
        out.append(f'<polygon points="{" ".join(fmt(coord(v)) for v in verts(c))}" fill="{fill}" stroke="#101723" stroke-width=".033"/>')
    for e in outline(board):
        out.append(f'<path d="M {fmt(coord(e[0]))} L {fmt(coord(e[1]))}" fill="none" stroke="{line}" stroke-width=".085" stroke-linecap="round"/>')
    out.append('</g>')
out.append('</svg>')
Path(__file__).with_name('boards.svg').write_text('\n'.join(out)+'\n')
