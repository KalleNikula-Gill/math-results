import ctypes as c
import os, ctypes.util
Z=c.CDLL(os.environ.get('Z3_LIBRARY') or ctypes.util.find_library('z3') or 'libz3.so.4')
def fn(n,rest,*arg):
 f=getattr(Z,n);f.restype=rest;f.argtypes=arg;return f
P=c.c_void_p;S=c.c_char_p
mkc=fn('Z3_mk_config',P);mkctx=fn('Z3_mk_context',P,P);df=fn('Z3_del_config',None,P);dy=fn('Z3_del_context',None,P);evals=fn('Z3_eval_smtlib2_string',S,P,S)
def query(src):
 cn=mkc();ct=mkctx(cn);df(cn);out=evals(ct,src.encode()).decode();dy(ct);return out
if __name__=='__main__':print(query('(declare-const x Int)(assert (= x 4))(check-sat)(get-value (x))'))
