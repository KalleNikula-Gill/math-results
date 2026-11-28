"""Audit each move constructed in the proof via explicit boundary-letter deletion."""
from itertools import groupby
from sys import argv


def runs(w):
    lengths = [len(list(g)) for _, g in groupby(w)]
    return list(zip(lengths[::2], lengths[1::2]))


def left(block):
    a, b = block
    return a == 1 and b % 2 == 1


def right(block):
    a, b = block
    return b == 1 and a % 2 == 1


def counts(bs):
    l = r = 0
    for b in bs:
        if not left(b):
            break
        l += 1
    for b in reversed(bs):
        if not right(b):
            break
        r += 1
    return l, r


def value_f(w):
    bs = runs(w)
    l, r = counts(bs)
    return min(len(bs), l+r)


def trans(w):
    return w[::-1].translate(str.maketrans("HV", "VH"))


def delete(w, pos):
    x = w[pos]
    w = w[:pos] + w[pos+1:]
    return w.rstrip("H") if x == "V" else w.lstrip("V")


def odd_choice(w):
    assert len(w)%2 == 1
    bs = runs(w)
    l,r = counts(bs)
    k = len(bs)
    assert l+r < k
    if (l+r)%2:
        if not l:
            return len(w)-1-odd_choice(trans(w))
        a,b = bs[l-1]
        assert a == 1 and b%2
        c,d = bs[l]
        if b == 1 and k-l-r == 1 and c%2 == 0 and d == 1:
            # Exceptional central block: reduce its H run instead.
            return sum(sum(z) for z in bs[:l])
        return sum(sum(z) for z in bs[:l])-1
    j = next(i for i,z in enumerate(bs) if sum(z)%2)
    a,b = bs[j]
    start = sum(sum(z) for z in bs[:j])
    if a>1 and b>1:
        return start if a%2 else start+a
    if b == 1:
        mirrored = trans(w)
        # Use the mirrored designated block so an even run is never followed
        # by a recursion that mirrors it back.
        return len(w)-1-thin_choice(mirrored,k-1-j)
    return thin_choice(w,j)


def thin_choice(w,j):
    bs = runs(w)
    l,_ = counts(bs)
    a,b=bs[j]
    assert a==1 and b%2==0
    start = sum(sum(z) for z in bs[:j])
    if j != l:
        return start
    if value_f(delete(w,start))%2==0:
        return start
    return start+1


def words(n):
    for x in range(1 << (n-2)):
        yield "H"+format(x,f"0{n-2}b").translate(str.maketrans("01","HV"))+"V"


odd_checked=0
for n in range(3,int(argv[1])+1,2):
    for w in words(n):
        y=delete(w,odd_choice(w))
        assert len(y)%2 == 0 and value_f(y)%2 == 0, (w,y)
        odd_checked+=1
print(f"Verified explicit winning move on {odd_checked:,} odd words.")
