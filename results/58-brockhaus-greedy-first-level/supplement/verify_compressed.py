#!/usr/bin/env python3
"""Compressed integer descent for A123721; no expansion at huge indices."""

def value(n):
    if n==1:return 1
    if n==2:return 0
    x=n-3
    g=0
    while x >= 3 << g:
        x-=3<<g;g+=1
    w=1<<g
    a=1
    if x>=w:a=2;x-=w
    while g:
        w=1<<(g-1)
        h=(a-1)*w
        if x<h:a=1;x%=w
        else:a+=1;x-=h
        g-=1
    assert 0<=x<a
    return a-1-x

def block_max(a,g,l):
    assert 0<=l<=a<<g
    best=-1
    while l and g:
        w=1<<(g-1)
        head=(a-1)*w
        if l>=head:
            if head:best=max(best,g-1)
            l-=head;a+=1
        else:
            if l>=w:return max(best,g-1)
            a=1
        g-=1
    return max(best,a-1) if l else best

def prefix_max(n):
    if n<=2:return 1
    l=n-2
    g=0
    best=1
    while l>=(3<<g):
        l-=3<<g
        best=max(best,g+1)
        g+=1
    w=1<<g
    return max(best,block_max(1,g,min(l,w)),block_max(2,g,max(l-w,0)))

def check_direct(limit):
    occupied={1}
    j=2
    best=1
    for n in range(2,limit+1):
        j=max(n,j)
        while j in occupied:j+=1
        occupied.add(n+j)
        best=max(best,j-n)
        assert value(n)==j-n
        assert prefix_max(n)==best

check_direct(100000)
print('Direct greedy recurrence vs compressed value and prefix replay: n<=100000')
for ell in (2,3,4,22,1000):
    n=(3<<ell)-ell-1
    assert value(n-1)==0 and value(n)==ell
    assert prefix_max(n-1)==ell-1 and prefix_max(n)==ell
    print(f'first d(n)={ell}: n={n}')
