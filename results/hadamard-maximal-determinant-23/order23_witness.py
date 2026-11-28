"""A 23 by 23 sign witness and two independent exact determinant checks."""
ROWS = (
    '---+-+-++-++---+---+--+',
    '--+-+-+--+++--+----+--+',
    '+---+++++--+-++--++++--',
    '-+--++++-++-+--+-++++--',
    '+-+-+++++-+-+-+++-++-+-',
    '-+-+++++-+-+-++++-++-+-',
    '+---++-+-+-++-+++---+-+',
    '-+--+++-+-+--++++---+-+',
    '--+--++-++-+++-+----++-',
    '---++--++++-+++-----++-',
    '---+-++-----+-+---+----',
    '--+-+--+-----+-+--+----',
    '-++--+-+--+++++-++-+---',
    '+--++-+---++++-+++-+---',
    '-++++---+--++---+-+++--',
    '+-++-+---++--+--+-+++--',
    '----------++++++--+++++',
    '--++--++++--+++++++++-+',
    '++----++++++++--+-+---+',
    '++++++--++++++++-++---+',
    '--++++++--++----+++-+++',
    '--------++++--+++++----',
    '++++--++--++--++----+--',
)
EXPECTED = 662671875
MASKS = (
    0x0061fe,0x148dd3,0x2b0dad,0x0d53d1,0x32b3a9,0x335473,
    0x0cb46d,0x3c1b66,0x3c7d18,0x266ee0,0x26169e,0x21f887,
    0x1e6707,0x2aca5b,0x152a3d,0x1a38d4,0x0bbf32,0x3926ca,
    0x38c6b4,0x1fc0aa,0x27a154,0x13df4c,
)

def det(a):
    a=[list(row) for row in a]
    n=len(a); sign=prev=1
    for i in range(n-1):
        k=next((j for j in range(i,n) if a[j][i]),None)
        if k is None:return 0
        if k!=i:a[k],a[i]=a[i],a[k];sign=-sign
        p=a[i][i]
        for j in range(i+1,n):
            for k in range(i+1,n):
                x=p*a[j][k]-a[j][i]*a[i][k]
                assert x%prev==0
                a[j][k]=x//prev
        prev=p
    return sign*a[-1][-1]

def verify():
    M=[[1 if c=='+' else -1 for c in row] for row in ROWS]
    assert all(len(row)==23 and set(row)<={'+','-'} for row in ROWS)
    C=[[row>>j&1 for j in range(22)] for row in MASKS]
    assert all(C[i-1][j-1]==(1-M[i][j]*M[0][j]*M[i][0]*M[0][0])//2
               for i in range(1,23) for j in range(1,23))
    assert det(C)==EXPECTED and det(M)==(EXPECTED<<22)

    # Simultaneous interchange of the two members of each of the first
    # eight row and column pairs leaves M fixed.
    flip=lambda u:u^1 if u<16 else u
    assert all(M[i][j]==M[flip(i)][flip(j)] for i in range(23) for j in range(23))
    B=[[(M[2*i][2*j]-M[2*i][2*j+1])//2 for j in range(8)] for i in range(8)]
    Q=[[(M[2*i][2*j]+M[2*i][2*j+1])//2 if i<8 and j<8
        else M[2*i if i<8 else i+8][2*j if j<8 else j+8]
        for j in range(15)] for i in range(15)]
    assert all(sum(a*b for a,b in zip(u,v))==5*int(i==j)
               for i,u in enumerate(B) for j,v in enumerate(B))
    db,dq=det(B),det(Q)
    assert (db,dq)==(625,67857600)
    assert 4**8*db*dq==det(M)
    print("det(C)",det(C),"det(M)",det(M),"det(B)",db,"det(Q)",dq)
    return M,B,Q

if __name__=="__main__":verify()
