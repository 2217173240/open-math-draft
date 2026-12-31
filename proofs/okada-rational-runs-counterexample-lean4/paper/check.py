W, B = 'ENENN', 2**1700
P = [[[0]*5 for h in range(171)] for a in range(5)]
def D(v):
    return v + 3*(v//B) + 3*(v//(B*B)) + v//(B*B*B)
for a in (0, 2):
    P[a][1] = [0, 3, 3, 1, 0]
for h in range(2, 171):
    for a in (0, 2):
        x, y = P[a][h], P[a][h-1]
        if W[(a+h-1)%5] == 'E':
            for j in (1, 2, 3):
                x[j] = B*y[j]
        else:
            x[0] = D(y[1])
            for j in (1, 2, 3):
                x[j] = D(y[j+1]) + B*sum(
                    P[a][r][j]*P[(a+r)%5][h-r][0]
                    for r in range(1, h))
a = [P[0][5*n][0] % B for n in range(1, 35)]
def leads(s):
    M = [[a[i+j+s] for j in range(17)] for i in range(17)]
    prev = 1
    for k in range(17):
        v = M[k][k]
        yield v
        for i in range(k+1, 17):
            for j in range(k+1, 17):
                b = v*M[i][j] - M[i][k]*M[k][j]
                M[i][j], r = divmod(b, prev)
                assert r == 0
        prev = v
u, v = list(leads(0)), list(leads(1))
assert min(u + v[:16]) > 0 and v[16] < 0
print(a[:7], v[16])
