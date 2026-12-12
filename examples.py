"""Small independent reproductions. Nothing here is imported by Lean."""
def banned(m, a):
    return set(range(1, 2*m+1)) | set(range(a-m, a+m+1)) | {2*a}

def try_word(m, a, p, s, palette):
    word = [(s*x % p)//s for x in range(p)]
    assert set(word) == set(range(palette))
    for d in banned(m, a):
        assert all(word[x] != word[(x+d) % p] for x in range(p))
    print(f"({m}, {a})  period {p}, {palette} colors, checked every edge residue")

def endpoint(m):
    L = 2*m+1
    n = L*L-8
    a, q = n-m-1, L-3
    A, D = 2*n-L, 3*n-2*L-1
    U, V = 3*q-2, 2*q-1
    P = (U+1)*A-D-1
    S = {(i*A+j*D) % P for i in range(U) for j in range(V)}
    assert len(S) == U*V and len(S)*(L+3) > P
    for d in banned(m, a):
        assert not any((x+d)%P in S for x in S)
    for direction in (1,-1):
        assert all(any((x+direction*d)%P in S for d in (n,A)) for x in S)
    print(f"({m}, {a})  {len(S)} points mod {P}, independent and linked both ways")
    print(f"  block length for joint obstruction = {(n-L+1)*(n-L)*(A+3)}")

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please enable Python assertions")
    try_word(6,139,146,9,17)
    try_word(6,154,309,19,17)
    for m in (6,7,10):
        endpoint(m)
    print("Illustrations only. See verification/statements.txt for theorems.")
