"""Independent finite checks by Cartesian enumeration with exact integer arithmetic."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product


def check(test, detail):
    if not test:
        raise ValueError(detail)


def doublet():
    points = list(product(range(3), range(3), (1, -1)))

    def polynomial(s):
        return (s * (s+3)-2) * ((s+6)**2-2) - s * (s+6)

    def kinetic(x):
        return 3 * ((x[0] != 0) + (x[1] != 0))

    # Values at eight distinct arguments check polynomials of degree at most seven.
    for s in range(1, 9):
        a, b, c, d = 2*((s+6)**2-2), s*((s+6)**2-2), s*(s+6), 2*s
        z = dict.fromkeys(points, 0)
        z.update({(0, 0, 1): a, (1, 2, 1): c, (2, 1, 1): c,
                  (1, 0, -1): b, (0, 1, -1): b, (2, 2, -1): d})
        for x, y, r in points:
            residual = ((kinetic((x, y))+s) * z[x, y, r] -
                        z[(x+r) % 3, y, -r] - z[x, (y+r) % 3, -r])
            check(residual == (polynomial(s) if (x, y, r) in ((1,0,-1), (0,1,-1)) else 0), "eigenvector")
            check(not (z[x, y, r] and z[-x % 3, -y % 3, -r]), "conjugate overlap")

        def measure(m):
            f = {(x,y,r): z[(x-m) % 3,y,r] - z[x,(y-m) % 3,r] for x,y,r in points}
            return sum(v*v for v in f.values()), sum(kinetic(x)*v*v for x,v in f.items())
        wp, ep = measure(1)
        wm, em = measure(-1)
        check(wp == wm and ep-em == -6*(b-d)**2, "orientation")
    lo, hi = polynomial(Q(1, 2)), polynomial(1)
    check(lo < 0 < hi, "bracket")
    print("18-state doublet P(1/2), P(1)", lo, hi)
    print("equal weights and M+ - M- = -6(b-d)^2 before normalization")


def char(s):
    inv = sum(s[i] > s[j] for i, j in pairs)
    sign = (-1)**inv
    fixed = sum(i == s[i] for i in range(4))
    two = sum({s[i], s[j]} == {i, j} for i, j in pairs)
    return 1, fixed-1, two-fixed, sign*(fixed-1), sign


pairs = list(combinations(range(4), 2))


def exchange():
    group = list(permutations(range(4)))
    content = (6, 2, 0, -2, -6)
    dimensions = char(group[0])
    floors = []
    ranks = []
    for j, dim in enumerate(dimensions):
        for k in range(5):
            check(sum(char(g)[j]*char(g)[k] for g in group) == 24*(j == k), (j,k))
        check(6 * char((1,0,2,3))[j] == dim * content[j], j)
        tr = [char(tuple((i+r) % 4 for i in range(4)))[j] for r in range(4)]
        counts = (sum(tr), tr[0]-tr[2], tr[0]-tr[1]+tr[2]-tr[3], tr[0]-tr[2])
        check(all(n % 4 == 0 and n >= 0 for n in counts) and sum(counts) == 4*dim, tr)
        floors.append(6 - content[j] + 3*min(d for d, n in zip((0,2,4,2), counts) if n))
        ranks.append(dim * counts[0] // 4)
    check(floors == [0, 10, 6, 8, 24] and ranks == [1, 0, 2, 3, 0], "C4")
    print("S4 contents", *content)
    print("cycle-fixed dimensions in the regular representation", *ranks)
    print("ring floors J=3 eps=1", *floors)


def hubbard():
    states = set(product(range(5), repeat=4))
    clear = {x for x in states if len(set(x)) == 4}
    collision = states - clear

    def neighbors(x):
        return [x[:i] + ((x[i]+step) % 5,) + x[i+1:] for i in range(4) for step in (-1,1)]

    def swap(x, i, j):
        y = list(x)
        y[i], y[j] = x[j], x[i]
        return tuple(y)

    adj = {x: neighbors(x) for x in sorted(states)}
    check(len(states) == 625 and len(clear) == 120, "state count")
    check(all(len(set(adj[x])) == 8 and all(x in adj[y] for y in adj[x]) for x in adj), "hops")
    order = {}
    reps = []
    for x in sorted(clear):
        if x in order:
            continue
        todo = [x]
        reps.append(x)
        while todo:
            y = todo.pop()
            if y in order:
                continue
            order[y] = len(reps)-1
            children = [z for z in adj[y] if z in clear]
            check(len(children) == 2, y)
            todo.extend(children)
    check(Counter(order.values()) == Counter({i: 20 for i in range(6)}), "six cycles")
    K = [Counter(order[swap(x,i,j)] for i,j in pairs) for x in reps]
    check(all(K[order[x]] == Counter(order[swap(x,i,j)] for i,j in pairs) for x in clear), "K")
    B = [Counter(order[y] for y in adj[x] if y in clear) for x in sorted(collision)]
    paths = [sum(1 for y in adj[x] if y in collision for z in adj[y] if z in clear) for x in clear]
    check(set(paths) == {16}, "collision return count")
    for i,j in product(range(6), repeat=2):
        gram = sum(b[i]*b[j] for b in B)
        kk = sum(K[i][k]*K[k][j] for k in range(6))
        check(2*gram == 20*(8*(i == j) - 2*K[i][j] + kk), "compressed kernel")
    # The lower bounds use the shifted-free completion of the square in Schur.lean.
    threshold = -Q(2006,1000)
    trial = (-2-Q(8,1000)+Q(64,1000**2))/(1+Q(8,1000**2))
    pair = min(-2-Q(28,5*992), -2+Q(9,100)-Q(56,992))
    other = -2+Q(9,100)-Q(16,992)
    check(trial < threshold < -Q(20059,10000) <= pair, "three-row separation")
    check(-2 < -Q(198,100) < -Q(197,100) <= other, "standard separation")
    print("Bose-Hubbard", len(states), "configurations", len(clear), "clear", len(collision), "colliding")
    print("clear cycles", *sorted(Counter(order.values()).values()))
    print("return paths per clear vertex", paths[0])
    print("2 B^t B = 20 (8 I - 2 K + K^2) on the six cyclic orders")
    print("U=1000 trial upper, threshold, pair lower, other lower", trial, threshold, pair, other)


if __name__ == "__main__":
    doublet()
    exchange()
    hubbard()
