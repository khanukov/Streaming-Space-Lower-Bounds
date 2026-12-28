"""Check the sorted-address basis update against Gaussian elimination.

The test harness materializes the input and the Gaussian reference. The
border recurrence itself reads the retained minor through an entry oracle.
All arithmetic here is over prime fields.
"""
from itertools import combinations, product
from random import Random


def multiply(row, entry, q):
    return [sum(x * entry(i, j) for i, x in enumerate(row)) % q
            for j in range(len(row))]


def coefficients(m, entry, q):
    """Return the coefficients of det(I - t H) in increasing order."""
    c = [1]
    for h in range(m):
        # Border a leading h by h block, which may itself be singular.
        w = [entry(h, i) for i in range(h)]
        v = [entry(i, h) for i in range(h)]
        terms = [entry(h, h)]
        for _ in range(h):
            terms.append(sum(x * y for x, y in zip(w, v)) % q)
            w = multiply(w, entry, q)
        c.append(0)
        # Descending order keeps the old coefficients available.
        for i in range(h + 1, 0, -1):
            c[i] = (c[i] - sum(terms[j] * c[i-1-j] for j in range(i))) % q
    return c


def next_pivot(table, rows, cols, address, q):
    """Compute the first nonzero residual coordinate, or None."""
    z = table[address]
    m = len(rows)
    if m == len(z):
        return None
    weights = []
    if m:
        def entry(i, j):
            return table[rows[i]][cols[j]]

        c = coefficients(m, entry, q)
        assert c[m] != 0
        restricted = [z[j] for j in cols]
        weights = restricted
        for a in c[1:m]:
            weights = [(x + a*y) % q
                       for x, y in zip(multiply(weights, entry, q), restricted)]
        scale = -pow(c[m], -1, q)
        weights = [(scale*x) % q for x in weights]
        assert multiply(weights, entry, q) == restricted
    for j, value in enumerate(z):
        if (value - sum(x * table[i][j] for i, x in zip(rows, weights))) % q:
            return j
    return None


def gaussian(matrix, q):
    """Independent reference for rank and, when square, determinant."""
    a = [list(row) for row in matrix]
    r, det = 0, 1
    for j in range(len(a[0]) if a else 0):
        i = next((i for i in range(r, len(a)) if a[i][j]), None)
        if i is None:
            continue
        if i != r:
            a[i], a[r] = a[r], a[i]
            det = -det
        det = det * a[r][j] % q
        inverse = pow(a[r][j], -1, q)
        for i in range(r+1, len(a)):
            k = inverse * a[i][j] % q
            a[i] = [(x - k*y) % q for x, y in zip(a[i], a[r])]
        r += 1
    return r, det if r == len(a) else 0


def check_coefficients(q, n):
    """Exhaust all small square matrices, including singular ones."""
    for flat in product(range(q), repeat=n*n):
        def entry(i, j):
            return flat[i*n+j]

        c = coefficients(n, entry, q)
        for k in range(n+1):
            minors = ([[entry(i, j) for j in subset] for i in subset]
                      for subset in combinations(range(n), k))
            expected = (-1)**k * sum(gaussian(a, q)[1] for a in minors)
            assert c[k] == expected % q, (q, n, flat, k)
    return q**(n*n)


def check_stream(table, order, q):
    rows, cols, seen = [], [], []
    reordered = 0
    for i in order:
        j = next_pivot(table, rows, cols, i, q)
        seen.append(table[i])
        if j is not None:
            assert i not in rows and j not in cols
            if rows and i < rows[-1] and j < cols[-1]:
                reordered += 1
            rows = sorted(rows + [i])
            cols = sorted(cols + [j])
            minor = [[table[x][y] for y in cols] for x in rows]
            assert gaussian(minor, q)[0] == len(rows)
        assert gaussian(seen, q)[0] == len(rows), (q, table, seen)
    return reordered


def main():
    rng = Random(172915)
    for q in (2, 3, 5):
        matrices = check_coefficients(q, 3 if q == 2 else 2)
        # Insert out of order in both sets, then use a retained minor
        # with a zero leading principal entry in the second run.
        table = [(0, 1, 0), (1, 0, 0), (0, 1, q-1), (0, 1, 0), (0, 0, 0)]
        assert check_stream(table, [3, 1, 0, 2, 4, 1], q) == 1
        check_stream(table, [0, 1, 3, 2, 4, 1], q)
        steps, reordered = 12, 1
        for d in range(1, 11):
            for _ in range(20):
                table = [tuple(rng.randrange(q) for _ in range(d))
                         for _ in range(d+3)]
                table += [table[0], (0,)*d]
                order = list(range(len(table))) * 2
                rng.shuffle(order)
                reordered += check_stream(table, order, q)
                steps += len(order)
        print(f"GF({q}): {matrices} exhaustive coefficient checks, "
              f"{steps} prefix ranks, {reordered} simultaneous row/column reorders")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
