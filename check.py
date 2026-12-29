"""Independent exact regression for the finite star certificate."""
from fractions import Fraction as Q
from math import prod


def require(ok, label):
    if not ok:
        raise AssertionError(label)


def charge(word, w, cap, phi, physical=False):
    state = [Q(1)] * w
    total = Q(0)
    for j, x in word:
        require(1 <= x <= cap, "length outside alphabet interval")
        state[j] = max(state[j], x) if physical else x
        total += x * sum(map(phi, state))
    require(state == [cap] * w, "terminal state")
    return total


def changes(word, i, w, cap, phi):
    (a, x), (b, y) = word[i:i+2]
    require(x > y and a != b, "two-ray descent")
    left, right = word[:i], word[i+2:]
    transposed = [(b if j == a else a if j == b else j, z) for j, z in right]
    options = [left + [(a, y), (b, x)] + transposed,
               left + [(a, x)] + right,
               left + [(a, x), (b, x)] + right]
    before = charge(word, w, cap, phi)
    values = [charge(v, w, cap, phi) for v in options]
    for v, c in zip(options, values):
        require(charge(v, w, cap, phi, True) <= c, "restore maxima")
    return tuple(c - before for c in values)


def reciprocal(x):
    return Q(1, x)


def repairs():
    word = [(1, Q(3, 2)), (0, 3), (1, 2), (0, 12), (1, 12)]
    diffs = changes(word, 1, 2, 12, reciprocal)
    require(diffs == (Q(1, 6), Q(1, 3), Q(-5, 3)), "promotion necessary")
    print("exchange, delete, promote:", *diffs)
    # The next write after promotion is smaller than the promoted value.
    cross = word[:-1] + [(1, Q(5, 2)), (1, 12)]
    require(changes(cross, 1, 2, 12, reciprocal) == diffs, "overwrite reset")
    promoted = cross[:2] + [(1, 3)] + cross[3:]
    require(charge(promoted, 2, 12, reciprocal, True) <
            charge(promoted, 2, 12, reciprocal), "strict physical improvement")
    # A jump to zero before D: exchange saves two, promotion ties, deletion loses.
    flat = [(1, 2), (0, 5), (1, 3), (0, 8), (1, 8)]
    require(changes(flat, 1, 2, 8, lambda t: int(t < 3)) == (-2, 8, 0),
            "zero residual")
    require(changes(flat, 1, 2, 8, lambda t: int(t < 2)) == (0, 0, 0),
            "all three repairs tie")
    # The second step on a repeated ray can be removed even with a third ray.
    same = [(2, 6), (2, 4), (0, 7), (1, 7), (2, 7)]
    require(charge(same, 3, 7, reciprocal) >
            charge(same[:1] + same[2:], 3, 7, reciprocal), "same ray")
    print("overwrite, zero residual and repeated ray: OK")


def grid():
    # Compute each first hit from scratch; do not compute it from residuals.
    w, q, n = 3, Q(3, 2), 4
    cap = q**n
    visits = [(2, 2), (0, 1), (2, 3), (1, 2), (0, 4), (2, 4), (1, 4)]
    word = [(j, q**i) for j, i in visits]

    def travel(j, d):
        cost = Q(0)
        for ray, x in word:
            if ray == j and x >= d:
                return cost + d
            cost += 2*x
        raise AssertionError("missed test")

    tests = sum((q**(1-i) - q**(-i)) * (travel(j, q**i) - q**i)
                for i in range(1, n+1) for j in range(w))
    last = max(travel(j, cap) for j in range(w))
    require(last + cap == 2 * sum(x for _, x in word), "missing last return")
    actual = charge(word, w, cap, reciprocal)
    require(tests + w / cap * (last + cap) == 2 * actual, "endpoint payment")
    require(tests < 2 * actual, "endpoint term cannot just be dropped")
    xs = sorted(x for _, x in word)
    cyclic = [(i % w, x) for i, x in enumerate(xs)]
    padded = [Q(1)] * w + xs
    columns = [[x / padded[w+i-k] for i, x in enumerate(xs)] for k in range(w)]
    for k, column in enumerate(columns):
        require(prod(column) == cap**k, "lag product")
    require(sum(map(sum, columns)) == charge(cyclic, w, cap, reciprocal),
            "cyclic charge")
    print("three-ray grid: 2J =", 2 * actual, "; endpoint supplement =",
          2 * actual - tests, "; lag products: OK")


if __name__ == "__main__":
    repairs()
    grid()
