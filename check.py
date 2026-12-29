"""Rebuild each initial step with Python sets, without any bit packing or skips."""

from itertools import count
from subprocess import check_output

def reference(n):
    x, lo, pos, neg = 1, 2, 1, 1
    seen, delta = {x}, {0}
    run = high = low = nd = 0
    for k in range(2, n + 1):
        for y in range(x - 1, 0, -1):
            if y not in seen and y - x not in delta:
                break
        else:
            y = next(y for y in count(x + 1) if y not in seen and y - x not in delta)
        d, x = y - x, y
        delta.add(d)
        seen.add(x)
        while lo in seen:
            lo += 1
        while pos in delta:
            pos += 1
        while -neg in delta:
            neg += 1
        if d < 0:
            nd += 1
            run = min(0, run) - 1
            low = min(low, run)
        else:
            run = max(0, run) + 1
            high = max(high, run)
        yield k, x, d, nd, lo, pos, neg, max(seen), max(delta), -min(delta), high, -low

if __name__ == "__main__":
    n = 8192
    rows = check_output(["./cover", str(n), str(n)], text=True).splitlines()
    for row, want in zip(rows, reference(n), strict=True):
        got = tuple(map(int, row.split()))
        if got != want:
            raise ValueError((got, want))
    print("All twelve columns match through term", n)
