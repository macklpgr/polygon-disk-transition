"""Check the one-dimensional reduction and compare two quadratures.

Run with Python 3 and mpmath. The decimal output is not an interval bound.
"""

import mpmath as mp


def triple(y):
    s, c = mp.sin(y), mp.cos(y)
    return 3 * y * (y * y - s * s) / 2 + 6 * (y * (5 + c) - (7 - c) * s)


def reduced():
    def integrand(h):
        s, c = mp.sin(h), mp.cos(h)
        return s * c * triple(2 * h) / ((1 + 2 * s * s) * h + 3 * s * c) ** 2

    return (
        mp.mpf(4) / 3 + mp.pi**2 / 12 + mp.pi / 6 * mp.quad(integrand, [0, mp.pi / 2])
    )


def check_triple(y):
    # Ordered gaps x,z. The third angle ranges over [0,y-x-z].
    return 6 * mp.quad(
        lambda d: (y - d)
        * mp.quad(
            lambda x: (mp.sin(x) + mp.sin(d - x) + mp.sin(d)) ** 2,
            [0, d],
            method="gauss-legendre",
        ),
        [0, y],
        method="gauss-legendre",
    )


def check_rate(r):
    h = mp.asin(1 / r) if r > 1 else mp.pi / 2
    return (
        2
        / mp.pi
        * mp.quad(
            lambda x: (
                (1 + (r * mp.sin(x)) ** 2) / 2 if r * mp.sin(x) <= 1 else r * mp.sin(x)
            ),
            [0, h, mp.pi / 2],
            method="gauss-legendre",
        )
    )


def radial():
    # Integrate using 1/r outside the unit disk. Recompute m by quadrature.
    def f(r):
        y = mp.pi if r <= 1 else 2 * mp.asin(1 / r)
        return r * triple(y) / check_rate(r) ** 2

    return (
        mp.quad(f, [0, 1], method="gauss-legendre")
        + mp.quad(lambda t: f(1 / t) / t**2, [0, 1], method="tanh-sinh")
    ) / (24 * mp.pi)


if __name__ == "__main__":
    mp.mp.dps = 35
    B = reduced()
    L = mp.mpf(17) / 192 + mp.log(2) / 12
    print("B                  ", B)
    print("3L-B               ", 3 * L - B)
    mp.mp.dps = 20
    for y in [mp.mpf("0.3"), mp.pi / 2, mp.pi]:
        err = abs(triple(y) - check_triple(y))
        print("triple error at", mp.nstr(y, 5), ":", mp.nstr(err, 5))
        assert err < mp.mpf("1e-16")
    other = radial()
    print("radial quadrature  ", other)
    print("difference         ", mp.nstr(abs(B - other), 5))
    assert abs(B - other) < mp.mpf("1e-16")
