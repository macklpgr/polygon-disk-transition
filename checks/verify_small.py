"""Exact rational bounds in small.md, using only the Python standard library."""

from fractions import Fraction as F
from math import factorial as fac

c, m, t = F(57, 5), F(7, 100), F(9, 100)


def moment(j):
    return F(fac(j) ** 2, fac(2 * j + 1))


def neg_exp(x, n):
    return sum((-x) ** j / fac(j) for j in range(n + 1))


def tilted(j, n):
    return sum((-c) ** k * moment(k + j) / fac(k) for k in range(n + 1))


def positive(name, x):
    assert x > 0
    print(name, ">", "0", "(margin %.9g)" % float(x))


positive("tilted mean test", tilted(1, 15) - F(29, 300) * tilted(0, 16))
# Hermite interpolant p(x)=-m+u*x-v*x*x at 0 and the double node t.
u_lo, u_hi = F(14381, 10000), F(14382, 10000)
v_lo, v_hi = F(64524, 10000), F(64525, 10000)
for j in (11, 12):
    z = neg_exp(c * t, j)
    h = (t - m) * z
    dh = (1 - c * (t - m)) * z
    v = (m + h - t * dh) / t**2
    u = dh + 2 * v * t
    positive("u lower %d" % j, u - u_lo)
    positive("u upper %d" % j, u_hi - u)
    positive("v lower %d" % j, v - v_lo)
    positive("v upper %d" % j, v_hi - v)
positive(
    "Hermite polynomial maximum test",
    (F(1, 4) - m) * neg_exp(c / 4, 15) - (u_hi**2 / (4 * v_lo) - m),
)
# log(2)=2*atanh(1/3), geometric bound for all omitted terms.
l2_hi = 2 * sum(F(1, (2 * j + 1) * 3 ** (2 * j + 1)) for j in range(5)) + 2 * F(
    1, 11 * 3**11
) * F(9, 8)
positive("log bound", F(69315, 100000) - l2_hi)
positive("expected polynomial", -m + u_lo / 12 - v_hi * F(69315, 100000) / 90)
