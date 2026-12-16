"""Numerical checks of the initial slope with NumPy and SciPy.

First integrate the angle formula by quadrature. Then sample the original
direction and phase integral directly with area weights on the directions.
"""

from math import cos, log, pi, tan
import numpy as np
from scipy.integrate import dblquad


def triangle(fn):
    return dblquad(lambda y, x: fn(x, y, pi/2-x-y), 0, pi/2,
                   lambda x: 0, lambda x: pi/2-x,
                   epsabs=1.e-12, epsrel=1.e-10)[0]


def angular():
    def c(x, y, z):
        return cos(x)*cos(y)*cos(z)

    def cp(x, y, z):
        return c(x, y, z)*(tan(x)*tan(y)*tan(z))**2

    i = triangle(c)
    j = triangle(cp)
    k = triangle(lambda x, y, z: cp(x, y, z)/(1-tan(y)*tan(z)))
    computed = (1 + (3*k-j)/i)/12
    expected = (45*log(2)-28)/36
    if abs(computed - expected) > 1.e-10:
        raise ArithmeticError((computed, expected))
    print(f'angular quadrature {computed:.14f}, formula {expected:.14f}')


def direct(batches=100, size=50000):
    rng = np.random.default_rng(3746)
    weight = weighted = angular_only = 0.
    squared = weighted_square = square_weighted = 0.
    for _ in range(batches):
        # The angular gaps conditional on surrounding zero are uniform
        # on the simplex of three gaps below pi with sum 2*pi.
        gaps = pi*(1 - rng.dirichlet((1, 1, 1), size).T)
        areas = np.sin(gaps)
        det = areas.sum(axis=0)
        lam = areas/det
        x = rng.random((3, size))
        d = abs(x[:, None, :] - x[None, :, :])
        score = (lam[:, None, :]*d*(1-d)).sum(axis=0).min(axis=0)
        weight += det.sum()
        weighted += np.sum(score*det)
        squared += np.sum(det**2)
        weighted_square += np.sum(score*det**2)
        square_weighted += np.sum((score*det)**2)
        s = 1-2*lam
        reduced = (1 + s.prod(axis=0)*((1/(1-s)).sum(axis=0)-1))/12
        angular_only += np.sum(reduced*det)
    mean = weighted/weight
    se = (square_weighted - 2*mean*weighted_square + mean**2*squared)**.5/weight
    print(f'{size*batches} draws, three-contact mean {mean:.7f}, estimated SE {se:.7f}')
    print(f'with phases integrated out {angular_only/weight:.7f}')


if __name__ == '__main__':
    angular()
    direct()
