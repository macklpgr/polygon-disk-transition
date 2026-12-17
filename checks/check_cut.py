"""Independent finite geometry checks for the one-cut formula. Uses NumPy and SciPy for the final integral."""

import math
from math import cos, sin, pi, tan

checked = 0
worst = 0.0
for q in (11, 12, 24, 25, 128, 129):
    h = 2 * pi / q
    for vertex_axis, gamma in [
        (False, g) for g in (1, 1.01, 1.5, 2, 2.999, 3, 3.001, 4.1, 5)
    ] + [(True, g) for g in (2, 4)]:
        phi = gamma * h / 2
        offset = 0 if vertex_axis else 0.5
        ring = [
            (cos(h * (i + offset)) / cos(h / 2), sin(h * (i + offset)) / cos(h / 2))
            for i in range(q)
        ]
        # Determine the chord endpoint by intersecting its ray with each face.
        c = cos(phi) / max(cos(phi - h * (i + 0.5 - offset)) for i in range(q))
        polygon = [p for p in ring if p[0] <= c + 1e-14] + [
            (c, side * c * tan(phi)) for side in (-1, 1)
        ]
        for step in range(-16, 17):
            t = step / 32

            def support(j):
                C, S = cos(h * (j + t)), sin(h * (j + t))
                return max(C * x - S * y for x, y in polygon)

            raw = min(map(support, range(q)))
            predicted = c * (cos(h * t) + tan(phi) * sin(h * abs(t)))
            worst = max(worst, abs(raw - predicted), abs(support(0) - predicted))
            checked += 1
assert worst < 1e-12
print("Cases", checked)
print("Largest support discrepancy", worst)
# Check the conditional gamma transform by direct angular quadrature.
worst = 0
for s in (0.01, 0.3, 1, 5, 20, 100):
    n = 8192
    val = (
        math.fsum(4 / (2 + s - s * cos(j * 2 * pi / n)) ** 2 for j in range(n))
        / n
        * 2
        / (s + 2)
    )
    worst = max(worst, abs(val - (1 + s) ** -1.5))
assert worst < 1e-12
print("Largest transform discrepancy", worst)

import numpy as np

# Check the fixed-limit volume ratio by radial slices integrated in radius
# first. Direct adaptive angular integration in the transformed coordinate.
from scipy.integrate import quad

for g in (1.01, 1.5, 2, 3, 5, 50):

    def directional(t):
        u = (g - 1) / (g - np.cos(t))
        return (u * u / 2 - u**3 * np.cos(t) / 3) / g + 1 / 6 - u * u / 2 + u**3 / 3

    ratio = 6 * quad(directional, 0, np.pi, epsabs=1e-13)[0] / np.pi
    print(f"gamma {g:5.2f}  volume ratio {ratio:.12f}")
    assert abs(ratio - (1 - ((g - 1) / (g + 1)) ** 1.5)) < 1e-11
