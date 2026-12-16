"""Independent checks of crossover.cpp with Python 3.10+, NumPy and SciPy.

For a finite positive parameter, enumerate every vertex in four dimensions,
including both rotation endpoints. The two limits are checked with HiGHS.
No basis pivots from the simulation are used here.
"""

import itertools
import subprocess
import sys
from functools import lru_cache
from pathlib import Path

import numpy as np
from scipy.optimize import linprog


def demand(condition, message):
    if not condition:
        raise ArithmeticError(message)


@lru_cache(None)
def quadruples(n):
    return np.asarray(list(itertools.combinations(range(n), 4)))


def linear(points, infinite):
    ux, uy, x, z = points.T
    columns = [-ux, -uy]
    if infinite:
        columns.append(2*x)
    columns.append(np.ones(len(x)))
    mat = np.column_stack(columns)
    result = linprog(-np.eye(len(columns))[-1], mat, z,
                     bounds=(None, None), method='highs')
    if result.status == 3:
        return None
    demand(result.success, result.message)
    vx, vy = result.x[:2]
    w = result.x[2] if infinite else 0.0
    score = result.x[-1]
    boundary = np.hypot(vx, vy) + abs(w)
    return np.array([score, vx, vy, w, boundary])


def vertices(points, a):
    # Use t rather than w. Expand each shifted phase as a quadratic,
    # retaining all three copies and both endpoint constraints.
    rows = []
    for ux, uy, x, z in points:
        for y in (x-1, x, x+1):
            rows.append((-ux, -uy, 2*a*y, 1, z + a*(y**2-x**2)))
    rows.extend(((0, 0, 1, 0, .5), (0, 0, -1, 0, .5)))
    rows = np.asarray(rows)
    coeff = rows[:, :4]
    bounds = rows[:, 4]
    indices = quadruples(len(rows))
    det = np.linalg.det(coeff[indices])
    indices = indices[np.abs(det) > 1.e-10]
    values = np.linalg.solve(coeff[indices], bounds[indices, None])[..., 0]
    feasible = np.all(values @ coeff.T <= bounds[None, :] + 1.e-9, axis=1)
    values = values[feasible]
    demand(len(values) > 0, 'no feasible vertex')
    scores = values[:, 3] + a*values[:, 2]**2
    vx, vy, t, _ = values[scores.argmax()]
    direct = np.inf
    for ux, uy, x, z in points:
        d = abs(x-t-round(x-t))
        direct = min(direct, z + ux*vx + uy*vy + a*(d**2-x**2))
    demand(abs(direct - scores.max()) < 1.e-7, 'reference objective mismatch')
    return np.array([direct, vx, vy, a*t, np.hypot(vx, vy) + a*(abs(t)-t*t)])


def execute(executable, cases):
    lines = []
    for p, a in cases:
        lines.append(f'{len(p)} {a}')
        lines.extend(' '.join(map(str, row)) for row in p)
    proc = subprocess.run([executable, '--clouds'], input='\n'.join(lines)+'\n',
                          capture_output=True, text=True, check=True)
    output = proc.stdout.splitlines()
    demand(len(output) == len(cases), 'wrong record count')
    return output


def parse(row):
    demand(row.startswith('OK '), row)
    return np.array(list(map(float, row.split()[1:6])))


def difference(result, reference, a):
    err = abs(result - reference)
    if a > 0:
        # The two endpoints are the same physical orientation.
        err[3] = min(err[3], abs(err[3] - a))
    return max(err / (1 + abs(reference)))


def main(executable):
    rng = np.random.default_rng(9173)
    grid = (0, .1, .3, 1, 3, 10, 30, 100, -1)
    clouds = []
    for j in range(40):
        n = 6+j % 3
        theta = rng.uniform(0, 2*np.pi, n)
        if j % 2 == 0:
            theta = (np.arange(n) + rng.uniform(-.3, .3, n))*(2*np.pi/n)
        phase = rng.uniform(-.5, .5, n)
        depth = rng.exponential(.5, n).cumsum()
        clouds.append(np.column_stack([np.cos(theta), np.sin(theta), phase, depth]))
    cases = [(p, a) for p in clouds for a in grid]
    records = execute(executable, cases)
    bounded = unbounded = finite = 0
    largest = 0.
    for j, p in enumerate(clouds):
        zero = linear(p, False)
        for k, a in enumerate(grid):
            row = records[j*len(grid)+k]
            if a < 0:
                target = linear(p, True)
            elif zero is None or a == 0:
                target = zero
            else:
                target = vertices(p, a)
                finite += 1
            if target is None:
                demand(row == 'UNBOUNDED', (j, a, row))
                unbounded += 1
            else:
                actual = parse(row)
                err = difference(actual, target, a)
                demand(err < 1.e-7, (j, a, target, actual))
                largest = max(largest, err)
                bounded += 1
    print(f'{bounded} bounded, {unbounded} unbounded, {finite} exhaustive vertex comparisons')
    print(f'largest scaled discrepancy {largest:.3g}')

    # Check the stopping certificate with 48 further arrivals.
    cases = []
    for j in range(256):
        theta = rng.uniform(0, 2*np.pi, 60)
        phase = rng.uniform(-.5, .5, 60)
        depth = rng.exponential(.5, 60).cumsum()
        p = np.column_stack([np.cos(theta), np.sin(theta), phase, depth])
        for a in grid:
            cases.extend(((p[:12], a), (p, a)))
    answers = execute(executable, cases)
    compared = 0
    for j in range(0, len(cases), 2):
        p, a = cases[j]
        if answers[j] == 'UNBOUNDED':
            continue
        sol = parse(answers[j])
        score, vx, vy, w, _ = sol
        if p[-1, 3] > score + np.hypot(vx, vy) + abs(w) + 1.e-8:
            alt = parse(answers[j+1])
            demand(difference(alt, sol, a) < 1.e-7, (a, alt, sol))
            compared += 1
    print(f'{compared} certified truncations unchanged after 48 further arrivals')


if __name__ == '__main__':
    main(str(Path(sys.argv[1] if len(sys.argv) > 1 else './crossover').resolve()))
