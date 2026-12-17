"""Check the peak and minimum identity on all strict rankings of four pairs."""

from itertools import permutations


# All cyclic rankings of four pairs of extrema without ties.
def check_merger(heights):
    k = len(heights)
    peaks = heights[1::2]
    minima = heights[::2]
    if not all(
        heights[i] < min(heights[i - 1], heights[i + 1]) for i in range(0, k, 2)
    ):
        return 0
    total = sum(peaks) - sum(minima) + min(minima)
    for j in range(0, k, 2):
        if heights[j] == min(minima):
            continue
        arcpeaks = []
        for step in (-1, 1):
            a = j
            current = heights[a]
            while heights[a] >= heights[j]:
                current = max(current, heights[a])
                a = (a + step) % k
            arcpeaks.append(current)
        total -= min(arcpeaks) - heights[j]
    assert total == max(heights)
    return 1


count = sum(check_merger(p) for p in permutations(range(8)))
assert count == 1088
print("Cyclic extrema rankings verified", count)
