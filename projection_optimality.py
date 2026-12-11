"""Exact checks for the simultaneous-projection appendix (standard library only)."""

from itertools import combinations_with_replacement


def counts_by_mask(words):
    """Ordered collision counts, including the diagonal, for each 4-bit mask."""
    result = []
    for mask in range(16):
        bins = [0] * 16
        for word in words:
            bins[word & mask] += 1
        result.append(sum(n * n for n in bins))
    return result


def balanced_count(n, bins):
    q, r = divmod(n, bins)
    return (bins - r) * q * q + r * (q + 1) ** 2


def main():
    cube = range(16)
    minima = [16 * 16 + 1] * 5
    tested = 0
    for words in combinations_with_replacement(cube, 4):
        sums = [0] * 5
        for mask, count in enumerate(counts_by_mask(words)):
            sums[mask.bit_count()] += count
        minima = [min(a, b) for a, b in zip(minima, sums)]
        tested += 1
    assert tested == 3876 and minima == [16, 32, 28, 16, 4]
    witness = counts_by_mask((0, 6, 11, 13))
    assert [sum(v for s, v in enumerate(witness) if s.bit_count() == j)
            for j in range(5)] == minima

    optimal_by_size = [0] * 17
    five_word_masks = set()
    for subset in range(1, 1 << 16):
        words = [w for w in cube if subset >> w & 1]
        n = len(words)
        if all(count == balanced_count(n, 1 << mask.bit_count())
               for mask, count in enumerate(counts_by_mask(words))):
            optimal_by_size[n] += 1
            if n == 5:
                five_word_masks.add(subset)
    star = (1, 2, 4, 8, 15)
    translations = {sum(1 << (w ^ flip) for w in star) for flip in cube}
    assert five_word_masks == translations and len(translations) == 16
    assert optimal_by_size[1:] == [16, 8, 0, 0, 16, 8, 16, 2,
                                  16, 8, 16, 0, 0, 8, 16, 1]
    fair_mask = sum(counts_by_mask(star))
    assert fair_mask == 144  # 144 / (16 * 25) = 9/25

    print(f"Four-word multisets: {tested}; sharp collision sums: {minima}")
    print(f"Nonempty four-cube subsets: {2**16 - 1}")
    print(f"Simultaneous optima by size (1–16): {optimal_by_size[1:]}")
    print("Five-word optima: precisely the 16 coordinate flips of the star")


if __name__ == "__main__":
    main()
