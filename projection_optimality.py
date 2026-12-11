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


def classification_check():
    """Enumerate balanced sets from their two slices; compare whole sets."""
    previous = {0, 1}
    totals = []
    for m in range(1, 8):
        half = 1 << (m - 1)
        width = 2 * half
        full = (1 << width) - 1
        partitions = []
        for mask in range(1 << (m - 1)):
            cells = {}
            for word in range(half):
                cells[word & mask] = cells.get(word & mask, 0) | (1 << word)
            partitions.append(list(cells.values()))
        signatures = {
            s: tuple((s & c).bit_count() for cells in partitions for c in cells)
            for s in previous
        }
        sizes = {s: s.bit_count() for s in previous}
        limits = {
            total: tuple((total // len(cells), (total + len(cells) - 1) // len(cells))
                         for cells in partitions for _ in cells)
            for total in range(width + 1)
        }
        actual = set()
        for s, first in signatures.items():
            for q, second in signatures.items():
                if abs(sizes[s] - sizes[q]) > 1:
                    continue
                if all(lo <= a + b <= hi
                       for a, b, (lo, hi) in zip(first, second, limits[sizes[s] + sizes[q]])):
                    actual.add(s | (q << half))
        predicted = {0}
        for word in range(width):
            predicted.add(1 << word)
            predicted.add((1 << word) | (1 << (word ^ (width - 1))))
        for parity in (0, 1):
            bucket = [word for word in range(width) if word.bit_count() % 2 == parity]
            parity_mask = sum(1 << word for word in bucket)
            predicted.add(parity_mask)
            for word in bucket:
                predicted.add(parity_mask ^ (1 << word))
                if m % 2 == 0:
                    predicted.add(parity_mask ^ (1 << word) ^ (1 << (word ^ (width - 1))))
        for flip in range(width):
            for residue in range(3):
                predicted.add(sum(1 << word for word in range(width)
                                  if (word ^ flip).bit_count() % 3 == residue))
        predicted |= {s ^ full for s in predicted}
        assert actual == predicted, (m, len(actual), len(predicted))
        totals.append(len(actual))
        previous = actual
    assert totals == [4, 12, 44, 132, 260, 580, 1028]
    print("Balanced subsets in dimensions 1–7, classified exactly:", totals)


if __name__ == "__main__":
    main()
    classification_check()
