"""Exact first moments for randomly scaled Reed--Solomon codes over GF(2^m).

Run with Python 3.10+; pass --exact to print rational means in addition
to the table. D is the required minimum distance; weights below D are bad.
"""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb


def bad_block_counts(m, length, distance):
    """Entry w counts nonzero m-bit block assignments of total weight < D."""
    coefficients = [1] + [0] * (distance - 1)
    block = [comb(m, j) for j in range(m + 1)]
    counts = [1]
    for weight in range(1, length + 1):
        next_coefficients = [0] * distance
        for total in range(weight, min(distance - 1, weight * m) + 1):
            next_coefficients[total] = sum(
                block[j] * coefficients[total - j]
                for j in range(1, min(total - weight + 1, m) + 1)
            )
        coefficients = next_coefficients
        counts.append(sum(coefficients))
    return counts


def scaled_rs_mean(q, length, dimension, bad_counts):
    """Expected number of nonzero words of binary weight below the threshold."""
    numerator = 0
    for w in range(length - dimension + 1, length + 1):
        # Requiring zeros on the complement of the support leaves at most
        # q^(K-N+w) evaluation polynomials. Inclusion-exclusion forbids any
        # additional zeros. The '-1' removes the zero polynomial in each term.
        free = dimension - length + w
        support_count = sum(
            (-1) ** j * comb(w, j) * (q ** (free - j) - 1)
            for j in range(free)
        )
        numerator += (comb(length, w) * support_count * bad_counts[w]
                      * (q - 1) ** (length - w))
    return Fraction(numerator, (q - 1) ** length)


def largest_certified_dimension(q, length, bad_counts):
    """Nested RS evaluation spaces have nondecreasing expected bad-word counts."""
    low, high = 0, length + 1
    while high - low > 1:
        mid = (low + high) // 2
        if scaled_rs_mean(q, length, mid, bad_counts) < 1:
            low = mid
        else:
            high = mid
    return low


def gf4_mul(a, b):
    """Polynomial-basis product modulo X^2 + X + 1."""
    twice_a = (a << 1) ^ (7 if a & 2 else 0)
    return (a if b & 1 else 0) ^ (twice_a if b & 2 else 0)


def verify_gf4():
    """Enumerate 81 scalings and 15 nonzero messages, then test every cutoff."""
    words = [
        [gf4_mul(a, x) ^ b for x in range(4)]
        for a, b in product(range(4), repeat=2) if a or b
    ]
    histogram = [0] * 9
    for multipliers in product(range(1, 4), repeat=4):
        for word in words:
            weight = sum(gf4_mul(c, s).bit_count() for c, s in zip(word, multipliers))
            histogram[weight] += 1
    for distance in range(1, 10):
        exact = scaled_rs_mean(4, 4, 2, bad_block_counts(2, 4, distance))
        empirical = Fraction(sum(histogram[:distance]), 3 ** 4)
        if exact != empirical:
            raise ArithmeticError(f"GF(4) first moments disagree at D={distance}")
    return histogram


def verify_elliptic_gf4():
    """Fixed divisor 2O on y^2+y=x^3: all affine points, evaluated with 1,x."""
    points = [
        (x, y) for x, y in product(range(4), repeat=2)
        if gf4_mul(y, y) ^ y == gf4_mul(gf4_mul(x, x), x)
    ]
    if len(points) != 8:
        raise ArithmeticError("unexpected affine point count")
    words = [
        [gf4_mul(a, x) ^ b for x, _ in points]
        for a, b in product(range(4), repeat=2) if a or b
    ]
    unscaled = [0] * 17
    unscaled[0] = 1
    for word in words:
        unscaled[sum(c.bit_count() for c in word)] += 1
    minimum_counts = [0] * 17
    bad_total = 0
    bit_weights = [[gf4_mul(c, s).bit_count() for s in range(4)] for c in range(4)]
    for multipliers in product(range(1, 4), repeat=8):
        weights = [sum(bit_weights[c][s] for c, s in zip(word, multipliers)) for word in words]
        minimum_counts[min(weights)] += 1
        bad_total += sum(w < 7 for w in weights)
    mean = Fraction(bad_total, 3 ** 8)
    if unscaled[8] != 14 or unscaled[16] != 1 or mean != 12 * Fraction(2, 3) ** 6:
        raise ArithmeticError("elliptic code verification disagrees")
    return unscaled, minimum_counts, mean


def gf16_mul(a, b):
    """Polynomial-basis product modulo X^4 + X + 1, with X represented by 2."""
    result = 0
    while b:
        if b & 1:
            result ^= a
        b >>= 1
        a = (a << 1) ^ (19 if a & 8 else 0)
    return result


def rs64_witness():
    """Enumerate the binary span of the 16 generator rows of one scaled RS code."""
    scales = (15, 1, 1, 8, 9, 13, 7, 13, 3, 8, 5, 2, 6, 13, 13, 7)
    rows = []
    for degree in range(4):
        for bit in range(4):
            row = 0
            for x, scale in enumerate(scales):
                value = 1 << bit
                for _ in range(degree):
                    value = gf16_mul(value, x)
                row |= gf16_mul(value, scale) << (4 * x)
            rows.append(row)
    words = [0]
    for row in rows:
        words.extend([w ^ row for w in words])
    if len(set(words)) != 2 ** 16:
        raise ArithmeticError("binary expansion has the wrong dimension")
    histogram = Counter(w.bit_count() for w in words[1:])
    if min(histogram) != 18 or histogram[18] != 1:
        raise ArithmeticError("explicit RS witness disagrees")
    return scales, min(histogram), histogram[min(histogram)]


def uniform_subspace_mean(n, dimension, distance):
    """First moment for a uniform binary subspace of the specified dimension."""
    bad_nonzero = sum(comb(n, w) for w in range(1, distance))
    return Fraction((2 ** dimension - 1) * bad_nonzero, 2 ** n - 1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exact", action="store_true", help="also print the exact rational means")
    args = parser.parse_args()
    histogram = verify_gf4()
    print("GF(4) [4,2] verification: counts for binary weights 0 through 8")
    print(*histogram)
    unscaled, minima, mean = verify_elliptic_gf4()
    print("Elliptic GF(4), fixed divisor 2O: unscaled binary weight counts",
          {w: count for w, count in enumerate(unscaled) if count})
    print("Minimum distances across all 3^8 scalings",
          {w: count for w, count in enumerate(minima) if count})
    print("Mean nonzero word count below binary weight 7:", mean)
    scales, minimum, multiplicity = rs64_witness()
    print("Explicit RS [64,16] scales", scales)
    print(f"Exhaustive minimum {minimum}, attained by {multiplicity} nonzero word(s)")
    print("RS outer codes with N=q and required binary distance D=ceil(mN/4)")
    print("   q  N   n   K   D     K/N       mean at K       mean at K+1    unstructured mean at K")
    for m in (4, 6, 8):
        q = 2 ** m
        length = q
        n = m * length
        distance = (n + 3) // 4
        counts = bad_block_counts(m, length, distance)
        dimension = largest_certified_dimension(q, length, counts)
        good = scaled_rs_mean(q, length, dimension, counts)
        next_mean = scaled_rs_mean(q, length, dimension + 1, counts)
        baseline = uniform_subspace_mean(n, m * dimension, distance)
        print(f"{q:4d} {length:3d} {n:4d} {dimension:3d} {distance:3d}"
              f" {dimension/length:9.6f} {float(good):15.9g} {float(next_mean):17.9g} {float(baseline):24.10g}")
        if args.exact:
            print(f"    means = {good}, {next_mean}; unstructured mean = {baseline}")


if __name__ == "__main__":
    main()
