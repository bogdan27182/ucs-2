/*
 * Check of small families, Section 7 of the paper.
 *
 * The program lists all families K of subsets of [n], n <= 5, that contain the
 * empty set and are closed under intersection. For each weight s = k/20 with
 * k = 21, ..., 30 (that is, s = 1.05, 1.10, ..., 1.50) it checks the conclusion
 * of Theorem 2.1 with omega = 1 and all weights equal to s:
 *
 *     P(i in X) < 1/(1+s) for some i, unless K consists of all subsets of [n].
 *
 * Here P(X = x) is proportional to s^(n-|x|), hence to the integer
 * 20^|x| * k^(n-|x|). The condition for i is therefore
 *
 *     (20 + k) * (mass of the x in K with i in x) < 20 * (mass of K),
 *
 * and all numbers are integers below 2^63.
 *
 * Subsets of [n] are the numbers 0, ..., 2^n - 1, and x & y is the
 * intersection. A family is a 32-bit mask. The sets are treated in increasing
 * order. Since (x & y) <= x, the sets chosen before x decide whether x can be
 * added, and each family is listed once.
 *
 * Build and run:  cc -O2 small_families.c -o small_families && ./small_families
 */
#include <stdint.h>
#include <stdio.h>

enum { MAXN = 5, KMIN = 21, KMAX = 30 };

static int n;
static uint32_t family;
static int64_t mass[KMAX + 1][1 << MAXN];
static long long families, failures;

static void check_family(void)
{
    uint32_t all = (uint32_t)((UINT64_C(1) << (1 << n)) - 1);

    families++;
    if (family == all)
        return;
    for (int k = KMIN; k <= KMAX; k++) {
        int64_t total = 0, containing[MAXN] = {0};
        int found = 0;

        for (int x = 0; x < 1 << n; x++) {
            if (!(family >> x & 1))
                continue;
            total += mass[k][x];
            for (int i = 0; i < n; i++)
                if (x >> i & 1)
                    containing[i] += mass[k][x];
        }
        for (int i = 0; i < n; i++)
            if ((20 + k) * containing[i] < 20 * total)
                found = 1;
        if (!found) {
            failures++;
            printf("failure: n = %d, s = %d/20, family %08x\n", n, k, (unsigned)family);
        }
    }
}

static void extend(int x)
{
    if (x == 1 << n) {
        check_family();
        return;
    }
    extend(x + 1);
    for (int y = 0; y < x; y++)
        if ((family >> y & 1) && !(family >> (x & y) & 1))
            return;
    family |= UINT32_C(1) << x;
    extend(x + 1);
    family &= ~(UINT32_C(1) << x);
}

int main(void)
{
    long long bad = 0;

    for (n = 1; n <= MAXN; n++) {
        for (int k = KMIN; k <= KMAX; k++)
            for (int x = 0; x < 1 << n; x++) {
                mass[k][x] = 1;
                for (int i = 0; i < n; i++)
                    mass[k][x] *= (x >> i & 1) ? 20 : k;
            }
        families = failures = 0;
        family = 1;
        extend(1);
        printf("n = %d: %lld families, %lld failures\n", n, families, failures);
        bad += failures;
    }
    puts(bad ? "FAIL" : "PASS");
    return bad != 0;
}
