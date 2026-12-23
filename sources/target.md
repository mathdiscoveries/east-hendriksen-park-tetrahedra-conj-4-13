# The stable count of integer tetrahedra with given longest edge and perimeter

## Published source

James East, Michael Hendriksen and Laurence Park, *On the enumeration of integer
tetrahedra*, Computational Geometry: Theory and Applications 109 (2023) 101915,
doi:10.1016/j.comgeo.2022.101915, [arXiv:2112.00899](https://arxiv.org/abs/2112.00899).
Quotations follow arXiv version 1. The journal text has not been compared [to check].

An integer tetrahedron is a nondegenerate tetrahedron in Euclidean three-space whose six edge
lengths are integers. The paper writes ^d t_n for the number of integer tetrahedra, up to
congruence, with longest edge d and perimeter n, where the perimeter is the sum of the six edge
lengths. Mirror images are congruent.

### Section 4.4

> Conjecture 4.13. For suitably small k (approximately 0 ≤ k < d), we have ^d t_{6d−k} = a_k,
> where a_k is defined in (4.12). (Note then that for such k, ^d t_{6d−k} would depend only on k,
> and not on d.)

Formula (4.12) is

    a_k = (k⁴ + 42 k² + b_k) / 96,

where b_0 = 96 and, for k ≥ 1, the value of b_k depends on k modulo 12:

| k mod 12 | 0 | 1, 5, 7, 11 | 2, 10 | 3, 9 | 4, 8 | 6 |
|---|---|---|---|---|---|---|
| b_k | 192 | 53 | 104 | 117 | 128 | 168 |

The paper adds the numerical remark that "it appears that for fixed d, the last
value of n for which ^d t_n is not this 'stable' value is ⌈5.035d⌉".

### Section 4.3

Formula (4.10) states ^d t_{3d+5} = 2d + 15 for d ≥ 1111. The paper observes it numerically and
says "We have not attempted to prove (4.10)".

## Results

Put α = √6 − √2 = 4 sin(π/12) = 1.03527618...

**A. Conjecture 4.13 for every d.** If d ≥ 0, k ≥ 0 and k < (2 − √6 + √2) d, then
^d t_{6d−k} = a_k. In terms of the perimeter, ^d t_n = a_{6d−n} whenever (4 + α) d < n ≤ 6d.

**B. The exact stable range.** For d ≥ 1 let σ(d) be the largest value of x + y over integers
1 ≤ x, y ≤ d with arcsin(x/2d) + arcsin(y/2d) ≤ π/6 (and 0 if there is no such pair). For every
d ≥ 2 and every n ≤ 6d,

    ^d t_n = a_{6d−n}   if and only if   n > 4d + σ(d).

**C. The value of σ(d).** Let E be the set of d for which q = ⌊αd⌋ is odd, q = 2m + 1, and
arcsin(m/2d) + arcsin((m+1)/2d) > π/6. For d ≥ 2, σ(d) = ⌊αd⌋ if d is not in E, and
σ(d) = ⌊αd⌋ − 1 if d is in E.

**D. The sharp form.** For d ≥ 1, the statement "for every n ≤ 6d, ^d t_n = a_{6d−n} exactly when
n > (4 + α) d" is true if and only if d is not in E. The least element of E is

    d* = 12386952821778676874628937202524952006243.

For every d in E the perimeter n = 4d + ⌊αd⌋ is at most (4 + α) d and ^d t_n = a_{6d−n}.

**E. The printed approximate range.** For d ≥ 1, the equality ^d t_{6d−k} = a_k holds for all
0 ≤ k < d if and only if d ≤ 28. At d = 29 and k = 28 the count is 6744, while a_28 = 6747. The
paper says "approximately 0 ≤ k < d", so this makes its range precise and does not contradict it.

**F. An upper bound.** ^d t_{6d−k} ≤ a_k for all d and all 0 ≤ k ≤ 6d.

**G. The meaning of a_k.** a_k is the number of ways, up to relabelling the four vertices, to
label the six edges of a tetrahedron by nonnegative integers with sum k, at least one of them
zero. The labels are the deficits d − (edge length).

**H. Realizability of six real lengths.** Let D be real, and let six positive real numbers, each
at most D, be assigned to the pairs of four vertices. If their sum exceeds (4 + α) D, they are the
edge lengths of a nondegenerate tetrahedron.

**I. Four coplanar points.** Four points in a common plane with mutual distances at most D have
distance sum at most (4 + α) D. For D = 1 the value 4 + α is attained.

**J. Formula (4.10).** ^d t_{3d+5} = 2d + 15 for every d ≥ 1111.

**K. The threshold in (4.10).** At d = 1110 the count is 2236, while 2d + 15 = 2235.

## Outline of the argument

1. A tetrahedron is determined up to congruence by its edge lengths up to relabelling. With
   deficits d − (edge length), ^d t_{6d−k} counts the relabelling orbits of deficit labellings
   with sum k that are realizable. All orbits are counted by a_k (Burnside's lemma), which gives
   F and G.
2. Six lengths that are not realizable and have a large sum can be increased, without exceeding D,
   to the mutual distances of four coplanar points with two crossing segments of length D. A
   trigonometric estimate bounds their sum by (4 + α) D. This gives H and I, and then A.
3. The bound is attained by an equilateral triangle of side D together with a fourth point at
   distance D from one vertex, on the bisector of the angle there. For integer labellings, consider
   those with an equilateral face ABC of side d, BD = d, AD = x and CD = y. Such a labelling is
   realizable exactly when arcsin(x/2d) + arcsin(y/2d) > π/6. If d ≥ 2 is not in E, one of them
   fails at perimeter 4d + ⌊αd⌋. If d is in E, then αd is so close to an integer that, by a quantitative
   form of step 2, no other labelling can fail at that perimeter. This gives B, C and D.
4. The least element of E is found from the continued fraction of α.
5. For large d, a tetrahedron with perimeter 3d + 5 is thin. The realizable
   labellings are listed by an elementary estimate of the Cayley-Menger determinant. This gives J
   and K.
