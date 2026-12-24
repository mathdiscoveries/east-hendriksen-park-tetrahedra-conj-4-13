# The stable count of integer tetrahedra with given longest edge and perimeter (Lean 4)

> **Disclosure:** Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Let ^d t_n be the number of nondegenerate tetrahedra with integer edge lengths, up to congruence,
whose longest edge is d and whose edge lengths add up to n. East, Hendriksen and Park conjectured
that for small k the count ^d t_(6d−k) is a number a_k that does not depend on d, and gave a formula
for a_k (Conjecture 4.13 and formula (4.12) of [arXiv:2112.00899](https://arxiv.org/abs/2112.00899)).
This package proves the conjecture for every d and every k < (2 − √6 + √2) d, determines the exact
range of edge sums on which the stable value is taken, and proves formula (4.10) of the same paper,
^d t_(3d+5) = 2d + 15 for d ≥ 1111.

## Scope and Verified Claims

All **14 of 14** compared theorems are proved with no added hypotheses. They are declared in
`Challenge.lean`, proved in the library, exported through `Solution.lean` and listed in
`comparator.json`. `EastHendriksenParkTetrahedra/Verify.lean` prints the axioms of `233` theorems (the 14 compared ones and
219 supporting ones), and `EastHendriksenParkTetrahedra/Sanity.lean` contains `41` theorems that test the definitions and
show that the hypotheses can be met. There is no `sorry` outside `Challenge.lean`, no
`native_decide`, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`.

The submitted `comparator.json` lists 14 theorems in `theorem_names` and
has no `definition_names` list. No definitions receive separate comparison
credit. The local specification check in `receipt.json` ran 18 definition
checks. The kernel fidelity surface lists 15 entries, comprising 13 named
declarations and two constructors. The axiom queries import the proved library.

All counting indices below are natural numbers. Write a_k for the printed stable value and α = √6 − √2.
Let σ(d) be the largest x + y over integers 1 ≤ x, y ≤ d with
arcsin(x/(2d)) + arcsin(y/(2d)) ≤ π/6, or 0 if no such pair exists. Let E consist of the natural
numbers d with ⌊αd⌋ = 2m + 1 odd and arcsin(m/(2d)) + arcsin((m+1)/(2d)) > π/6.

1. `conjecture_4_13`: For all natural numbers d and k with k < (2 − √6 + √2) d, the number of integer tetrahedra up to congruence with longest edge d and edge sum 6d − k equals a_k.
2. `stable_range_iff`: For every d ≥ 2 and every n ≤ 6d, ^d t_n = a_{6d−n} if and only if n > 4d + σ(d).
3. `legMax_value`: For every d ≥ 2: if d is not in E then σ(d) = ⌊αd⌋, and if d is in E then σ(d) + 1 = ⌊αd⌋.
4. `sharp_form_iff`: For every d ≥ 1, the statement "for all n ≤ 6d, ^d t_n = a_{6d−n} if and only if n > (4 + α) d" holds if and only if d is not in E.
5. `isLeast_exceptional`: d* = 12386952821778676874628937202524952006243 belongs to E, and every element of E is at least d*.
6. `exceptional_stable`: For every d in E, the edge sum n = 4d + ⌊αd⌋ satisfies n ≤ (4 + α) d and ^d t_n = a_{6d−n}.
7. `printed_range_iff`: For every d ≥ 1, the equality ^d t_{6d−k} = a_k holds for all 0 ≤ k < d if and only if d ≤ 28.
8. `printed_range_failure`: ^29 t_146 = 6744, where 146 = 6·29 − 28, and a_28 = 6747.
9. `tetraCount_le_stableValue`: For all d and k with k ≤ 6d, ^d t_{6d−k} ≤ a_k.
10. `deficitOrbits_eq_stableValue`: For every k ≥ 0, the number of deficit labellings with sum k, up to relabelling the four vertices, equals a_k.
11. `realizable_of_large_edgeSum`: Let D be a real number and let x assign to each pair of distinct indices i, j in {0, 1, 2, 3} a real number x(i, j) = x(j, i) with 0 < x(i, j) ≤ D. If the sum of the six values exceeds (4 + α) D, there are four points of Euclidean three-space, not in a common plane, with mutual distances x(i, j).
12. `coplanar_edgeSum_sharp`: Four points of Euclidean three-space that lie in a common plane and have mutual distances at most D have distance sum at most (4 + α) D. There are four coplanar points with mutual distances at most 1 and distance sum exactly 4 + α.
13. `formula_4_10`: For every d ≥ 1111, ^d t_{3d+5} = 2d + 15.
14. `formula_4_10_threshold`: ^1110 t_3335 = 2236, where 3335 = 3·1110 + 5. The formula would give 2235.

The short comments on the Lean declarations use the bounds in their theorem
headers. In particular, the formula for σ in item 3 starts at d = 2. At d = 1
the only candidate (1, 1) fails the angle test, so σ(1) = 0 even though
⌊α⌋ = 1 and 1 is outside E. Items 4 and 7 start at d = 1. The perimeters in
items 4 and 9 range from zero through 6d. In the continued fraction certificate
the exclusions apply only to the indicated intervals below d*, whose endpoint
d* itself belongs to E.

The paper describes its range as "approximately 0 ≤ k < d". Theorems 7 and 8 make that range precise
and do not contradict the paper.

The research record behind this package also discusses edge sums 3d + k for general k, the limit in
Conjecture 4.1 of the paper, the exact shortfall at the boundary, and numerical tables. These are not
formalized here.

## Layout

- `Challenge.lean`, `Solution.lean`, `comparator.json`: the statements without proof, the proofs, and
  the comparator configuration.
- `EastHendriksenParkTetrahedra/Defs.lean`: definitions.
- `EastHendriksenParkTetrahedra/Embed.lean`, `Trig.lean`, `Rhombus.lean`, `Path.lean`, `Threshold.lean`: six real lengths, the
  Cayley-Menger polynomial and the bound for four coplanar points.
- `EastHendriksenParkTetrahedra/Count.lean`, `Burnside.lean`: from tetrahedra to orbits of labellings, and their number.
- `EastHendriksenParkTetrahedra/Gap.lean`, `Legs.lean`, `Exact.lean`, `Least.lean`: the exact stable range and the exceptional
  set.
- `EastHendriksenParkTetrahedra/Compute.lean`: the count at longest edge 29 and edge sum 146.
- `EastHendriksenParkTetrahedra/Thin.lean`: edge sum 3d + 5.
- `EastHendriksenParkTetrahedra/Main.lean`: the main theorems.
- `EastHendriksenParkTetrahedra/Verify.lean`, `EastHendriksenParkTetrahedra/Sanity.lean`: axiom report and definition tests.

## Prior Work and Antecedents

- **James East, Michael Hendriksen, and Laurence Park** (2023), *"On the enumeration of integer tetrahedra"* (`https://arxiv.org/abs/2112.00899`) — States the conjecture and the two formulas. Published in Comput. Geom. Theory Appl. 108 (2023), 101915, doi:10.1016/j.comgeo.2022.101915. Journal pages 21–24 agree with arXiv version 1 on Conjecture 4.13 and on the count and onset in (4.10).
- **Zixuan He** (2026), *"The sharp stability window for high-perimeter integer tetrahedra"* (`https://doi.org/10.5281/zenodo.25116445`) — The abstract states the strict window and gives a balanced lost orbit in the loss range. At the odd boundary it describes testing every orbit. Only the indexed abstract was available.
- **Zixuan He** (2026), *"Parity and exact intercepts near the minimum tetrahedron perimeter"* (`https://doi.org/10.5281/zenodo.25124294`) — The abstract states formula (4.10) for d >= 1111. Only the indexed abstract was available.
- **Charles Audet, Pierre Hansen, and Frédéric Messine**, *"Extremal problems for convex polygons—an update"* (`https://doi.org/10.1090/fic/055/01`) — Tamvakis perimeter bound. The proof here derives its own quantitative estimates.
- **Zixuan He** (2026), *"Fixed-perimeter tetrahedra: the leading constant, vanishing quartic term and exact involution fibres"* (`https://doi.org/10.5281/zenodo.25117508`) — The abstract sums over diameters at fixed perimeter. Only the indexed abstract was available.
- **OEIS Foundation**, *"Number of multigraphs with 4 nodes and n edges"* (`https://oeis.org/A003082`) — Counts unrestricted edge multiplicities before imposing a zero deficit.
- **N. K. Tamvakis** (1987), *"On the perimeter and the area of the convex polygons of a given diameter"* (`https://eigen-space.org/bhms/vol/28A/28A-115-132.pdf`) — Pages 115–116 state the maximum perimeter of a convex quadrilateral of unit diameter. Only the statement was consulted. The planar estimate here is independent.
- James East, Michael Hendriksen and Laurence Park, *On the enumeration of integer tetrahedra*, [arXiv:2112.00899v1](https://arxiv.org/abs/2112.00899v1). Sections 4.3 and 4.4 give Conjecture 4.13 and formulas (4.10) and (4.12). The [journal version](https://doi.org/10.1016/j.comgeo.2022.101915), *Computational Geometry* 108 (2023), 101915, pp. 21–24, agrees with v1 on the conjecture and the count and onset in (4.10).
- N. K. Tamvakis (1987), [*On the perimeter and the area of the convex polygons of a given diameter*](https://eigen-space.org/bhms/vol/28A/28A-115-132.pdf), *Bulletin of the Greek Mathematical Society* 28A, 115–132, Zbl 0654.52004. Pages 115–116 give the quadrilateral perimeter maximum. Only the statement was consulted.
- Charles Audet, Pierre Hansen and Frédéric Messine (2009), *Extremal problems for convex polygons—an update*, doi:10.1090/fic/055/01. The discussion of Tamvakis gives the perimeter maximum underlying the planar bound.
- Zixuan He (2026), DataCite abstracts for *The sharp stability window for high-perimeter integer tetrahedra* (doi:10.5281/zenodo.25116445, version 10.5281/zenodo.25116446) and *Parity and exact intercepts near the minimum tetrahedron perimeter* (doi:10.5281/zenodo.25124294, version 10.5281/zenodo.25124295). The descriptions give the strict window and the formula for d ≥ 1111. The former describes an orbit search for the odd boundary. Here one balanced pair decides it. The description of *Fixed-perimeter tetrahedra: the leading constant, vanishing quartic term and exact involution fibres* (doi:10.5281/zenodo.25117508, version 10.5281/zenodo.25117509) treats total counts. Only the indexed descriptions were available.
- [OEIS A003082](https://oeis.org/A003082) gives the multigraph count before the zero condition.
This package makes no claim of priority for the statements.

## Verification

```sh
lake build EastHendriksenParkTetrahedra EastHendriksenParkTetrahedra.Sanity Solution
lake env lean EastHendriksenParkTetrahedra/Verify.lean
```

Companion page:
https://mathdiscoveries.org/results/east-hendriksen-park-tetrahedra-conj-4-13

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
