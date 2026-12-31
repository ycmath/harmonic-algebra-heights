# Reading the principal ideal height paper

**Won Chul Yang · Independent Researcher · Preprint v0.1**

## The question

Suppose the entire Ehrhart polynomial and the number of minimal harmonic algebra generators in every bidegree are known. What can still change in the ring if one forgets its grading? What single further observation determines the size of the ambiguity?

## Four checks on the argument

1. **The underlying ring.** Section 4 measures the greatest height of a prime minimal over any nonzero principal ideal and the least number of almost integral fractions that can be adjoined to obtain a Noetherian ring. The same integer controls both extrema and the dimension of the quotient by the height variable. The proofs allow nonhomogeneous principal ideals and arbitrary ring isomorphisms. The chart lemma treats the full support of each element.
2. **The order of choices.** In Theorem 1.2 a grade shift is fixed before a finite list of polynomial requests. Each sufficiently large dimension then permits one common reference for that list. The construction chooses the data along with the reference. It does not start from a prescribed arbitrary fibre. The requested coefficients concern the ratio of two unit series. Multiplication by the height variable extends the *cross-multiplied* interior identity by one row. See `Persist.Horizon.Audit.prescribe_list`.
3. **The two sides of the question.** Fixed initial rows leave linearly many possible positive values in large dimension. Even so, generation in height one and the truth of reciprocity are visible in this class from a generator row at height two. The first moment at the dimension-selected height in Theorem 1.4 reads the actual value. Its modulus must satisfy the stated strict inequality. The fixed binary message bound in Corollary 10.2 measures information, with no bound on the cost of computing a row.
4. **The example.** The signed table in Section 11 has its own proof for an enlarged collection of allowed blocks at capacity 12. Some costs in the printed table are incomparable by divisibility. Section 11 and `Persist.Horizon.Audit.Legacy.witness` both verify the pair separately. Nothing requires the parameters of this table to belong to the chain family used for the general theorem.

## Prior work and the companion

Large heights of principal ideals are already familiar in non-Noetherian rings. Section 1.5 cites the height formula in earlier work on rings of the form D + XB[X]. The issue here is simultaneous identification and variation on actual harmonic algebras, with infinitely many matching generator counts. The position of the grade shift, its factorial obstruction and the dimension-dependent observation limit the scope of that variation.

The companion on graded reciprocity studies inversion, arbitrary partners in free joins, and a different simultaneous realization problem. Sections 1 and 12 identify shared constructions. The present proof of the zero case compares both ends of the normalized series within this family. This proof project includes its own foundations and has no import of the companion's main results.

## Finite computations

- `checks/witness631.py` decodes the signed table in the LaTeX source column by column and compares each of its 49 entries with the Lean parameters. The code forms residue boxes and enumerates cost-preserving cuts. It checks a common ordinary numerator, the first generator row, and the 18 coefficients determining all later generator rows. It computes the moment at height 640 and the value at height 118097 by coefficient extraction before applying either decoder. Each side uses 79 blocks in dimension 631. Both readers give 40 on the first side and 39 on the second.
- `checks/boundaries.py` tests both six-dimensional orientations at primes 7, 11 and 13. At the excluded endpoint 7 the rule returns 6 twice, incorrectly, as expected. It also checks a reflexive triangle outside the split-denominator hypothesis where the fixed-value formula fails.

There were no unexpected discrepancies. The two deliberate failures at the endpoint and the separate triangle failure are retained in the JSON. These computations illustrate the hypotheses. The general proof and the exact 631-dimensional existence statement are in the Lean source. The material accompanies a research preprint.
