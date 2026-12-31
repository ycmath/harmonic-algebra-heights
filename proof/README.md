# Prescribing principal ideal heights in harmonic algebras with the same Ehrhart and generator data

**Won Chul Yang · P10B v0.1 · Lean 4 proof supplement**

The entry file is `lean/HeightsMain.lean`. Every project import is included. Keep this proof directory separate from its companion. The two papers use some of the same module names with different selections of lemmas. Neither package imports the other one's project.

## Verify this copy

Use Lean 4.28.0 and the Lake packages pinned in `lake-manifest.json`. To provision a new package directory, run `lake exe cache get` in a disposable copy with this Lake manifest, Lean toolchain and lakefile. Existing packages at these revisions with prebuilt Mathlib can be used directly. The offline checker uses Python 3.10 or newer and its standard library. Run from this directory, setting the path to that package directory.

```sh
python3 -IB fresh.py --inventory
python3 -IB fresh.py --packages /path/to/.lake/packages --output ../rebuild --jobs 4
```

Only the second command compiles the proofs. Use `--lean /path/to/bin/lean` for an installation outside Elan's usual toolchain directory. The output must be outside this directory. The command creates a fresh job including `result.json`, the compiler logs and both term-dependency tables. It stops on a mismatch.

The checker isolates the search path, verifies package revisions and rebuilds all 513 project modules from source. It then replays the logical declarations in a fresh Mathlib environment with Lean's kernel. The imported Lean toolchain and Mathlib are trusted dependencies. No imported project objects, native decision or unproved project declarations are needed. Generated compiler helpers are listed separately and excluded from the logical closure. Positive and negative checks cover the declaration inventory, the transitive axioms, selected proof dependencies, a deliberate type error and a forbidden axiom. Allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Reading the proof

- `lean/WgFamily.lean` defines the actual class. `lean/ConeFrame.lean` and `lean/HeightActual.lean` treat arbitrary almost integral fractions and primes minimal over principal ideals in the underlying ring.
- `lean/PrescriptionList.lean`, `lean/Realization.lean` and `lean/SharpPair.lean` connect those results with the same reference simplex, the ordered quantifiers of the prescription theorem and a delayed unit transfer. `lean/Many.lean` supplies the lower bound on the number of rings.
- `lean/SignedLevels.lean` works directly with integral signed degrees. `lean/ChartSupport.lean` concerns the support of inhomogeneous elements and the missing powers. `lean/IntegralTrace.lean` realizes arbitrary signed combinations at one scale.
- `lean/DiagFinal.lean` proves the factorial obstruction. The unshifted subgroup is given existentially. The exact optimum for the shift and an algorithm computing that subgroup remain open.
- `lean/Moment.lean` and `lean/HeightsRead.lean` recover the two extrema and the quotient dimension from one actual moment. `lean/PeriodEnds.lean` proves both leading terms for the same split presentation. `lean/MomentBits.lean` supplies the binary message bounds. `lean/SingleHeight.lean` gives the alternative at grade variable 2. The finite alphabet counts are separate from any assertion about computational effort.
- `lean/LegacyWitness.lean` concerns the 631-dimensional example. It proves the two readings and the ungraded invariants using a separate twelve-unit construction. No membership in the divisibility-chain family is assumed for that construction.

`plan.json` names the 23 entry checks. `proof-index.json` maps declarations to exact source locations. The checker tests 626 selected reachability claims using expression values alone, in addition to recording dependencies from types. These are checks on terms, not a semantic comparison of Lean with English prose. The theorem table in this distribution makes that comparison and records its limits.
