# Verification of v0.1.0

The Lean sources, arithmetic programs and recorded mathematical results correspond to the [preprint](manuscript/Yang-Harmonic-Algebra-Heights-v0.1.pdf). The proof source and all its mathematical imports are fixed by the [proof manifest](proof/SHA256SUMS).

## Expected scope

| Check | Scope |
|---|---:|
| Project modules | 513 |
| Kernel replay entries, including auxiliary declarations | 6971 |
| Indexed source declarations | 3408 |
| Selected proof-value dependencies | 626 |
| Numbered mathematical results | 25 |
| Distinct formal references in the statement map | 141 |

The counts above describe different tasks. They are not additive. The proof-value paths inspect terms as well as the import structure. The verifier records the axiom union and checks all locally generated logical entries in a fresh Mathlib environment. Compiled project objects are not distributed. The checker treats the indicated upstream packages and Lean itself as trusted inputs.

The article and the supplementary code describe how the finite checks are performed. The [reader's guide](GUIDE.md) specifies their limits. Arithmetic outputs are in [checks](checks/). These examples do not replace the general proofs.

To rebuild the paper, copy the TeX files out of the tree and compile from that directory. All diagrams are built from the TeX inputs.

```sh
TEXDIR=$(mktemp -d)
cp manuscript/*.tex "$TEXDIR"
(cd "$TEXDIR" && SOURCE_DATE_EPOCH=1798761600 tectonic Heights.tex)
```

The [statement register](CLAIM_LEDGER.json) contains every labeled theorem, proposition, lemma and corollary. Its source coordinates refer to this exact preprint. Textual priority, literary attributions, interpretations and author declarations are not properties verified by the kernel.
