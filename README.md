# Cubical conservativity · verification files

[![Lean CI](https://github.com/Galuisss/cubical-conservativity-verification/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/Galuisss/cubical-conservativity-verification/actions/workflows/lean.yml)

Companion to *Conservativity of De Morgan Cubical Type Theory*.

## Lean 4

Run from this directory with Lean 4.36.0 (the version in `lean-toolchain`).
Both files use only the built-in library.

```sh
lean GlueDiagonal.lean
lean CubeSite.lean
```

* `GlueDiagonal.impossible` turns a code type in `Type u` for all of
  `Type u`, with a propositional decoding law, into a contradiction.
  The diagonal follows A. J. C. Hurkens,
  [A Simplification of Girard's Paradox](https://doi.org/10.1007/BFb0014058), §3.
* `CubeSite` checks the three-element interval, the endpoint substitution
  lemma (`faces`), face quantification (`allFaces`, `cylinder`) and the
  incompatibility of two interval-valued reductions (`noIntervalForall`).
  Each file ends with axiom reports.

### Reproducing the Lean CI checks

Build both libraries and run the statement and axiom audit. The export
includes all safe declarations of both libraries, including private
lemmas, together with their dependencies. Run these commands in Bash.

```bash
lake build --wfail
lake env lean -DwarningAsError=true Audit.lean
lake env lean -DwarningAsError=true ExportRoots.lean > .lake/roots
mapfile -t roots < .lake/roots
test "${#roots[@]}" -gt 0
lake env leanexport CubeSite GlueDiagonal -- "${roots[@]}" > .lake/proofs.ndjson
lake env leanchecker --from-export .lake/proofs.ndjson
lake env nanoda_bin nanoda.json < .lake/proofs.ndjson
```

The Lean kernel replays the exported declarations. Nanoda checks the
same export independently and rejects axioms outside `propext`,
`Classical.choice` and `Quot.sound`. The diagonal uses no axioms.
The interval lemmas in the audit use only `propext`.

## Agda

Use the built-in modules of [Agda 2.9.0](https://github.com/agda/agda/releases/tag/v2.9.0).
The source files select their own cubical options.

```sh
agda --no-libraries --ignore-all-interfaces --double-check GlueLevels.agda
agda --no-libraries --ignore-all-interfaces --double-check Forall.agda
```

Each command succeeds and checks a closed term named `impossible` of
a locally declared empty datatype. `GlueLevels.agda` uses an empty-face
instance of mixed-level Glue and also defines `all : (B : Set) → B`.
`Forall.agda` uses interval-valued face quantification and diagonal
substitution with Glue disabled.

For [Agda 2.8.0](https://github.com/agda/agda/releases/tag/v2.8.0), run
the first command unchanged and check a copy of the second module with
the older option spelling and full cubical mode.

```sh
work=$(mktemp -d)
sed '1s/--cubical=no-glue/--cubical/' Forall.agda > "$work/Forall.agda"
(cd "$work" && agda --no-libraries --ignore-all-interfaces --double-check Forall.agda)
```

The conservativity comparison for same-level Glue and face-lattice
quantification is a mathematical proof in the paper. The Agda files
test the different primitive rules of the indicated releases.
