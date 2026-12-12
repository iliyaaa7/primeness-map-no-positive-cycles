# No positive periodic orbits for the primeness-measuring map

Iliya Ravesh · December 2026

This preprint answers the periodicity question in MathOverflow 357963. For the map that counts ordered pairs \((a,b)\) with \(1<a,b<n\) and \(n\mid ab\), zero is the only periodic point. Every orbit either reaches zero or tends to infinity.

- [Paper (PDF)](paper/MO357963.pdf)
- [LaTeX source](Manuscript.tex)
- [Lean verification](MO357963.lean)

The manuscript gives the complete proof. The Lean file checks the maximum-of-a-cycle argument under a local growth hypothesis and the final square inequality. The manuscript proves the arithmetic that establishes the local growth hypothesis for this map.

## Reproduce the checks

With [Elan](https://github.com/leanprover/elan) installed, run the following from the repository root.

```sh
lake update
lake exe cache get
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true MO357963.lean
```

The project pins Lean 4.33.1 and the Mathlib revision in `lakefile.toml`. To compile the paper, run `pdflatex Manuscript.tex` twice.

## AI assistance

OpenAI Codex developed the argument and the Lean verification and drafted the manuscript. The Lean kernel checked the two declarations in the accompanying file.

[Original question](https://mathoverflow.net/questions/357963) · [Left to Solve entry](https://lefttosolve.com/p/mo-357963)

## Finite benchmark

[VerifiedTarget.lean](VerifiedTarget.lean) proves the five values and the congruence for every integer from 1 through 60 in the Left to Solve target. Run `lake env lean VerifiedTarget.lean` after setup. This finite calculation does not establish the absence of positive cycles. The manuscript addresses that separate question. OpenAI Codex assisted with the verification.
