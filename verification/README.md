# Verification record

| | |
|---|---|
| Lean | 4.35.0, official release, arm64 macOS |
| Mathlib | `v4.35.0`, revision `56a005855ea17e0b0958f73ec801ae140b0a1679`; its dependencies as pinned in `lake-manifest.json` |
| Command | `lake build`, after deleting the project's build directory |
| Result | `Build completed successfully (9177 jobs).`, exit code 0, 2026-12-05 |

All 126 project modules (105 under `Zeta23/`, the sixteen proof files, `Challenge`, `Solution`,
`Statements`, `Verify`) were compiled from source in that run. Mathlib and its dependencies were
taken from prebuilt object files at the pinned revisions.

## Files

- `build.log`: full output of the command; `build_exit.txt`: its exit code. The warnings are linter
  and deprecation messages and `declaration uses sorry` for the twelve theorems of `Challenge.lean`.
- `axioms.txt`: every `depends on axioms` line of `build.log`, 75 lines, each showing `propext`,
  `Classical.choice`, `Quot.sound` only. The lines of `Verify.lean` cover the twelve theorems
  proved from the proof modules (`Verify.…`), the same twelve proved from `Solution.lean`
  (`Verify.solution_…`), the twelve theorems of `Solution.lean` themselves (`LFunctionGaussian.…`)
  and the theorems for `ζ(s) · L(s, χ₅)`; the lines of `AxiomCheck.lean` are printed by the proof
  modules about their own theorems.
- `grep.txt`: word search for `sorry`, `axiom`, `native_decide`, `admit` in all `.lean` files. Every
  hit is inside a comment or docstring except the twelve placeholder proofs of `Challenge.lean`,
  which are required there.
- `closure.txt`: the 105 modules of zeta23 in this repository.
- `port.py`, `repairs.py`: the scripts that produce the 121 ported files from the two source
  checkouts: `port.py <zeta23 folder> <lg folder> . verification/closure.txt`, then `repairs.py .`.
- `port_check.py`, `port_check.txt`, `repairs.diff`: `port_check.py <zeta23 folder> <lg folder> .`
  recomputes the import closure in the source, redoes the mechanical port and compares it with
  every ported file here (107 identical, 14 with the edits of `repairs.diff`); checks the `module`
  header and the length of every `.lean` file and the size of `Challenge.lean`; repeats the keyword
  search with comments removed (the only keyword found is the `sorry` of `Challenge.lean`).
- `PrintChallenge.lean`, `PrintSolution.lean`, `statement_Challenge.txt`, `statement_Solution.txt`:
  the definitions and the types of the twelve theorems, printed fully elaborated (`pp.all`) from
  `Challenge` and from `Solution` with `lake env lean verification/PrintChallenge.lean` and the
  same for `PrintSolution.lean`. The two outputs are identical byte for byte.

## Not done

- Comparator (`lake comparator`, or Palomar's workflow) was not run. The comparison of the two
  printouts above is a weaker substitute: it shows that the statements and the definitions
  elaborate to the same terms in both modules, and `Verify.lean` shows the axioms.
- No independent kernel (con-ron, con-leche) was run.
- The workflow `.github/workflows/palomar-preflight.yml` has not been run.
