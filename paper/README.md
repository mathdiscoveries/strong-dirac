# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/attainment.py` | Exact counts on a fixed knight line along an entire affine parameter ray. | Section 3 | not run for this page |
| `paper/balance.py` | Check the homogeneous boundary rates directly from the pencil intervals. | Section 4 | not run for this page |
| `paper/boundary.py` | Verify ordinary boundary intersections for every integer scale in a ray. | Section 3 | not run for this page |
| `paper/recompute.py` | Run the Section 1 Python box verbatim and replay all finite checks for strong-dirac draft5. | Sections 1, 3, 4, 7 | not run for this page |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
These records are from earlier runs that were not repeated for this page: `recompute.out`.
They need Python 3 and no other package.

## What was run again, and what was not

On 25 December 2026, on a Linux machine:

- `recompute.py` ran in full with the modules beside it and gave `recompute.out` again. All main results and lemmas of the paper are proved in Lean. Only the calculation of the direction in which the two families grow (`balance.py`) rests on a program.

These files belong to the edition 2026-12-21-v10 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. Every file is the original the paper was built with.
