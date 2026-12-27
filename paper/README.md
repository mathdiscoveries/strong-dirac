# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/attainment.py` | Exact counts on a fixed knight line along an entire affine parameter ray. | Section 3 | not run for this page; used by `recompute.py` |
| `paper/balance.py` | Check the homogeneous boundary rates directly from the pencil intervals. | Section 4 | not run for this page; used by `recompute.py` |
| `paper/boundary.py` | Verify ordinary boundary intersections for every integer scale in a ray. | Section 3 | not run for this page; used by `attainment.py`, `recompute.py` |
| `paper/geometry.py` | Exact projective incidence in the real affine chart z=1. | not named in the text | not run for this page; used by `attainment.py`, `balance.py`, `boundary.py`, `recompute.py` |
| `paper/hull.py` | Independent replay of the residue-class interval hull using Python integers. | not named in the text | not run for this page; used by `recompute.py` |
| `paper/python_box.py` | The Section 1 Python box of the paper, line for line. | not named in the text | not run for this page; used by `recompute.py` |
| `paper/recompute.py` | Run the Section 1 Python box (python_box.py) and replay all finite checks for strong-dirac draft6. | Sections 1, 3, 4, 7 | not run for this page |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
These records are from earlier runs that were not repeated for this page: `recompute.out`.
They need Python 3 and no other package.

The paper also names files that are not here. Not complete, or not here at all: `draft6/`.

These files belong to the edition 2026-12-27-v11 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. Every file is the original the paper was built with.
