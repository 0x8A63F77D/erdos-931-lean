# Erdős problem 931

Fix natural numbers k ≥ l ≥ 3. Consider two intervals of positive integers
a+1 through a+k and b+1 through b+l, where a and b are natural numbers
and a+k ≤ b. Only finitely many pairs (a,b) give products with the same
set of prime divisors. Multiplicities do not matter. Adjacent intervals are
allowed, as is a = 0. The result gives no explicit list or bound on the offsets.

[Challenge.lean](Challenge.lean) states this claim under two names.
[Erdos931.lean](Erdos931.lean) proves `Erdos931.erdos_931` and exposes it
again as `erdos_931`. Both are checked targets in [comparator.json](comparator.json).
The Challenge retains the extended binder from Formal Conjectures. The solution
uses ordinary quantifiers with the same Lean type. No extra mathematical
hypotheses are imposed. The permitted axioms are propext, Classical.choice and
Quot.sound. The two Challenge proof holes are intentional.

## Source layout

The two entry files remain at the root. [Erdos931](Erdos931/) contains
the project modules. Follow [Assembly](Erdos931/Assembly/) for the final
reduction, [Arithmetic](Erdos931/Arithmetic/) and [Curves](Erdos931/Curves/)
for the arithmetic input, and [Geometry](Erdos931/Geometry/) and
[Bounds](Erdos931/Bounds/) for the exclusions. The certificate families are
[Integer](Erdos931/Integer/), [Triple](Erdos931/Triple/),
[FourThree](Erdos931/FourThree/), [FiveThree](Erdos931/FiveThree/) and
[Grid](Erdos931/Grid/). The original directory migration preserved file basenames. The vendored
[OAI](OAI/) hierarchy is unchanged.

## How the argument fits together

[OffsetEquivalence](Erdos931/Assembly/OffsetEquivalence.lean) translates
the offset formulation into a problem about integer pairs. Suppose infinitely
many pairs survive. Equal prime support constrains the radical of the combined
products. The arithmetic part uses joint radical bounds and results on curves
from OpenAI math to pass from this infinite family to a geometric obstruction.
The projective argument compares two maps and the fibres above the marked
points of the two consecutive blocks. Counting these fibres against the
available degree budget constrains the ratio of the degrees.

The boundary cases matter because a weak degree inequality alone leaves
exceptional ratios. [Strict windows](Erdos931/Geometry/Strict/P931StrictAllWindows.lean) excludes
equal degrees and the endpoints. Normalization and the length cutoff then
force k ≤ 24. This bound applies to the hypothetical obstruction. It does
not bound the starting points of individual solutions.

[The assembly theorem](Erdos931/Assembly/P931ProofFromFamilies.lean) takes five families of
certificates. The entry point supplies all five.

* For integral slope d the remaining indices satisfy (l−1)d < k ≤ ld.
  The two integer dispatch lists exhaust the 110 admissible triples with d ≥ 2.
* At nonintegral slope, lengths (3,3), (4,3) and (5,3) have separate
  exclusions. These use the triple certificates, seven systems and the
  five-three case witnesses respectively.
* For the other length pairs, a finite subdivision of the slope range
  reduces the obstruction to the frozen grid witnesses. Endpoint tests
  handle subdivision boundaries as well as open cells.

These exclusions contradict the obstruction obtained from infinitely many
pairs. The finite computation concerns the possible geometric cases, so
the argument does not rely on searching offsets up to a numerical cutoff.

## Sources, responsibility and review

[Wen Zhang](https://orcid.org/0009-0008-7484-6662) is the author and
responsible maintainer. AI agents contributed substantially to the mathematical
argument, Lean code, certificate generation, compatibility changes, automated
checks, internal review and writing. The author directed the work and accepts
responsibility for this release. No claim of line-by-line human verification,
independent peer approval or priority is made.

[Erdős Problems 931](https://www.erdosproblems.com/931) supplies the question.
The [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/cf95275ab9c511809aadb90ee53855a2c9054188/FormalConjectures/ErdosProblems/931.lean)
supplies the target proposition. The proof incorporates 748 modules from
[OpenAI math](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean).
See [NOTICE](NOTICE) for attribution and modified files. The project is
distributed under [Apache-2.0](LICENSE). External packages retain their own licences.

An earlier version had a clean Lean 4.34.1 replay. The migration received
an incremental Windows Lean 4.36.0 check. Internal checks covered statement
alignment, certificate dispatch and recorded axiom dependencies. The revised
binder was checked for definitional equality. These checks do not establish a
clean build of this exact release or a successful Palomar verification.

## Reproduction

Use Lean 4.36.0 and the committed Lake manifest. Mathlib is pinned to
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. In a fresh checkout run

```sh
sha256sum --quiet -c SHA256SUMS
lake exe cache get
lake build Challenge
lake build Erdos931
```

Expect warnings about the two Challenge placeholders and extended binder.
The solution is large and may require hours to build. The manual Palomar
workflow checks a specified main commit using the standard hosted profile.
It may reach hosting limits. Its report is advisory and does not register
the result. See [formalization.yaml](formalization.yaml) for metadata.

### Reconstructing the migration

Two AI-assisted semantic reviews examined the migration, including
the five certificate families. Neither identified a mathematical blocker.
One provenance gap affects reconstruction of
[StrictLateFourLogDerivative](Erdos931/Geometry/Late/StrictLateFourLogDerivative.lean).
The migration list omitted the first insertion of `omit [CharZero K] in`
immediately before `theorem strictLogValue_ne_zero`. Its recorded replacement
inserts the same line again. The distributed file deliberately contains
both lines. No further edit is needed to build this checkout.

The hashes below refer to the [original layout](https://github.com/0x8A63F77D/erdos-931-lean/tree/5a23c229b093f99e21ba0fd27596555d49b29bca). Before checking them, restore the import of `Conjectures.Erdos.P931.StrictLateFourLogProducts`. To reproduce the sequence, remove both consecutive directives at that
theorem only, then restore them one at a time using LF line endings.
The SHA-256 digests in order are

```text
019bbcc5337106b2670367a8fcc78552b886c1ad558ebfb6642534eb5d30459e
15379372af904d1baf7c40592aa1afae22e333b72a19efd5d902d3a96419933d
7a6df15b599b40333734027c9ea0b3aa12dd7f61c39cf224c046585e14a391ae
```

The second directive repeats the exclusion of an unused section instance.
Local strict compilation checked this case. The historical per-module
build evidence was incomplete for independent inspection. These reviews
did not perform a clean Linux replay of the full Lean 4.36.0 project.

## Checking the directory migration

[The move table](verification/moves.tsv) lists the original and current
paths separated by a tab. From a fresh checkout, run
`python3 verification/layout.py /path/to/original-checkout` with Lean 4.36
on PATH and a clean checkout of commit
`5a23c229b093f99e21ba0fd27596555d49b29bca` as the argument.
The script compares source bytes after rewriting import names only and uses
Lean's import parser to compare both graphs, including visibility flags.
This structural check does not compile the proofs.

## Replay optimization

Run the preceding directory migration check at commit
`39b8982bf9e5ee37fb534ca0e59d4d1323b40332`, before the optimization.
With that commit available locally, run `python3 verification/replay.py`
from the candidate checkout. This reconstructs all generated changes in a
temporary directory, checks the frozen inputs and lists the files for direct review in the output.
These include
[IntegerDense](Erdos931/Integer/IntegerDense.lean),
[IntegerFastChecks](Erdos931/Integer/IntegerFastChecks.lean),
[IntegerLUFast](Erdos931/Integer/IntegerLUFast.lean),
[IntegerMultiChecks](Erdos931/Integer/IntegerMultiChecks.lean),
[IntegerKernelLift](Erdos931/Integer/IntegerKernelLift.lean),
[IntegerShardCover](Erdos931/Integer/IntegerShardCover.lean),
[IntegerMultiProducts](Erdos931/Integer/IntegerMultiProducts.lean),
[IntegerOrdinaryCover](Erdos931/Integer/Ordinary/IntegerOrdinaryCover.lean)
and [IntegerOrdinaryProducts](Erdos931/Integer/Ordinary/IntegerOrdinaryProducts.lean).
[Proof groups](verification/groups.tsv) maps each grouped source to its
destination in concatenation order. Unlisted files keep their paths.

* The FiveThree generator round-trips the packed inverse data and compares
  the old matrix literals to their defining entries. Lean checks the inverse
  bounds, pivot order, specialization and products. The interval proofs
  reuse each individual row theorem. Both limb widths use certified tables
  of factors. The 32-bit checks index a proven slice of the original rows
  and project individual products from batches of at most ten checks.
* The Jet tables retain their original validity checks. Lean checks the new
  indexed lookup against the sparse list on the full coordinate domain.
  Two specialized folds expose literal inputs for reuse across coordinates.
  Each data set proves the fold equality for an arbitrary combining function.
* Grid proofs check the two specialized sums against the original definitions
  for a symbolic ray before applying them to individual rays. The same
  equality verifies the specialized axis packs in the split cells, including
  all 146 rays of GFO013, and in 76 larger single-file cells.
* FourThree uses a shared lemma to evaluate rows after each certified table lookup.
  The large integer caches use explicit numerals and are proof-only.
  The table generator checks that reversing its edits recovers the input bytes.
  The sparse dot product walks successive suffixes and restarts from the full
  list for a decreasing index. Its proof works for any order. Each block is
  checked once, and the coordinate proofs follow from the block equality.
  Each row enumeration uses an initial segment whose equality to the
  original filtered list is proved for every block index.
* Integer checks use a recursive dot product and a structural transpose.
  The transpose proof establishes the dimensions and each entry equality.
  The sparse dot product is proved equal to the original recursion with sufficient fuel.
  For fixed LU systems a digit of a natural product recovers the sparse dot
  product. Lean checks bounds, the supplied columns and each original row condition.
  Ordinary batches 24 through 37 recover their original chunk checks from
  full matrix checks using the same digit extraction proof.
* In ordinary batches 2 through 23 the cover generator preserves the matrix
  entries and combination tables in order. It reconstructs the original
  literals and checks their dimensions. Lean verifies column parity, the
  representative map and the coefficients for the 34 reflected systems.
  For the other 17 systems and the separate parameter shards, Lean checks
  every signed or empty combination against its integer row.
* Dense products certify the inverse matrices and the kernel vectors of 45
  ordinary systems. In 14 parameter systems the same method gives each
  inverse row. The Multi proofs pack 96 vectors from 14 systems and check
  all 640 original chunks. Local primality instances share one proof of
  `Nat.Prime 1009` across generated modules. The generators preserve the
  public conclusions and reuse the original witnesses.

The Python tools are for provenance only. Neither the build nor the
independent kernels depend on their execution.
