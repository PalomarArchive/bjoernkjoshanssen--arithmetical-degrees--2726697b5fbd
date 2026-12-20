# Rigidity of the arithmetical degrees

**Every order automorphism of the arithmetical degrees is the identity.**
Here $X \leq_a Y$ means $X \leq_T Y^{(n)}$ for some finite $n$, including zero.
One bound must work for all the bits of $X$.

```lean
import ArithmeticalDegrees

example (π : ArithDegrees.Degree ≃o ArithDegrees.Degree) :
    π = OrderIso.refl ArithDegrees.Degree :=
  ArithDegrees.rigidity π
```

[Rigidity.lean](ArithmeticalDegrees/Rigidity.lean) proves the pointwise version
`fixes`, equality with the identity `rigidity`, and `rigidity_of_presentation`
for any partial order presented by a surjection with the finite-jump comparison rule.
There is no definability, measurability, continuity, or fixed-cone hypothesis on the automorphism.

## Palomar statement

$$
\lvert\operatorname{Aut}(\mathcal D_a)\rvert=1.
$$

The [Challenge](ArithmeticalChallenge.lean) imports only Mathlib. It represents sets
of natural numbers by binary sequences, uses `TuringReducible` on characteristic
functions, and expresses relative enumerability by projection. A jump of $Y$ can be any set
c.e. in $Y$ that computes every set c.e. in $Y$. A presentation is a surjection $d$
onto a partial order $D$ such that, for some such jump operator $J$,

$$
d(X)\leq d(Y) \quad\Longleftrightarrow\quad
\exists n\in\mathbb N\quad X\leq_T J^n(Y).
$$

In particular, antisymmetry identifies exactly the mutually reducible reals.
The [Solution](ArithmeticalSolution.lean) proves both declarations selected by
[comparator.json](comparator.json).

| Declaration in `ArithDegrees.Palomar` | What is checked |
| --- | --- |
| `exists_presentation` | The concrete quotient realizes the specification, including existence of a complete jump operator. |
| `rigidity` | In every such presentation, each order automorphism equals the identity and `Cardinal.mk (D ≃o D) = 1`. |

The two deliberate `sorry` placeholders are confined to the Challenge. The
Solution imports the completed development independently. Its axiom audit includes both declarations.
The [registry abstract and provenance](formalization.yaml) cover this order and
these claims. This repository has one Comparator configuration at the root.

### Mathematical context

[Slaman's ICM account](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1990.1/ICM1990.1.ocr.pdf#page=401)
(p. 313) announces that automorphisms of the arithmetic degrees fix the cone
above the degree of the omega jump of zero and admit hyperarithmetic
representatives. The present theorem covers every degree, including those outside
that cone. It derives Borel representatives within the proof.

The argument adapts the recovery method in
[OpenAI's Turing-degree proof](https://github.com/openai/math/tree/main/preprints/Rigidity-of-the-Turing-degrees-September-24-2026)
and [Marks's 2-adic exposition](https://math.berkeley.edu/~marks/notes/aut.pdf).
The [truth-table development](https://github.com/bjoernkjoshanssen/tt-auto/blob/968b04527849fc6e2e3b055f53733b6c06ae7fdb/TT_RIGIDITY.md)
informs the representation argument. Each arithmetical degree groups together many
Turing degrees. The proof works directly on the resulting coarser order,
without assuming an automorphism lifts to the Turing degrees.

## Checking the underlying definitions

The proof development defines the same notions in
[Statement.lean](ArithmeticalDegrees/Statement.lean). This separates the mathematical
specification from the machine model used to construct the jump.

[CompleteJump.lean](ArithmeticalDegrees/CompleteJump.lean) proves three facts.

* `Standard.jump_isJump` verifies this specification for the universal oracle halting set.
* `Standard.finite_jump_iff` proves that every such choice gives the same finite-jump comparison.
  `Standard.canonical` verifies that the concrete quotient presents this order.
* `Standard.rigidity` proves `Standard.Claim` for every partial order so presented.

The concrete quotient, joins, and finite jump bounds are in
[Basic.lean](ArithmeticalDegrees/Basic.lean).
[Arithmetic.lean](ArithmeticalDegrees/Arithmetic.lean) proves equivalence with
computation by a single arithmetic formula and supplies a countable family of Borel evaluators.

## Reproducing the checks

With the Lean toolchain specified in [lean-toolchain](lean-toolchain), run these commands
at the repository root.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env bash scripts/replay.sh
```

[Audit.lean](Audit.lean) type-checks the displayed statements and checks the transitive
axioms of ten declarations, including the main theorems and the concrete presentation.
It rejects any axiom outside `propext`, `Classical.choice`, and `Quot.sound`.
[The replay script](scripts/replay.sh) uses Lean's `leanchecker` to replay the declarations
of the proof modules and the Solution against their imports, one module at a time to bound memory use.
[GitHub Actions](.github/workflows/lean.yml) runs the same checks on pull requests.

On Linux with bubblewrap available, run `lake comparator --config comparator.json`
to compare the two modules. The [Palomar preflight](.github/workflows/palomar-preflight.yml)
uses the registry's pinned reusable verifier on the pull request head or the
exact commit on `main`. This mechanical check runs without submitting or registering
the result. For a new entry use the [submission form](https://submit.palomar-registry.org/)
with `bjoernkjoshanssen/arithmetical-degrees`, the full verified commit SHA,
`comparator.json` and `formalization.yaml` at the repository root.

## Reading the proof

The main uniformity issue is that iterating an arithmetic operation once per bit
could use unboundedly many jumps. [Digits.lean](ArithmeticalDegrees/Digits.lean)
tests a proposed prefix $b_0,\ldots,b_{n-1}$ by the simultaneous equations in the
2-adic integers

$$
r_0 = X,\qquad r_i = 2r_{i+1}+b_i \quad (i<n).
$$

The number of equations grows with the prefix. The arithmetic formula in
[Readout.lean](ArithmeticalDegrees/Readout.lean) takes the prefix, equation index,
and test index as numerical inputs, so its quantifier depth stays fixed.

The following guide uses the section numbers of *Rigidity of the arithmetical degrees*.

| Section | Main result | Ingredients |
| --- | --- | --- |
| 1. Category | [Cone avoidance](ArithmeticalDegrees/Category.lean) and [generic meets](ArithmeticalDegrees/Meet.lean) | An arithmetic category quantifier, [sections of residual sets](ArithmeticalDegrees/Sections.lean), and Borel selection of existing meets. |
| 2. Coloring | [`coloring`](ArithmeticalDegrees/Coloring.lean) | [Closed choice](ArithmeticalDegrees/ClosedChoice.lean), [finite restraints](ArithmeticalDegrees/Restraints.lean), [blocking](ArithmeticalDegrees/Blocking.lean), the [forcing truth lemma](ArithmeticalDegrees/Truth.lean), [avoidance](ArithmeticalDegrees/Avoidance.lean), and [extensions](ArithmeticalDegrees/Extension.lean). |
| 3. Translation tests | [`Decoding.decode`](ArithmeticalDegrees/Decoding.lean) | [Triviality of generic periods](ArithmeticalDegrees/Periods.lean), [tests for zero](ArithmeticalDegrees/Tests.lean), and a [compactness criterion](ArithmeticalDegrees/Criterion.lean) give a single reduction for the entire real. |
| 4. Application | [`rigidity_of_coloring`](ArithmeticalDegrees/Application.lean) | [Auxiliary parameter](ArithmeticalDegrees/Auxiliary.lean), [uniform evaluations](ArithmeticalDegrees/Uniform.lean), [geometry](ArithmeticalDegrees/Geometry.lean), [addition](ArithmeticalDegrees/Addition.lean), [translations](ArithmeticalDegrees/Translated.lean), and [sampling](ArithmeticalDegrees/Samples.lean). The final step supplies `coloring` and applies the comparison to the automorphism and its inverse. |
| 5. Representation | [`inducedByBorel`](ArithmeticalDegrees/Representation.lean) | [Sparse columns](ArithmeticalDegrees/Sparse.lean), [five parameters for a sequence](ArithmeticalDegrees/Rows.lean), and a [Borel comparison test](ArithmeticalDegrees/Comparison.lean) produce a Borel representative of an arbitrary automorphism. |

Two choices in Lean are useful when comparing with the argument on paper.
In Section 2 a single real [selects marks](ArithmeticalDegrees/Marks.lean).
The reader fills unused bits with zeros. Finite traces persist on relatively open sets,
so we can pass to a residual set of continuity afterward.
In Section 5 the gaps between sparse columns simultaneously preserve all earlier
requirements for every finite choice. This gives a single continuous coding map for all reals.

## Dependencies and credit

Bjørn Kjos-Hanssen posed the question and directed the project. ChatGPT wrote the
informal research note of 19 December 2026, and Codex developed the Lean proof
and the submission files. The note is an unpublished working draft. The
formalization makes no priority or peer review claim.
The [pinned dependency](lakefile.toml) on
[tt-auto](https://github.com/bjoernkjoshanssen/tt-auto/tree/968b04527849fc6e2e3b055f53733b6c06ae7fdb)
provides the 2-adic and category infrastructure and its port of OpenAI's
[DegreeRigidity](https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Computability/DegreeRigidity)
for oracle computation and arithmetic predicates. Several proofs adapt arguments
from the truth-table formalization. See [NOTICE](NOTICE), [LICENSE](LICENSE), and
[lake-manifest.json](lake-manifest.json) for the attribution, license, and exact revisions.
