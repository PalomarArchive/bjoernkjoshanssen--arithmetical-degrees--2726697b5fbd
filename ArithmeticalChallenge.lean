module

public import Mathlib.Computability.TuringDegree
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Hom.Basic
public import Mathlib.SetTheory.Cardinal.Defs

/-!
# Rigidity of the arithmetical degrees

For sets X and Y of natural numbers, X is arithmetical in Y when a single
finite iterate of the Turing jump of Y computes X. Passing to equivalence
classes under mutual reducibility gives the partial order of arithmetical
degrees. We specify it by its comparison on representatives, allowing any
choice of a relatively c.e. complete jump.

The first theorem checks that this specification has an instance. The
second states that the full order automorphism group has cardinality one.
Every order isomorphism of the partial order with itself is allowed. We
impose no regularity condition and assume no cone is fixed.
-/

@[expose] public section

set_option autoImplicit false

namespace ArithDegrees.Standard

/-- A real as a total characteristic function, with values 0 and 1,
viewed as a partial function for Mathlib's Turing reducibility. -/
def bits (X : ℕ → Bool) : ℕ →. ℕ := fun n => Part.some (if X n then 1 else 0)

/-- X is Turing reducible to Y. -/
def leT (X Y : ℕ → Bool) : Prop := TuringReducible (bits X) (bits Y)

/-- X is computably enumerable relative to Y if it is the projection of
a binary relation decidable in Y. The pair of inputs is coded by `Nat.pair`. -/
def CEIn (X Y : ℕ → Bool) : Prop :=
  ∃ R : ℕ → Bool, leT R Y ∧ ∀ x, X x = true ↔ ∃ n, R (Nat.pair x n) = true

/-- A choice of jump. For each Y, the set J(Y) is c.e. in Y and computes
every set c.e. in Y. The reductions are ordinary Turing reductions. -/
def IsJump (J : (ℕ → Bool) → ℕ → Bool) : Prop :=
  ∀ Y, CEIn (J Y) Y ∧ ∀ X, CEIn X Y → leT X (J Y)

/-- A presentation of the arithmetical degrees by binary sequences.
The degree map is onto and its order is exactly finite-jump reducibility.
The iterate at n = 0 is Y. The bound n may depend on X and Y but applies
to the whole real X. -/
def Presents {D : Type*} [PartialOrder D] (d : (ℕ → Bool) → D) : Prop :=
  Function.Surjective d ∧ ∃ J, IsJump J ∧
    ∀ X Y, d X ≤ d Y ↔ ∃ n : ℕ, leT X (J^[n] Y)

end ArithDegrees.Standard

namespace ArithDegrees.Palomar

open ArithDegrees.Standard

/-- There exists a presentation of the arithmetical degrees, including
a jump operator satisfying the relative completeness condition. -/
theorem exists_presentation :
    ∃ (D : Type) (ord : PartialOrder D) (d : (ℕ → Bool) → D),
      @Presents D ord d := by
  sorry

/-- Every order automorphism of the arithmetical degrees equals the identity.
Equivalently, the automorphism group has cardinality one. -/
theorem rigidity {D : Type*} [PartialOrder D] (d : (ℕ → Bool) → D) (hd : Presents d) :
    (∀ π : D ≃o D, π = OrderIso.refl D) ∧ Cardinal.mk (D ≃o D) = 1 := by
  sorry

end ArithDegrees.Palomar
