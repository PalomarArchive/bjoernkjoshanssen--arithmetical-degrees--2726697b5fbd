module

public import Mathlib

/-!
# A statement of rigidity using only Mathlib

This file is independent of the implementation of oracle programs, the
particular jump, and the construction of the quotient. The convention for
`CEIn X Y` is that X is computably enumerable relative to Y.
-/

@[expose] public section

namespace ArithDegrees.Standard

def bits (X : ℕ → Bool) : ℕ →. ℕ := fun n => Part.some (if X n then 1 else 0)

def leT (X Y : ℕ → Bool) : Prop := TuringReducible (bits X) (bits Y)

/-- A projection of a predicate decidable relative to Y. -/
def CEIn (X Y : ℕ → Bool) : Prop :=
  ∃ R : ℕ → Bool, leT R Y ∧ ∀ x, X x = true ↔ ∃ n, R (Nat.pair x n) = true

/-- Each value of J is c.e. in the input and computes every set c.e. in it. -/
def IsJump (J : (ℕ → Bool) → ℕ → Bool) : Prop :=
  ∀ Y, CEIn (J Y) Y ∧ ∀ X, CEIn X Y → leT X (J Y)

/-- Every degree has a representative. One finite jump bound must work
for the whole real X. The jump can be any operator satisfying `IsJump`. -/
def Presents {D : Type*} [PartialOrder D] (d : (ℕ → Bool) → D) : Prop :=
  Function.Surjective d ∧ ∃ J, IsJump J ∧
    ∀ X Y, d X ≤ d Y ↔ ∃ n : ℕ, leT X (J^[n] Y)

universe u

/-- Every order automorphism of the arithmetical degrees is the identity. -/
def Claim : Prop :=
  ∀ (D : Type u) [PartialOrder D] (d : (ℕ → Bool) → D),
    Presents d → ∀ π : D ≃o D, π = OrderIso.refl D

end ArithDegrees.Standard
