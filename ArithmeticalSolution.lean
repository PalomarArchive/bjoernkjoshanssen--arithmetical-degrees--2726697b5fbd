module

public import ArithmeticalDegrees

/-!
# Rigidity of the arithmetical degrees

The concrete finite-jump quotient witnesses existence. The proof for an
arbitrary presentation uses the comparison of complete jumps. This file
imports the proof development independently of the Challenge.
-/

public section

set_option autoImplicit false

namespace ArithDegrees.Palomar

open ArithDegrees.Standard

/-- The quotient by mutual arithmetical reducibility presents the order. -/
theorem exists_presentation :
    ∃ (D : Type) (ord : PartialOrder D) (d : (ℕ → Bool) → D),
      @Presents D ord d :=
  ⟨ArithDegrees.Degree, inferInstance, ArithDegrees.degree, ArithDegrees.Standard.canonical⟩

/-- The identity is the unique automorphism in every such presentation. -/
theorem rigidity {D : Type*} [PartialOrder D] (d : (ℕ → Bool) → D) (hd : Presents d) :
    (∀ π : D ≃o D, π = OrderIso.refl D) ∧ Cardinal.mk (D ≃o D) = 1 := by
  have h : ∀ π : D ≃o D, π = OrderIso.refl D := ArithDegrees.Standard.rigidity D d hd
  let _ : Subsingleton (D ≃o D) := ⟨fun π σ => (h π).trans (h σ).symm⟩
  let _ : Nonempty (D ≃o D) := ⟨OrderIso.refl D⟩
  exact ⟨h, Cardinal.mk_eq_one _⟩

end ArithDegrees.Palomar
