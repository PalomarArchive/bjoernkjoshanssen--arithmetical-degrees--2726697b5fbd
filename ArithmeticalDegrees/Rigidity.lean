module

public import ArithmeticalDegrees.Application
public import ArithmeticalDegrees.Coloring

/-!
# Rigidity of the arithmetical degrees

No regularity hypothesis is imposed on the order automorphism.
The last theorem states the result independently of the quotient
implementation, by specifying its order on arbitrary representatives.
-/

@[expose] public section

namespace ArithDegrees

/-- Every order automorphism fixes every arithmetical degree. -/
theorem fixes (π : Degree ≃o Degree) (a : Degree) : π a = a :=
  rigidity_of_coloring coloring π a

/-- Rigidity of the arithmetical degrees. -/
theorem rigidity (π : Degree ≃o Degree) : π = OrderIso.refl Degree := by
  ext a
  exact fixes π a

theorem subsingleton_automorphisms : Subsingleton (Degree ≃o Degree) :=
  ⟨fun π σ => (rigidity π).trans (rigidity σ).symm⟩

open OAI.TuringRigidity (oracleFunction)
open OAI.TuringRigidity.OracleJump (iterate)

/-- The same theorem for *any* partial order presented by a surjection
from binary sequences with the indicated finite-jump comparison rule. -/
theorem rigidity_of_presentation {D : Type*} [PartialOrder D]
    (d : (ℕ → Bool) → D) (hd : Function.Surjective d)
    (order : ∀ X Y, d X ≤ d Y ↔ ∃ n : ℕ,
      TuringReducible (oracleFunction X) (oracleFunction (iterate Y n)))
    (π : D ≃o D) : π = OrderIso.refl D := by
  classical
  choose r hr using degree_surjective
  let f := fun a => d (r a)
  have hf (a b : Degree) : f a ≤ f b ↔ a ≤ b := by
    unfold f
    rw [order, ← le_iff_turingReducible, ← degree_le_iff, hr, hr]
  have hi : Function.Injective f := fun a b h =>
    le_antisymm ((hf a b).mp h.le) ((hf b a).mp h.ge)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨X,rfl⟩ := hd x
    refine ⟨degree X, le_antisymm ?_ ?_⟩ <;>
      unfold f <;> rw [order, ← le_iff_turingReducible, ← degree_le_iff, hr]
  let e : Degree ≃o D := ⟨Equiv.ofBijective f ⟨hi,hs⟩,fun {a b} => hf a b⟩
  ext x
  obtain ⟨a,rfl⟩ := e.surjective x
  have h := fixes ((e.trans π).trans e.symm) a
  exact (e.symm_apply_eq.mp h)

end ArithDegrees
