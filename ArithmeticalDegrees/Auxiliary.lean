module

public import ArithmeticalDegrees.Representation
public import ArithmeticalDegrees.Decoding

/-!
# Choosing the auxiliary parameter

The forcing requirement is isolated as a proposition. Its conclusion only
requires the arithmetic upper bound on a residual set, and the dense
sequence of protected points need not be uniformly arithmetic.
-/

@[expose] public section

open Filter hiding join
open Topology TopologicalSpace
open TT (Z2)
open OAI.TuringRigidity (Oracle join)
open TT.Rigidity (hit pack col_red)
open ArithDegrees.Decoding

namespace ArithDegrees

/-- Topological conclusions needed from the coloring construction. -/
structure LocalRange (q : Oracle → Z2) (D : Set Oracle) : Prop where
  large : D ∈ residual Oracle
  cont : ContinuousOn q D
  measurable : Measurable q
  somewhere : ∀ U : Set Oracle, IsOpen U → U.Nonempty →
    (interior (closure (q '' (U ∩ D)))).Nonempty

/-- The exact interface to the forcing argument of Section 2. -/
def ColoringLemma : Prop :=
  ∀ (B W : Oracle) (G : Oracle → Oracle) (E : Set Oracle),
    ¬ B ≤ₐ W → IsGδ E → Dense E → ContinuousOn G E →
    (∀ y, {x | G x = y}.Countable) → Dense {h | h ∈ E ∧ G h ≤ₐ W} →
    ∃ (S : Oracle) (q : Oracle → Z2) (D : Set Oracle), LocalRange q D ∧
      ¬ B ≤ₐ join W S ∧ ∀ᶠ h in residual Oracle, q h ≤ₐ join S (G h)

theorem generic_dense_range : ∀ᶠ a in residual Sparse.Columns, Dense (Set.range a) := by
  have h : ∀ᶠ a in residual Sparse.Columns, ∀ V : countableBasis Oracle, ∃ i, a i ∈ V.val := by
    refine eventually_countable_forall.mpr fun V => ?_
    have ho : IsOpen {a : Sparse.Columns | ∃ i, a i ∈ V.val} := by
      rw [Set.ofPred_exists]
      exact isOpen_iUnion fun i => (isOpen_of_mem_countableBasis V.property).preimage
        (continuous_apply i)
    apply residual_of_dense_open ho
    rw [dense_iff_inter_open]
    rintro U hu ⟨a,ha⟩
    obtain ⟨I,t,ht,hs⟩ := isOpen_pi_iff.mp hu a ha
    obtain ⟨i,hi⟩ := Infinite.exists_notMem_finset I
    obtain ⟨x,hx⟩ := nonempty_of_mem_countableBasis V.property
    refine ⟨Function.update a i x, hs ?_, i, by simpa using hx⟩
    intro j hj
    rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
    exact (ht j hj).2
  filter_upwards [h] with a ha
  rw [dense_iff_inter_open]
  rintro U hu ⟨x,hx⟩
  obtain ⟨V,hv,_,hs⟩ := (isBasis_countableBasis Oracle).exists_subset_of_mem_open hx hu
  obtain ⟨i,hi⟩ := ha ⟨V,hv⟩
  exact ⟨a i,hs hi,i,rfl⟩

theorem dense_sequence_avoiding {X Y : Oracle} (hne : ¬ X ≤ₐ Y)
    {D : Set Oracle} (hd : D ∈ residual Oracle) :
    ∃ a : Sparse.Columns, Dense (Set.range a) ∧ (∀ i, a i ∈ D) ∧ ¬ X ≤ₐ join Y (pack a) := by
  have h₁ : ∀ᶠ a in residual Sparse.Columns, ∀ i, a i ∈ D :=
    eventually_countable_forall.mpr fun i =>
      tendsto_residual_of_isOpenMap (continuous_apply i) (isOpenMap_eval i) hd
  have h₂ := (tendsto_residual_of_isOpenMap columnsHomeo.continuous
    columnsHomeo.isOpenMap).eventually (cone_avoidance hne)
  obtain ⟨a,_,ha⟩ := hit (generic_dense_range.and (h₁.and h₂)) isOpen_univ Set.univ_nonempty
  exact ⟨a,ha⟩

theorem auxiliary (hc : ColoringLemma) {π : Degree ≃o Degree} {F G : Oracle → Oracle}
    (hf : Induces π F) (hgm : Measurable G) (hg : Induces π.symm G)
    {X : Oracle} (hne : ¬ X ≤ₐ F X) :
    ∃ (S : Oracle) (q : Oracle → Z2) (D : Set Oracle), LocalRange q D ∧
      ¬ G X ≤ₐ join X S ∧ ∀ᶠ h in residual Oracle, q h ≤ₐ join S (G h) := by
  obtain ⟨E,he,hd,ht⟩ := (TT.BaireMeasurableFun.of_measurable hgm).exists_continuousOn
  obtain ⟨a,ha,hae,hx⟩ := dense_sequence_avoiding hne (residual_of_dense_Gδ he hd)
  let W := join X (G (pack a))
  have hW : ¬ G X ≤ₐ W := by
    intro hw
    apply hx
    have hy := π.monotone (show degree (G X) ≤ degree (join X (G (pack a))) from hw)
    rw [degree_join, π.map_sup, hg, hg, π.apply_symm_apply, π.apply_symm_apply] at hy
    rwa [← degree_le_iff, degree_join, hf]
  have hseq : Dense {h | h ∈ E ∧ G h ≤ₐ W} := by
    apply ha.mono
    rintro _ ⟨i,rfl⟩
    refine ⟨hae i, ArithmeticallyReducible.trans (Y := G (pack a)) ?_ (le_join_right _ _)⟩
    rw [← degree_le_iff, hg, hg, π.symm.le_iff_le]
    exact of_tt (col_red i a)
  obtain ⟨S,q,D,hr,hs,hq⟩ := hc _ _ G E hW he hd ht hg.countable_fibers hseq
  exact ⟨S,q,D,hr,fun k => hs (k.trans (join_mono (le_join_left _ _)
    (ArithmeticallyReducible.refl _))), hq⟩

end ArithDegrees
