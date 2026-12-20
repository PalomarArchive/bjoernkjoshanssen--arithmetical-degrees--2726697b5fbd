module

public import RequestProject.TT.CategoryQuantifier
public import Mathlib

/-!
# Kuratowski–Ulam for residual sets

We need a version where the parameter space may fail to be second countable.
Only the space of sections needs a countable basis.
-/

public section

open Filter TopologicalSpace
open TT.Rigidity (hit localize)

namespace ArithDegrees

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [SecondCountableTopology Y]

theorem dense_sections {U : Set (X × Y)} (hu : IsOpen U) (hd : Dense U) :
    ∀ᶠ x in residual X, Dense {y | (x, y) ∈ U} := by
  have h : ∀ᶠ x in residual X, ∀ V : countableBasis Y, ∃ y ∈ V.val, (x, y) ∈ U := by
    refine eventually_countable_forall.mpr fun V => ?_
    have hv := isOpen_of_mem_countableBasis V.property
    have hn := nonempty_of_mem_countableBasis V.property
    have hp : Dense (Prod.fst '' (U ∩ Prod.snd ⁻¹' V.val)) := by
      rw [dense_iff_inter_open]
      intro W hw hne
      obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hm⟩ := hd.inter_open_nonempty _ (hw.prod hv) (hne.prod hn)
      exact ⟨x, hx, (x, y), ⟨hm, hy⟩, rfl⟩
    have hg := residual_of_dense_open (isOpenMap_fst _ (hu.inter (hv.preimage continuous_snd))) hp
    filter_upwards [hg] with x hx
    obtain ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩ := hx
    exact ⟨b, hb, ha⟩
  filter_upwards [h] with x hx
  rw [dense_iff_inter_open]
  rintro V hv ⟨y, hy⟩
  obtain ⟨W, hw, _, hs⟩ := (isBasis_countableBasis Y).exists_subset_of_mem_open hy hv
  obtain ⟨z, hz, hp⟩ := hx ⟨W, hw⟩
  exact ⟨z, hs hz, hp⟩

theorem residual_sections {P : X → Y → Prop}
    (h : ∀ᶠ p in residual (X × Y), P p.1 p.2) :
    ∀ᶠ x in residual X, ∀ᶠ y in residual Y, P x y := by
  obtain ⟨S, ho, hd, hc, hs⟩ := mem_residual_iff.mp h
  have : Countable S := hc.to_subtype
  have ht : ∀ᶠ x in residual X, ∀ U : S, Dense {y | (x, y) ∈ U.val} :=
    eventually_countable_forall.mpr fun U => dense_sections (ho _ U.property) (hd _ U.property)
  filter_upwards [ht] with x hx
  have hy : ∀ᶠ y in residual Y, ∀ U : S, (x, y) ∈ U.val :=
    eventually_countable_forall.mpr fun U => residual_of_dense_open
      ((ho _ U.property).preimage (continuous_const.prodMk continuous_id)) (hx U)
  filter_upwards [hy] with y hxy
  exact hs (show (x, y) ∈ ⋂₀ S from Set.mem_sInter.mpr fun U hU => hxy ⟨U, hU⟩)

theorem residual_of_sections [BaireSpace X] [BaireSpace Y] {P : X → Y → Prop}
    (hm : BaireMeasurableSet {p : X × Y | P p.1 p.2})
    (h : ∀ᶠ x in residual X, ∀ᶠ y in residual Y, P x y) :
    ∀ᶠ p in residual (X × Y), P p.1 p.2 := by
  by_contra hn
  obtain ⟨W, hw, ⟨⟨x, y⟩, hxy⟩, _, hg⟩ := localize hm.compl isOpen_univ
    (fun k => hn (k.mono fun _ hk => by_contra fun h' => hk trivial h'))
  obtain ⟨U, V, hu, hv, hx, hy, hs⟩ := isOpen_prod_iff.mp hw x y hxy
  have ht : ∀ᶠ a in residual X, ∀ᶠ b in residual Y, (a, b) ∈ W → ¬ P a b :=
    residual_sections hg
  obtain ⟨a, ha, ha₁, ha₂⟩ := hit (ht.and h) hu ⟨x, hx⟩
  obtain ⟨b, hb, hb₁, hb₂⟩ := hit (ha₁.and ha₂) hv ⟨y, hy⟩
  exact hb₁ (hs ⟨ha, hb⟩) hb₂

end ArithDegrees
