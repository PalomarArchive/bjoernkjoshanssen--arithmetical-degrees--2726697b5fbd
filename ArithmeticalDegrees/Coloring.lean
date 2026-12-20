module

public import ArithmeticalDegrees.Extension
public import ArithmeticalDegrees.Auxiliary

/-!
# A coloring with locally somewhere dense range

We impose the extension requirements at a countable set of anchors.
Finite traces persist on relatively open pieces. This gives the range
property even after restricting to any residual domain of continuity.
-/

@[expose] public section

open Filter hiding join
open Topology TopologicalSpace
open OAI.TuringRigidity (Oracle join)
open OAI.TuringRigidity.FiniteShuffle
open OAI.TuringRigidity.ShuffleRequirements
open TT.Rigidity (hit)

namespace ArithDegrees.Forcing

variable {G : Oracle → Oracle} {E : Set Oracle}

def RichTraces (G : Oracle → Oracle) (E : Set Oracle) (S : Oracle) : Prop :=
  ∀ U : Set Oracle, IsOpen U → U.Nonempty → ∃ ρ : Stem, ∀ τ : Stem,
    ∃ y ∈ U ∩ E, ∃ m, trace S (G y) m = ρ ++ τ

theorem rich_traces {W : Oracle} (he : E ∈ residual Oracle) (hg : ContinuousOn G E)
    (hc : ∀ y, {x | G x = y}.Countable) (hd : Dense {h | h ∈ E ∧ G h ≤ₐ W}) :
    ∀ᶠ S in generic W, RichTraces G E S := by
  have h : ∀ᶠ S in generic W, ∀ V : countableBasis Oracle, ∃ ρ : Stem, ∀ τ : Stem,
      ∃ y ∈ V.val ∩ E, ∃ m, trace S (G y) m = ρ ++ τ := by
    refine eventually_countable_forall.mpr fun V => ?_
    have ho := isOpen_of_mem_countableBasis V.property
    obtain ⟨x,hx,hxe,hxw⟩ := hd.inter_open_nonempty _ ho
      (nonempty_of_mem_countableBasis V.property)
    have hx' : x ∈ V.val ∩ E := ⟨hx,hxe⟩
    have ht := eventually_countable_forall.mpr fun n => eventually_countable_forall.mpr
      (extend_nearby (W := W) he hg hc ho hx' n)
    filter_upwards [stop hxw,ht] with S hs hS
    obtain ⟨n,hn⟩ := hs
    exact ⟨trace S (G x) n,fun τ => hS n τ hn⟩
  filter_upwards [h] with S hs U ho hu
  obtain ⟨x,hx⟩ := hu
  obtain ⟨V,hv,_,hsub⟩ := (isBasis_countableBasis Oracle).exists_subset_of_mem_open hx ho
  obtain ⟨ρ,hr⟩ := hs ⟨V,hv⟩
  refine ⟨ρ,fun τ => ?_⟩
  obtain ⟨y,hy,hm⟩ := hr τ
  exact ⟨y,⟨hsub hy.1,hy.2⟩,hm⟩

theorem prefix_extension {ρ : Stem} {Z : Oracle} (h : Realizes ρ Z) (n : ℕ) :
    ∃ τ, ∀ Y, Realizes (ρ ++ τ) Y → Y ∈ TT.cyl Z n := by
  have hp : ρ <+: initial Z (max ρ.length n) := by
    have h' := initial_prefix (le_max_left ρ.length n) h
    rwa [prefix_default] at h'
  obtain ⟨τ,ht⟩ := hp
  refine ⟨τ,fun Y hy i hi => ?_⟩
  rw [ht] at hy
  exact ((realizes_initial _ _ _).mp hy i (hi.trans_le (le_max_right _ _))).symm

theorem interior_range {S : Oracle} {D : Set Oracle} {q : Oracle → Oracle}
    (hr : RichTraces G E S) (he : E ∈ residual Oracle) (hg : ContinuousOn G E)
    (hd : D ∈ residual Oracle) (hq : ∀ x ∈ E, q x = output S (G x))
    {U : Set Oracle} (ho : IsOpen U) (hne : U.Nonempty) :
    (interior (closure (q '' (U ∩ D)))).Nonempty := by
  obtain ⟨ρ,hρ⟩ := hr U ho hne
  have hsub : {Z | Realizes ρ Z} ⊆ closure (q '' (U ∩ D)) := by
    intro Z hz
    rw [mem_closure_iff]
    intro V hv hvz
    obtain ⟨n,hn⟩ := TT.exists_cyl_subset hv hvz
    obtain ⟨τ,hτ⟩ := prefix_extension hz n
    obtain ⟨y,hy,m,hm⟩ := hρ τ
    obtain ⟨W,hw,hyw,hs⟩ := mem_nhdsWithin.mp (hg y hy.2 (trace_local S (G y) m))
    obtain ⟨x,⟨hu,hx⟩,hxe,hxd⟩ := hit (inter_mem he hd)
      (ho.inter hw) ⟨y,hy.1,hyw⟩
    have ht : trace S (G x) m = ρ ++ τ := (show trace S (G x) m = trace S (G y) m from
      hs ⟨hx,hxe⟩).trans hm
    refine ⟨q x,hn (hτ _ ?_),x,⟨hu,hxd⟩,rfl⟩
    rw [hq x hxe,← ht]
    exact trace_realizes _ _ _
  exact ⟨_,interior_maximal hsub (realizes_isOpen ρ) (realizes_default ρ)⟩

theorem extend_measurable (he : MeasurableSet E) (hg : ContinuousOn G E) :
    ∃ g : Oracle → Oracle, Measurable g ∧ ∀ x ∈ E, g x = G x := by
  classical
  let g := fun x => if x ∈ E then G x else TT.zzero
  refine ⟨g,measurable_of_restrict_of_restrict_compl he ?_ ?_,fun x hx => ite_eq_left hx⟩
  · have h : E.domRestrict g = E.domRestrict G := by ext x; simp [g,x.property]
    rw [h]
    exact (continuousOn_iff_continuous_domRestrict.mp hg).measurable
  · have h : Eᶜ.domRestrict g = (fun _ => TT.zzero) := by
      funext x
      exact ite_eq_right x.property
    rw [h]
    exact measurable_const

end ArithDegrees.Forcing

namespace ArithDegrees

open Forcing

/-- The cone-preserving coloring lemma, with the coloring encoded
by a single oracle selecting marks. -/
theorem coloring : ColoringLemma := by
  intro B W G E hb he hd hg hc hs
  have hr := residual_of_dense_Gδ he hd
  obtain ⟨S,ha,ht⟩ := exists_generic ((avoid hb).and (rich_traces hr hg hc hs))
  obtain ⟨g,hm,hg'⟩ := extend_measurable he.measurableSet hg
  let q := output S ∘ g
  have hq : Measurable q := (measurable_output S).comp hm
  obtain ⟨D,hD,hD',hcont⟩ := (TT.BaireMeasurableFun.of_measurable hq).exists_continuousOn
  have hres := residual_of_dense_Gδ hD hD'
  have heq : ∀ x ∈ E, q x = output S (G x) := fun x hx => congrArg (output S) (hg' x hx)
  refine ⟨S,q,D,⟨hres,hcont,hq,fun _ ho hne => interior_range ht hr hg hres heq ho hne⟩,ha,?_⟩
  filter_upwards [hr] with x hx
  rw [heq x hx]
  exact output_le S (G x)

end ArithDegrees
