module

public import ArithmeticalDegrees.Samples

/-!
# Applying the decoding lemma

This module proves rigidity conditional on the cone-preserving coloring
lemma alone. Both Borel representatives are obtained inside the proof.
-/

@[expose] public section

open Filter hiding join
open OAI.TuringRigidity (Oracle join)
open TT (Z2)
open ArithDegrees.Decoding

namespace ArithDegrees.Sampling.Frame

variable {d : Frame} {s : List Bool}

theorem Localized.base (hc : d.Localized s) (m : ℕ) :
    Uniform (fun t => join d.M t) (fun t => d.A (spread d.q s m t)) := by
  let I := fun p : Ω => join d.M (coord 0 p)
  have h := Uniform.refl I
  obtain ⟨f,hf,he⟩ := (hc.known h.first (i := 0) h.second m).1.fst
  refine ⟨f,hf,?_⟩
  have ht : ∀ᶠ t in residual Oracle, ∀ᶠ _ in residual (Oracle × Oracle),
      f (join d.M t) = d.A (spread d.q s m t) := residual_sections he
  exact ht.mono fun _ h => (TT.Rigidity.hit h isOpen_univ Set.univ_nonempty).choose_spec.2

theorem Localized.initial (hc : d.Localized s) (m : ℕ) :
    Uniform (fun p : Oracle × Oracle => join d.M (join p.1 p.2))
      (fun p => d.A (spread d.q s m p.1 + spread d.q s m p.2 - Z2.of d.X)) := by
  let I := fun p : Ω => join d.M (join (coord 0 p) (coord 1 p))
  have h := Uniform.refl I
  have a := (hc.known h.first (i := 0) h.second.first m).1
  have b := (hc.known h.first (i := 1) h.second.second m).1
  obtain ⟨f,hf,he⟩ := ((a.add b).add (known_input h.first)).fst
  refine ⟨f,hf,?_⟩
  let g := Homeomorph.prodAssoc Oracle Oracle Oracle
  have hg := (tendsto_residual_of_isOpenMap g.continuous g.isOpenMap).eventually he
  have ht : ∀ᶠ t in residual (Oracle × Oracle), ∀ᶠ _ in residual Oracle,
      f (join d.M (join t.1 t.2)) =
        d.A (spread d.q s m t.1 + spread d.q s m t.2 - Z2.of d.X) := by
    simp only [sub_eq_add_neg]
    exact residual_sections hg
  exact ht.mono fun _ h => (TT.Rigidity.hit h isOpen_univ Set.univ_nonempty).choose_spec.2

theorem Localized.next (hc : d.Localized s) (m : ℕ) (b : Bool) :
    Uniform (fun p : Ω => join d.M (join p.1 (join p.2.1 p.2.2)))
      (fun p => d.A (spread d.q s m p.1 + spread d.q s m p.2.1 -
        spread d.q s m p.2.2 - spread d.q s m p.2.2 - digit b)) := by
  let I := fun p : Ω => join d.M (join (coord 0 p) (join (coord 1 p) (coord 2 p)))
  have h := Uniform.refl I
  have a := (hc.known h.first (i := 0) h.second.first m).1
  have k := (hc.known h.first (i := 1) h.second.second.first m).1
  have c := (hc.known h.first (i := 2) h.second.second.second m).2
  refine (((((a.add k).add c).add c).add (known_bit h.first b)).fst).congr
    (Eventually.of_forall fun p => ?_)
  have e : d.point (neg s m 2) p = -spread d.q s m p.2.2 := by
    unfold spread
    rw [neg_add]
    rfl
  change d.A (spread d.q s m p.1 + spread d.q s m p.2.1 +
    d.point (neg s m 2) p + d.point (neg s m 2) p + -digit b) = _
  rw [e]
  simp only [sub_eq_add_neg]

theorem Localized.readers (hc : d.Localized s) (m : ℕ) :
    ∃ f, Evaluates f d.M d.X d.A (spread d.q s m) := by
  obtain ⟨a,ha,hea⟩ := hc.base m
  obtain ⟨u,hu,heu⟩ := hc.initial m
  choose g hg heg using hc.next m
  exact ⟨⟨a,u,g,ha,hu,hg⟩,hea,heu,heg⟩

theorem decode_frame (d : Frame) {D : Set Oracle} (hq : LocalRange d.q D) :
    d.X ≤ₐ d.M := by
  obtain ⟨s,hs⟩ := d.localize_four
  obtain ⟨m,hr⟩ := rich_spread hq s
  obtain ⟨f,hf⟩ := hs.readers m
  obtain ⟨E,he,hd,ha⟩ :=
    (TT.BaireMeasurableFun.of_measurable (show Measurable (fun x : Oracle => d.A (Z2.of x))
      from d.measurable_A)).exists_continuousOn
  refine decode hf hr (A := E) (residual_of_dense_Gδ he hd) ha d.measurable_A ?_
  intro x
  have hi : Function.Injective (fun t : Z2 => d.P + scale d.k t) :=
    fun _ _ h => scale_inj _ (add_left_cancel h)
  exact (d.hf.countable_fibers x).preimage hi

end ArithDegrees.Sampling.Frame

namespace ArithDegrees

open Sampling

/-- The full implication from the coloring lemma. The parameter M is
F applied to the join of X,S,P,Q, which has the required degree by
preservation of joins. -/
theorem rigidity_of_coloring (hc : ColoringLemma) : Rigidity := by
  apply rigidity_of_inflationary
  intro π X
  obtain ⟨F,hm,hf⟩ := inducedByBorel π
  obtain ⟨G,hn,hg⟩ := inducedByBorel π.symm
  rw [← hf X, degree_le_iff]
  by_contra hne
  obtain ⟨S,q,D,hr,hs,hq⟩ := auxiliary hc hf hn hg hne
  obtain ⟨c,k,P,Q,hshift,hav⟩ := shifted_law hm hf hr.measurable X hs
  let d : Frame := ⟨π,F,G,hf,hm,hg,X,S,q,hr.measurable,hq,c,k,P,Q,hshift⟩
  have ht : degree X ≤ degree (F (join (join X S) (join P Q))) := d.decode_frame hr
  rw [hf] at ht
  apply hav
  rw [← degree_le_iff, hg, OrderIso.symm_apply_le]
  exact ht

end ArithDegrees
