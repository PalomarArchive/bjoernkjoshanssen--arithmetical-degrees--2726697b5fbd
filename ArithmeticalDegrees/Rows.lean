module

public import ArithmeticalDegrees.Meet

/-!
# Five parameters for a generic sequence

Adapted from RequestProject.TT.Mask and RequestProject.TT.GenericList. The
generic meet here uses variation of the entire sequence of sums.
-/

@[expose] public section

open Filter hiding join
open Topology
open scoped TT.Rigidity
open OAI.TuringRigidity (Oracle join)
open TT (zaddO znegO continuous_zaddO continuous_znegO)
open TT.Rigidity (Row Rows sums seconds shift continuous_sums continuous_seconds
  continuous_shift open_shift replaceSums replaceSums_self sums_replaceSums col col_red)

namespace ArithDegrees

def InducedByBorel (π : Degree ≃o Degree) : Prop :=
  ∃ F : Oracle → Oracle, Measurable F ∧ Induces π F

theorem of_tt {A B : Oracle} (h : TT.TTReducible A B) : A ≤ₐ B := of_turing h.reduces

theorem le_of_add (A B : Oracle) : B ≤ₐ join A (zaddO A B) := by
  rw [← ojoin_eq]
  exact of_tt (TT.red_of_zaddO A B)

theorem add_le (A B : Oracle) : zaddO A B ≤ₐ join B A := by
  rw [← ojoin_eq]
  exact of_tt (TT.red_zaddO_ojoin A B)

namespace Representation

abbrev Family := Code → Oracle → Oracle

/-- For each input at least one Borel candidate gives the correct degree.
No assertion is made here about the complexity of choosing that candidate. -/
structure Covers (π : Degree ≃o Degree) (g : Family) : Prop where
  measurable : ∀ e, Measurable (g e)
  guess_image : ∀ X, ∃ e, degree (g e X) = π (degree X)


/-- The even steps in the alternating join/meet recurrence. -/
def Steps (u : Rows) : Prop :=
  ∀ i, Meet (degree (join (u i).1 (sums u))) (degree (seconds u)) (degree (u i).2)


theorem continuous_replace :
    Continuous (fun p : Rows × Oracle => replaceSums p.1 p.2) := by
  apply continuous_pi
  intro i
  have hcol : Continuous (col i) := (TT.Rigidity.col_functional i).continuous
  have h1 : Continuous (fun p : Rows × Oracle => col i p.2) := hcol.comp continuous_snd
  have h2 : Continuous (fun p : Rows × Oracle => znegO (p.1 i).2) :=
    continuous_znegO.comp ((continuous_apply i).comp continuous_fst).snd
  have h3 : Continuous (fun p : Rows × Oracle => (p.1 i).2) := ((continuous_apply i).comp continuous_fst).snd
  simpa only [Function.comp_def, replaceSums] using (continuous_zaddO.comp (h1.prodMk h2)).prodMk h3

theorem replace_twice (u : Rows) (t s : Oracle) :
    replaceSums (replaceSums u t) s = replaceSums u s := rfl

theorem open_replace : IsOpenMap (fun p : Rows × Oracle => replaceSums p.1 p.2) := by
  apply IsOpenMap.of_sections
  rintro ⟨u,t⟩
  refine ⟨fun v => (replaceSums v (sums u), sums v),
    ((continuous_replace.comp (continuous_id.prodMk continuous_const)).prodMk
      continuous_sums).continuousAt, ?_, ?_⟩
  · simp only [replace_twice, replaceSums_self, sums_replaceSums]
  · intro v
    exact replaceSums_self v

theorem generic_steps : ∀ᶠ u in residual Rows, Steps u := by
  unfold Steps
  refine eventually_countable_forall.mpr fun i => ?_
  refine generic_meet_of_variation (continuous_join.comp
    ((continuous_apply i).fst.prodMk continuous_sums)) continuous_seconds
    (continuous_apply i).snd ?_ _ continuous_replace open_replace
    (fun u => ⟨sums u, replaceSums_self u⟩) ?_
  · intro u
    exact ⟨(le_of_add _ _).trans (join_mono (ArithmeticallyReducible.refl _)
      (of_tt (col_red i (fun k => zaddO (u k).1 (u k).2)))), of_tt (col_red i (fun k => (u k).2))⟩
  · intro u t
    refine ⟨rfl, rfl, ?_⟩
    simp only [sums_replaceSums]
    have hcol : col i t ≤ₐ t := of_tt (TT.ttReducible_of_isTTFunctional
      (TT.Rigidity.col_functional i) t)
    have hneg : znegO (u i).2 ≤ₐ (u i).2 :=
      of_tt (TT.ttReducible_of_isTTFunctional TT.isTTFunctional_neg _)
    exact ((add_le (col i t) (znegO (u i).2)).trans (join_mono hneg hcol)).join_le
      (le_join_right _ _)

abbrev PairCode := Code × Code
abbrev ListCode := Code × PairCode × PairCode

/-- Run one join/meet step with guesses for the two parameters. -/
def step (m : Row → Oracle) (g : Family) (e : PairCode) (u : Rows) (X : Oracle) : Oracle :=
  m (join X (g e.1 (sums u)), g e.2 (seconds u))

theorem mStep {m : Row → Oracle} (hm : Measurable m)
    {g : Family} (hg : ∀ e, Measurable (g e)) (e : PairCode)
    {u : Rows → Rows} {X : Rows → Oracle} (hu : Measurable u) (hX : Measurable X) :
    Measurable fun v => step m g e (u v) (X v) :=
  hm.comp ((mJoin hX ((hg e.1).comp (continuous_sums.measurable.comp hu))).prodMk
    ((hg e.2).comp (continuous_seconds.measurable.comp hu)))

theorem step_correct {π : Degree ≃o Degree} {m : Row → Oracle}
    (hs : ∀ A B c, Meet (degree A) (degree B) c → degree (m (A, B)) = c)
    {u : Rows} (hu : Steps u) {g : Family} {e : PairCode}
    (hd : degree (g e.1 (sums u)) = π (degree (sums u)))
    (he : degree (g e.2 (seconds u)) = π (degree (seconds u)))
    (i : ℕ) {X : Oracle} (hx : degree X = π (degree (u i).1)) :
    degree (step m g e u X) = π (degree (u i).2) := by
  apply hs
  rw [map_join hx hd, he]
  exact (hu i).map π

def firsts (m : Row → Oracle) (g : Family) (e : ListCode) (u : Rows) : ℕ → Oracle
  | 0 => g e.1 (u 0).1
  | i+1 => step m g e.2.2 (shift u) (step m g e.2.1 u (firsts m g e u i))

def candidate (m : Row → Oracle) (g : Family) (e : ListCode) (u : Rows) : Rows :=
  fun i => (firsts m g e u i, step m g e.2.1 u (firsts m g e u i))

theorem measurable_candidate {m : Row → Oracle} (hm : Measurable m)
    {g : Family} (hg : ∀ e, Measurable (g e)) (e : ListCode) :
    Measurable (candidate m g e) := by
  have h : ∀ i, Measurable fun u => firsts m g e u i := by
    intro i
    induction i with
    | zero => exact (hg e.1).comp (continuous_apply 0).fst.measurable
    | succ i ih =>
      exact mStep hm hg e.2.2 continuous_shift.measurable (mStep hm hg e.2.1 measurable_id ih)
  exact Measurable.of_eval fun i => (h i).prodMk (mStep hm hg e.2.1 measurable_id (h i))

def Images (π : Degree ≃o Degree) (a b : Row) : Prop :=
  degree b.1 = π (degree a.1) ∧ degree b.2 = π (degree a.2)

/-- A countable family of Borel maps suffices on a generic sequence. We never
assert that the set where a particular guess is correct is measurable. -/
theorem generic_list {π : Degree ≃o Degree} {g : Family} (h : Covers π g) :
    ∃ F : ListCode → Rows → Rows, (∀ e, Measurable (F e)) ∧
      ∀ᶠ u in residual Rows, ∃ e, ∀ i, Images π (u i) (F e u i) := by
  obtain ⟨m, hm, hs⟩ := selector
  refine ⟨candidate m g, measurable_candidate hm h.measurable, ?_⟩
  filter_upwards [generic_steps, (tendsto_residual_of_isOpenMap continuous_shift
    open_shift).eventually generic_steps] with u hu hv
  obtain ⟨a, ha⟩ := h.guess_image (u 0).1
  obtain ⟨d, hd⟩ := h.guess_image (sums u)
  obtain ⟨e, he⟩ := h.guess_image (seconds u)
  obtain ⟨d', hd'⟩ := h.guess_image (sums (shift u))
  obtain ⟨e', he'⟩ := h.guess_image (seconds (shift u))
  let c : ListCode := (a, (d, e), (d', e'))
  have even := step_correct hs hu (g := g) (e := (d, e)) hd he
  have odd := step_correct hs hv (g := g) (e := (d', e')) hd' he'
  have first : ∀ i, degree (firsts m g c u i) = π (degree (u i).1) := by
    intro i
    induction i with
    | zero => exact ha
    | succ i ih => exact odd i (even i ih)
  exact ⟨c, fun i => ⟨first i, even i (first i)⟩⟩


end Representation
end ArithDegrees
