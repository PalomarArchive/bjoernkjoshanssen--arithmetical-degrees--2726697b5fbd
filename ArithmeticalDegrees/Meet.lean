module

public import ArithmeticalDegrees.Category
public import ArithmeticalDegrees.Sections

/-!
# Borel selection of existing meets and generic meets

The order and selection arguments are adapted from RequestProject.TT.GenericMeet.
For the genericity argument we must handle discontinuous reductions. We use
Kuratowski–Ulam and arithmetic cone avoidance.
-/

@[expose] public section

open Filter hiding join
open Topology
open OAI.TuringRigidity (Oracle join)
open TT (ojoin)
open TT.Rigidity (mAll mImp select hit localize)

namespace ArithDegrees

theorem ojoin_eq (A B : Oracle) : ojoin A B = join A B := by
  funext n
  rcases (show n = 2 * (n/2) ∨ n = 2 * (n/2) + 1 by omega) with h | h
  · exact (congrArg (ojoin A B) h).trans (by rw [TT.ojoin_even, ← OAI.TuringRigidity.join_even A B (n/2), ← h])
  · exact (congrArg (ojoin A B) h).trans (by rw [TT.ojoin_odd, ← OAI.TuringRigidity.join_odd A B (n/2), ← h])

theorem continuous_join : Continuous fun p : Oracle × Oracle => join p.1 p.2 := by
  simpa only [ojoin_eq] using TT.continuous_ojoin

/-- The universal property of a meet, expressed on degrees. -/
def Meet (a b c : Degree) : Prop := ∀ d, d ≤ c ↔ d ≤ a ∧ d ≤ b

theorem Meet.unique {a b c d : Degree} (h : Meet a b c) (k : Meet a b d) : c = d :=
  le_antisymm ((k _).mpr ((h _).mp le_rfl)) ((h _).mpr ((k _).mp le_rfl))

theorem Meet.map {a b c : Degree} (h : Meet a b c) (π : Degree ≃o Degree) :
    Meet (π a) (π b) (π c) := by
  intro d
  obtain ⟨e, rfl⟩ := π.surjective d
  simp only [π.le_iff_le, h e]

theorem map_join {π : Degree ≃o Degree} {A B A' B' : Oracle}
    (h : degree A' = π (degree A)) (k : degree B' = π (degree B)) :
    degree (join A' B') = π (degree (join A B)) := by
  rw [degree_join, degree_join, h, k, π.map_sup]

theorem meet_iff (A B C : Oracle) :
    Meet (degree A) (degree B) (degree C) ↔
      (ArithmeticallyReducible C A ∧ ArithmeticallyReducible C B) ∧
      ∀ e : Code, ArithmeticallyReducible (eval e A) B → ArithmeticallyReducible (eval e A) C := by
  constructor
  · intro h
    exact ⟨(h _).mp le_rfl, fun e he =>
      (h (degree (eval e A))).mpr ⟨(eval_arithmetic e).le A, he⟩⟩
  · rintro ⟨⟨h, k⟩, hmax⟩ d
    obtain ⟨D, rfl⟩ := degree_surjective d
    simp only [degree_le_iff]
    refine ⟨fun l => ⟨l.trans h, l.trans k⟩, ?_⟩
    rintro ⟨hd, hB⟩
    obtain ⟨e, rfl⟩ := le_iff_eval.mp hd
    exact hmax e hB

section Borel

variable {Ω : Type} [MeasurableSpace Ω] {A B C : Ω → Oracle}

theorem mMeet (a : Measurable A) (b : Measurable B) (c : Measurable C) :
    MeasurableSet {x | Meet (degree (A x)) (degree (B x)) (degree (C x))} := by
  simp only [meet_iff]
  refine ((measurable_le c a).inter (measurable_le c b)).inter (mAll fun e => ?_)
  have f := (measurable_eval e).comp a
  exact mImp (measurable_le f b) (measurable_le f c)

theorem mJoin (a : Measurable A) (b : Measurable B) :
    Measurable fun x => join (A x) (B x) :=
  continuous_join.measurable.comp (a.prodMk b)

end Borel

/-- A single Borel operation represents every existing binary meet. -/
theorem selector :
    ∃ m : Oracle × Oracle → Oracle, Measurable m ∧
      ∀ A B c, Meet (degree A) (degree B) c → degree (m (A, B)) = c := by
  obtain ⟨m, hm, hs⟩ := select (fun (e : Code) (p : Oracle × Oracle) => eval e p.1)
    (fun p C => Meet (degree p.1) (degree p.2) (degree C))
    (fun e => (measurable_eval e).comp measurable_fst)
    (fun e => mMeet measurable_fst measurable_snd
      ((measurable_eval e).comp measurable_fst))
  refine ⟨m, hm, fun A B c h => Meet.unique (hs (A, B) ?_) h⟩
  obtain ⟨C, rfl⟩ := degree_surjective c
  obtain ⟨e, rfl⟩ := le_iff_eval.mp (degree_le_iff.mp ((h _).mp le_rfl).1)
  exact ⟨e, h⟩

/-- Variation in a free real while retaining a common lower bound. -/
theorem generic_meet_of_variation {Ω : Type} [TopologicalSpace Ω] [BaireSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {A B C : Ω → Oracle}
    (ha : Continuous A) (hb : Continuous B) (hc : Continuous C)
    (low : ∀ x, C x ≤ₐ A x ∧ C x ≤ₐ B x)
    (f : Ω × Oracle → Ω) (hf : Continuous f) (ho : IsOpenMap f)
    (hs : ∀ x, ∃ t, f (x,t) = x)
    (hv : ∀ x t, B (f (x,t)) = B x ∧ C (f (x,t)) = C x ∧ A (f (x,t)) ≤ₐ join (C x) t) :
    ∀ᶠ x in residual Ω, Meet (degree (A x)) (degree (B x)) (degree (C x)) := by
  have hm := (mMeet ha.measurable hb.measurable hc.measurable).compl.baireMeasurableSet
  by_contra hn
  obtain ⟨U, hu, hne, _, hg⟩ := localize hm isOpen_univ
    (fun k => hn (k.mono fun _ hk => by_contra fun h => hk trivial h))
  have ht : ∀ᶠ x in residual Ω, ∀ᶠ t in residual Oracle, f (x,t) ∈ U →
      ¬ Meet (degree (A (f (x,t)))) (degree (B (f (x,t)))) (degree (C (f (x,t)))) :=
    residual_sections ((tendsto_residual_of_isOpenMap hf ho).eventually hg)
  obtain ⟨x, hx, hxt⟩ := hit ht hu hne
  have hav : ∀ᶠ t in residual Oracle, ∀ e : Code,
      eval e (B x) ≤ₐ join (C x) t → eval e (B x) ≤ₐ C x := by
    refine eventually_countable_forall.mpr fun e => ?_
    by_cases h : eval e (B x) ≤ₐ C x
    · exact Eventually.of_forall fun _ _ => h
    · exact (cone_avoidance h).mono fun _ ht hp => (ht hp).elim
  obtain ⟨t₀, ht₀⟩ := hs x
  obtain ⟨t, ht', hbad, hgood⟩ := hit (hxt.and hav)
    (hu.preimage (hf.comp (continuous_const.prodMk continuous_id))) ⟨t₀, ht₀.symm ▸ hx⟩
  apply hbad ht'
  obtain ⟨hB, hC, hA⟩ := hv x t
  have hl := low (f (x,t))
  rw [hB, hC] at hl ⊢
  intro d
  obtain ⟨D, rfl⟩ := degree_surjective d
  simp only [degree_le_iff]
  refine ⟨fun hd => ⟨hd.trans hl.1, hd.trans hl.2⟩, ?_⟩
  rintro ⟨hda, hdb⟩
  obtain ⟨e, rfl⟩ := le_iff_eval.mp hdb
  exact hgood e (hda.trans hA)

/-- The second assertion of Lemma 3, including existence of the meet. -/
theorem generic_meet (W : Oracle) :
    ∀ᶠ p in residual (Oracle × Oracle),
      Meet (degree (join W p.1)) (degree (join W p.2)) (degree W) := by
  refine residual_of_sections (P := fun H J =>
    Meet (degree (join W H)) (degree (join W J)) (degree W))
    (mMeet (mJoin measurable_const measurable_fst) (mJoin measurable_const measurable_snd)
      measurable_const).baireMeasurableSet ?_
  refine Eventually.of_forall fun H => ?_
  simp only [meet_iff]
  refine (Eventually.of_forall (fun J => And.intro (le_join_left W H) (le_join_left W J))).and ?_
  refine eventually_countable_forall.mpr fun e => ?_
  by_cases h : eval e (join W H) ≤ₐ W
  · exact Eventually.of_forall fun _ _ => h
  · exact (cone_avoidance h).mono fun _ ht hp => (ht hp).elim

end ArithDegrees
