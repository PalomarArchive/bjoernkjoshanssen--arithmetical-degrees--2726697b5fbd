module

public import ArithmeticalDegrees.Blocking

/-!
# The arithmetic truth lemma for restrained colorings

We track the union of all conditions forcing a formula and the predicate
saying some finite restraint works at a specified stem. Only the latter
must be arithmetic. The induction follows the formula constructors used
in DegreeRigidity's ArithmeticGenericTruth.
-/

@[expose] public section

open Filter
open OAI.TuringRigidity (Oracle)
open OAI.TuringRigidity.UniformArithmetic
open OAI.TuringRigidity.FiniteShuffle
open OAI.TuringRigidity.ShuffleRequirements
open OAI.TuringRigidity.EncodedForcing (word word_primrec)

namespace ArithDegrees.Forcing

abbrev Relation := Oracle → ℕ → Stem → Set Oracle → Prop

def Stable (R : Relation) : Prop :=
  ∀ W n s F t E, N t E ⊆ N s F → R W n s F → R W n t E

def possible (R : Relation) : StemPredicate :=
  fun W n s => ∃ F, Side W F ∧ R W n s F

def Seen (R : Relation) (W : Oracle) (n : ℕ) (S : Oracle) : Prop :=
  ∃ s F, Side W F ∧ S ∈ N s F ∧ R W n s F

def Avoids (R : Relation) : Relation :=
  fun W n s F => ∀ S ∈ N s F, ¬ Seen R W n S

theorem avoids_iff {R : Relation} (hr : Stable R) {W : Oracle} {n s F} (hf : Side W F) :
    Avoids R W n s F ↔ Excludes (possible R) W n s F := by
  constructor
  · rintro h t hst ⟨E,he,ht⟩ hfree
    obtain ⟨S,hS⟩ := nonempty_N t (F ∪ E)
    exact h S (refine_N hst hfree Set.subset_union_left hS)
      ⟨t,E,he,side_mono Set.subset_union_right _ hS,ht⟩
  · rintro h S hs ⟨t,E,he,ht,hR⟩
    obtain ⟨u,hu,hf',_,_,hk⟩ := common_N hs ht
    exact h u hu ⟨_,hf.union he,hr _ _ _ _ _ _ hk hR⟩ hf'

theorem effective_avoids {R : Relation} (hr : Stable R) (hu : Effective (possible R)) :
    Effective (possible (Avoids R)) := by
  apply (effective_excludes hu).congr
  intro O n
  exact ⟨fun ⟨F,hf,h⟩ => ⟨F,hf,(avoids_iff hr hf).mpr h⟩,
    fun ⟨F,hf,h⟩ => ⟨F,hf,(avoids_iff hr hf).mp h⟩⟩

theorem generic_neg (R : Relation) (W : Oracle) :
    ∀ᶠ S in generic W, ∀ n, ¬ Seen R W n S ↔ Seen (Avoids R) W n S := by
  refine eventually_countable_forall.mpr fun n => ?_
  apply Task.eventually
  intro s F hf
  by_cases h : Avoids R W n s F
  · exact ⟨s,F,hf,Set.Subset.rfl,fun S hs =>
      ⟨fun _ => ⟨s,F,hf,hs,h⟩,fun _ => h S hs⟩⟩
  unfold Avoids at h
  push Not at h
  obtain ⟨S,hs,t,E,he,ht,hR⟩ := h
  obtain ⟨u,_,_,_,h₁,h₂⟩ := common_N hs ht
  refine ⟨u,_,hf.union he,h₁,fun X hx => ?_⟩
  exact ⟨fun hn => (hn ⟨t,E,he,h₂ hx,hR⟩).elim,
    fun ⟨v,G,_,hv,hg⟩ => hg X hv⟩

theorem possible_and {R T : Relation} (hr : Stable R) (ht : Stable T)
    (W n s) : possible (fun W n s F => R W n s F ∧ T W n s F) W n s ↔
      possible R W n s ∧ possible T W n s := by
  constructor
  · exact fun ⟨F,hf,h,k⟩ => ⟨⟨F,hf,h⟩,⟨F,hf,k⟩⟩
  · rintro ⟨⟨F,hf,h⟩,⟨E,he,k⟩⟩
    exact ⟨_,hf.union he,hr _ _ _ _ _ _ (side_mono Set.subset_union_left _) h,
      ht _ _ _ _ _ _ (side_mono Set.subset_union_right _) k⟩

theorem seen_and {R T : Relation} (hr : Stable R) (ht : Stable T)
    (W n S) : Seen (fun W n s F => R W n s F ∧ T W n s F) W n S ↔
      Seen R W n S ∧ Seen T W n S := by
  constructor
  · exact fun ⟨s,F,hf,hs,h,k⟩ => ⟨⟨s,F,hf,hs,h⟩,⟨s,F,hf,hs,k⟩⟩
  · rintro ⟨⟨s,F,hf,hs,h⟩,⟨t,E,he,ht',k⟩⟩
    obtain ⟨u,_,_,hu,h₁,h₂⟩ := common_N hs ht'
    exact ⟨u,_,hf.union he,hu,hr _ _ _ _ _ _ h₁ h,ht _ _ _ _ _ _ h₂ k⟩

theorem seen_constant (P : Oracle → ℕ → Prop) (W n S) :
    Seen (fun W n _ _ => P W n) W n S ↔ P W n :=
  ⟨fun ⟨_,_,_,_,h⟩ => h,fun h =>
    ⟨[],∅,side_empty _,⟨fun _ hi => by simp at hi,by simp⟩,h⟩⟩

def query : Relation := fun _ n s F => ∀ S ∈ N s F, S n = true

theorem possible_query (W n s) :
    possible query W n s ↔ n < s.length ∧ s.getD n false = true := by
  constructor
  · rintro ⟨F,_,h⟩
    have ht : s.getD n false = true := h _ ⟨realizes_default s, by
      intro i hi he
      simp [List.getD,List.getElem?_eq_none hi] at he⟩
    refine ⟨?_,ht⟩
    by_contra! hl
    simp [List.getD,List.getElem?_eq_none hl] at ht
  · exact fun ⟨hl,h⟩ => ⟨∅,side_empty W,fun _ hs => (hs.1 n hl).symm.trans h⟩

theorem seen_query (W n S) : Seen query W n S ↔ S n = true := by
  constructor
  · exact fun ⟨_,_,_,h,k⟩ => k _ h
  · intro hn
    have hs := (realizes_initial S S (n+1)).mpr (fun _ _ => rfl)
    refine ⟨_,∅,side_empty W,⟨hs,by simp⟩,fun Y hY => ?_⟩
    exact ((realizes_initial _ _ _).mp hY.1 n (by omega)).symm.trans hn

def params (W S : Oracle) : Oracles := Function.update (fun _ => W) 0 S

theorem truth {P : Predicate} (hp : Arith P) :
    ∃ R : Relation, Stable R ∧ Effective (possible R) ∧
      ∀ W, ∀ᶠ S in generic W, ∀ n, P (params W S) n ↔ Seen R W n S := by
  induction hp with
  | pure P h =>
    refine ⟨fun _ n _ _ => P n, fun _ _ _ _ _ _ _ h => h, ?_, fun W =>
      Eventually.of_forall fun S n => (seen_constant (fun _ => P) W n S).symm⟩
    exact (Arith.pure _ (h.comp left_primrec)).congr fun _ _ =>
      ⟨fun h => ⟨∅,side_empty _,h⟩,fun ⟨_,_,h⟩ => h⟩
  | query i =>
    by_cases hi : i = 0
    · subst i
      refine ⟨query,fun _ _ _ _ _ _ h k S hs => k S (h hs),?_,fun W =>
        Eventually.of_forall fun S n => by simp [params,seen_query]⟩
      have h := less left_primrec (Primrec.list_length.comp (word_primrec.comp right_primrec))
      exact (h.and (arith_get right_primrec left_primrec)).congr
        (fun _ _ => (possible_query _ _ _).symm)
    · refine ⟨fun W n _ _ => W n = true,fun _ _ _ _ _ _ _ h => h,?_,fun W =>
        Eventually.of_forall fun S n => ?_⟩
      · exact ((Arith.query 1).comp _ left_primrec).congr fun _ _ =>
          ⟨fun h => ⟨∅,side_empty _,h⟩,fun ⟨_,_,h⟩ => h⟩
      · simpa only [params,Function.update_of_ne hi] using
          (seen_constant (fun W n => W n = true) W n S).symm
  | neg _ ih =>
    obtain ⟨R,hr,hu,ht⟩ := ih
    refine ⟨Avoids R,fun _ _ _ _ _ _ h k S hs => k S (h hs),effective_avoids hr hu,fun W => ?_⟩
    filter_upwards [ht W,generic_neg R W] with S hs hn n
    exact (not_congr (hs n)).trans (hn n)
  | and _ _ ih ik =>
    obtain ⟨R,hr,hu,ht⟩ := ih
    obtain ⟨T,hT,hv,hh⟩ := ik
    refine ⟨fun W n s F => R W n s F ∧ T W n s F,
      fun _ _ _ _ _ _ h k => ⟨hr _ _ _ _ _ _ h k.1,hT _ _ _ _ _ _ h k.2⟩,
      (hu.and hv).congr (fun _ _ => (possible_and hr hT _ _ _).symm),fun W => ?_⟩
    filter_upwards [ht W,hh W] with S hs hk n
    exact (and_congr (hs n) (hk n)).trans (seen_and hr hT W n S).symm
  | ex _ ih =>
    obtain ⟨R,hr,hu,ht⟩ := ih
    refine ⟨fun W n s F => ∃ j, R W (Nat.pair n j) s F,?_,?_,fun W => ?_⟩
    · rintro _ _ _ _ _ _ h ⟨j,hj⟩
      exact ⟨j,hr _ _ _ _ _ _ h hj⟩
    · have h := hu.comp _ (Primrec₂.natPair.comp
        (Primrec₂.natPair.comp (left_primrec.comp left_primrec) right_primrec)
        (right_primrec.comp left_primrec))
      apply h.ex.congr
      intro O n
      simp only [left,right,Nat.unpair_pair,possible]
      exact ⟨fun ⟨j,F,hf,h⟩ => ⟨F,hf,j,h⟩,fun ⟨F,hf,j,h⟩ => ⟨j,F,hf,h⟩⟩
    · filter_upwards [ht W] with S hs n
      exact ⟨fun ⟨j,hj⟩ => by
        obtain ⟨s,F,hf,h,hR⟩ := (hs _).mp hj
        exact ⟨s,F,hf,h,j,hR⟩,
        fun ⟨s,F,hf,h,j,hR⟩ => ⟨j,(hs _).mpr ⟨s,F,hf,h,hR⟩⟩⟩
  | comp f _ hf ih =>
    obtain ⟨R,hr,hu,ht⟩ := ih
    refine ⟨fun W n => R W (f n),fun _ _ => hr _ _,?_,
      fun W => (ht W).mono fun S hs n => hs (f n)⟩
    exact (hu.comp _ (Primrec₂.natPair.comp (hf.comp left_primrec) right_primrec)).congr
      (fun _ _ => by simp only [left,right,Nat.unpair_pair,possible])

end ArithDegrees.Forcing
