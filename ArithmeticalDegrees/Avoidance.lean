module

public import ArithmeticalDegrees.Truth

/-!
# A generic restrained coloring avoids the prescribed cone
-/

@[expose] public section

open Filter hiding join
open OAI.TuringRigidity (Oracle join reduces_refl)
open OAI.TuringRigidity.UniformArithmetic
open OAI.TuringRigidity.EncodedForcing (word word_primrec)
open OAI.TuringRigidity.ArithmeticJoinSections (realizes_arith)
open OAI.TuringRigidity.ArithmeticCommonRequirement (prefix_arith)

namespace ArithDegrees.Forcing

/-- The parameter W is fixed in this lemma. Only a finite conjunction
of properties of individually arithmetic paths is needed. -/
theorem fixed_free {W : Oracle} {F : Set Oracle} (hs : Side W F) (s : Stem) :
    ∃ Q, Arith Q ∧ ∀ n, Q (fun _ => W) n ↔ Free s (word n) F := by
  classical
  obtain ⟨hf,ha⟩ := hs
  induction F, hf using Set.Finite.induction_on with
  | empty =>
    exact ⟨fun _ _ => 0 = (0 : ℕ), equal (Primrec.const 0) (Primrec.const 0),
      fun _ => by simp [Free]⟩
  | @insert Z F _ _ ih =>
    obtain ⟨Q,hQ,h⟩ := ih (fun x hx => ha x (Set.mem_insert_of_mem _ hx))
    obtain ⟨f,hf,rfl⟩ := le_iff_arithmetic.mp (ha Z (Set.mem_insert _ _))
    have ht := realizes_arith (hf.subst (parameter_arith 0)) (left_primrec.comp right_primrec)
      (Primrec.const 0)
    have h₁ := (less right_primrec (Primrec.const s.length)).neg
    have h₂ := less right_primrec (Primrec.list_length.comp (word_primrec.comp left_primrec))
    have h₃ := arith_get left_primrec right_primrec
    refine ⟨_, hQ.and (h₁.imp (h₂.imp (h₃.imp ht.neg))).all, ?_⟩
    intro n
    simp only [h,left,right,Nat.unpair_pair,not_lt]
    constructor
    · rintro ⟨a,b⟩ i hi hl hb Y hy
      rcases hy with rfl | hy
      · exact b i hi hl hb
      · exact a i hi hl hb Y hy
    · intro a
      exact ⟨fun i hi hl hb Y hy => a i hi hl hb Y (Set.mem_insert_of_mem _ hy),
        fun i hi hl hb => a i hi hl hb _ (Set.mem_insert _ _)⟩

theorem defined_by_possibility {R : Relation} (hr : Stable R) (hu : Effective (possible R))
    {W B : Oracle} {s F} (hf : Side W F)
    (h : ∀ n, B n = true ↔ ∃ S ∈ N s F, Seen R W n S) : B ≤ₐ W := by
  obtain ⟨Q,hQ,hq⟩ := fixed_free hf s
  have hp := prefix_arith (Primrec.const (Encodable.encode s)) right_primrec
  have ha := (hp.and (hu.and (hQ.comp _ right_primrec))).ex
  refine of_arith ha (fun _ => W) (fun _ => reduces_refl _) ?_
  intro n
  rw [h n]
  simp only [left,right,Nat.unpair_pair,hq,word_encode]
  constructor
  · rintro ⟨j,hs,⟨E,he,ht⟩,hfree⟩
    obtain ⟨S,hS⟩ := nonempty_N (word j) (F ∪ E)
    exact ⟨S,refine_N hs hfree Set.subset_union_left hS,
      _,E,he,side_mono Set.subset_union_right _ hS,ht⟩
  · rintro ⟨S,hs,t,E,he,ht,hR⟩
    obtain ⟨u,h₁,h₂,_,_,hk⟩ := common_N hs ht
    refine ⟨Encodable.encode u,?_⟩
    rw [word_encode]
    exact ⟨h₁,⟨_,hf.union he,hr _ _ _ _ _ _ hk hR⟩,h₂⟩

theorem disagreement {R : Relation} (hr : Stable R) (hu : Effective (possible R))
    {W B : Oracle} (hb : ¬ B ≤ₐ W) :
    ∀ᶠ S in generic W, ¬ ∀ n, B n = true ↔ Seen R W n S := by
  apply Task.eventually
  intro s F hf
  have hn : ¬ ∀ n, B n = true ↔ ∃ S ∈ N s F, Seen R W n S :=
    fun h => hb (defined_by_possibility hr hu hf h)
  obtain ⟨n,h⟩ := not_forall.mp hn
  by_cases b : B n = true
  · exact ⟨s,F,hf,Set.Subset.rfl,fun S hs k =>
      h ⟨fun _ => ⟨S,hs,(k n).mp b⟩,fun _ => b⟩⟩
  · have hex : ∃ S ∈ N s F, Seen R W n S := by
      by_contra he
      exact h (iff_of_false b he)
    obtain ⟨S,hs,t,E,he,ht,hR⟩ := hex
    obtain ⟨u,_,_,_,h₁,h₂⟩ := common_N hs ht
    exact ⟨u,_,hf.union he,h₁,fun X hx k => b ((k n).mpr ⟨t,E,he,h₂ hx,hR⟩)⟩

theorem avoid {W B : Oracle} (hb : ¬ B ≤ₐ W) :
    ∀ᶠ S in generic W, ¬ B ≤ₐ join W S := by
  have h (c : Code) : ∀ᶠ S in generic W, eval c (join W S) ≠ B := by
    have ha : Arith (fun O n => eval c (join (O 1) (O 0)) n = true) :=
      query_at ((eval_arithmetic c).subst (join_arith (parameter_arith 1) (parameter_arith 0)))
        (Primrec.const 0) Primrec.id
    obtain ⟨R,hr,hu,ht⟩ := truth ha
    filter_upwards [ht W,disagreement hr hu hb] with S hs hd he
    apply hd
    intro n
    simpa only [params,Function.update_self,Function.update_of_ne (show (1 : ℕ) ≠ 0 by decide),
      he] using hs n
  filter_upwards [eventually_countable_forall.mpr h] with S hs h'
  obtain ⟨c,hc⟩ := le_iff_eval.mp h'
  exact hs c hc

end ArithDegrees.Forcing
