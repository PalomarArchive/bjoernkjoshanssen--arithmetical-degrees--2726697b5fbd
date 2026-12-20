module

public import ArithmeticalDegrees.Avoidance

/-!
# Reading colors along a path

Output bits are in order of the selected marks. The reader is total,
using false after the last mark if there are only finitely many marks.
-/

@[expose] public section

open Filter Topology
open OAI.TuringRigidity (Oracle join reduces_join_left reduces_join_right)
open OAI.TuringRigidity.UniformArithmetic
open OAI.TuringRigidity.EncodedForcing (word word_primrec)
open OAI.TuringRigidity.ArithmeticJoinSections (realizes_arith)
open OAI.TuringRigidity.FiniteShuffle
open OAI.TuringRigidity.ShuffleRequirements

namespace ArithDegrees.Forcing

open scoped Classical

noncomputable def flags (S Z : Oracle) : Oracle :=
  fun i => decide (S i = true ∧ OnPath i Z)

theorem flags_iff (S Z i) : flags S Z i = true ↔ S i = true ∧ OnPath i Z := by
  simp [flags]

theorem flags_arith : ArithmeticOracle (fun O _ => flags (O 0) (O 1)) := by
  have h := ((Arith.query 0).comp _ right_primrec).and
    (realizes_arith (parameter_arith 1) (left_primrec.comp right_primrec) (Primrec.const 0))
  exact h.congr fun _ _ => (flags_iff _ _ _).symm

def selectColors (s : Stem) : Stem :=
  (List.range s.length).flatMap fun i => bif s.getD i false then [color i] else []

theorem select_primrec : Primrec selectColors := by
  apply Primrec.list_flatMap (Primrec.list_range.comp Primrec.list_length)
  exact Primrec.to₂ (Primrec.cond ((Primrec.list_getD false).comp Primrec.fst Primrec.snd)
    (Primrec.list_cons.comp ((Primrec.nat_bodd.comp right_primrec).comp Primrec.snd)
      (Primrec.const [])) (Primrec.const []))

noncomputable def output (S Z : Oracle) : Oracle := fun n =>
  decide (∃ s : Stem, Realizes s (flags S Z) ∧ (selectColors s).getD n false = true)

theorem output_arith : Arith (fun O n => output (O 0) (O 1) n = true) := by
  have h := realizes_arith flags_arith right_primrec (Primrec.const 0)
  have hb := Arith.pure _ (Primrec.eq.comp ((Primrec.list_getD false).comp
    (select_primrec.comp (word_primrec.comp right_primrec)) left_primrec) (Primrec.const true))
  apply (h.and hb).ex.congr
  intro O n
  simp only [output,decide_eq_true_eq,left,right,Nat.unpair_pair]
  exact ⟨fun ⟨m,hm⟩ => ⟨word m,hm⟩,fun ⟨s,hs⟩ =>
    ⟨Encodable.encode s, by simpa only [word_encode] using hs⟩⟩

theorem output_le (S Z : Oracle) : output S Z ≤ₐ join S Z := by
  let O : Oracles := fun i => if i = 0 then S else Z
  refine of_arith output_arith O (fun i => ?_) (fun _ => Iff.rfl)
  unfold O
  split
  · exact reduces_join_left _ _
  · exact reduces_join_right _ _

theorem measurable_output (S : Oracle) : Measurable (output S) := by
  refine Measurable.of_eval fun n => measurable_to_bool ?_
  exact measurable_arith output_arith (F := fun Z i => if i = 0 then S else Z)
    (fun i => by
      by_cases h : i = 0
      · simp [h]
      · simp only [h, ite_false]
        exact measurable_id) n

noncomputable def trace (S Z : Oracle) (n : ℕ) : Stem :=
  (List.range n).flatMap fun i => bif flags S Z i then [color i] else []

theorem select_initial (S Z n) : selectColors (initial (flags S Z) n) = trace S Z n := by
  unfold selectColors trace
  rw [prefix_length]
  apply List.flatMap_congr
  intro i hi
  rw [prefix_getD _ _ _ (List.mem_range.mp hi)]

theorem trace_succ (S Z n) : trace S Z (n+1) =
    trace S Z n ++ (bif flags S Z n then [color n] else []) := by
  simp [trace,List.range_succ]

theorem trace_mono (S Z) {n m : ℕ} (h : n ≤ m) : trace S Z n <+: trace S Z m := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ i _ ih =>
    rw [trace_succ]
    exact ih.trans ⟨_,rfl⟩

theorem trace_const (S Z) {n m : ℕ} (h : n ≤ m)
    (hn : ∀ i, n ≤ i → i < m → flags S Z i ≠ true) : trace S Z m = trace S Z n := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    have hb := Bool.eq_false_iff.mpr (hn i hi (by omega))
    rw [trace_succ,hb,ih (fun j hj hk => hn j hj (by omega))]
    simp

theorem trace_realizes (S Z n) : Realizes (trace S Z n) (output S Z) := by
  intro i hi
  rw [Bool.eq_iff_iff]
  simp only [output, decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨initial (flags S Z) n,(realizes_initial _ _ _).mpr (fun _ _ => rfl),
      by rwa [select_initial]⟩
  · rintro ⟨s,hs,ht⟩
    have he : initial (flags S Z) s.length = s := (prefix_agree hs).symm.trans (prefix_default s)
    rw [← show selectColors (initial (flags S Z) s.length) = selectColors s by rw [he],
      select_initial] at ht
    have hlen : i < (trace S Z s.length).length := by
      by_contra! h
      simp [List.getD,List.getElem?_eq_none h] at ht
    rcases le_total n s.length with h|h
    · exact (getD_of_prefix (trace_mono _ _ h) _ hi).trans ht
    · exact (getD_of_prefix (trace_mono _ _ h) _ hlen).symm.trans ht

theorem trace_agree {S T Z : Oracle} {k : ℕ} (h : Agree k S T) :
    trace S Z k = trace T Z k := by
  rw [← select_initial,← select_initial]
  apply congrArg selectColors
  apply prefix_agree
  intro i hi
  simp only [flags,h i hi]

theorem trace_local (S Z : Oracle) (n : ℕ) :
    ∀ᶠ Y in 𝓝 Z, trace S Y n = trace S Z n := by
  have he (i : ℕ) : ∀ᶠ Y in 𝓝 Z, flags S Y i = flags S Z i := by
    have hc : IsClopen {Y | OnPath i Y} := clopen_realizes _
    by_cases h : OnPath i Z
    · filter_upwards [hc.isOpen.mem_nhds h] with Y hy
      simp [flags,h,show OnPath i Y from hy]
    · filter_upwards [hc.isClosed.isOpen_compl.mem_nhds h] with Y hy
      simp [flags,h,show ¬ OnPath i Y from hy]
  filter_upwards [(eventually_all_finset (Finset.range n)).mpr (fun i _ => he i)] with Y hy
  rw [← select_initial,← select_initial]
  exact congrArg selectColors (prefix_agree fun i hi => hy i (Finset.mem_range.mpr hi))

theorem trace_open (S : Oracle) (n : ℕ) (s : Stem) :
    IsOpen {Z | trace S Z n = s} := by
  rw [isOpen_iff_mem_nhds]
  intro Z hz
  filter_upwards [trace_local S Z n] with Y hy
  exact hy.trans hz

end ArithDegrees.Forcing
