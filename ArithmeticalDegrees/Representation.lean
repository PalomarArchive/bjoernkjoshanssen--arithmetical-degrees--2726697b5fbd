module

public import ArithmeticalDegrees.Comparison
public import ArithmeticalDegrees.Sparse
public import OAI.Computability.DegreeRigidity.Computability.ArithmeticJoinSections

/-!
# Every order automorphism has a Borel representative

The pullback of a pattern of lower bounds is adapted from RequestProject.TT.Mask.
Here the candidates range over all finite jump levels, and the coding theorem
uses the sparse arrays of ArithmeticalDegrees.Sparse.
-/

@[expose] public section

open OAI.TuringRigidity (Oracle join reduces_join_left reduces_join_right)
open OAI.TuringRigidity.UniformArithmetic
open OAI.TuringRigidity.FiniteShuffle
open OAI.TuringRigidity.ShuffleRequirements
open OAI.TuringRigidity.EncodedForcing (word)
open OAI.TuringRigidity.ArithmeticJoinSections (realizes_arith)

namespace ArithDegrees

/-- A single real coding the cylinders on which a given output bit is true
suffices to evaluate a continuous function arithmetically at any argument. -/
theorem continuous_parameter {F : Oracle → Oracle} (hf : Continuous F) :
    ∃ R, ∀ Y, F Y ≤ₐ join R Y := by
  classical
  let R : Oracle := fun t => decide (∀ Y, Realizes (word (right t)) Y → F Y (left t) = true)
  have ha := ((Arith.query 0).and (realizes_arith (parameter_arith 1) right_primrec
    (Primrec.const 0))).ex
  refine ⟨R, fun Y => ?_⟩
  let O : Oracles := fun i => if i = 0 then R else Y
  refine of_arith ha O (fun i => ?_) ?_
  · unfold O
    split
    · exact reduces_join_left R Y
    · exact reduces_join_right R Y
  · intro n
    simp only [O, R, left, right, Nat.unpair_pair, ite_true, Nat.one_ne_zero, ite_false,
      decide_eq_true_eq]
    constructor
    · rintro ⟨m, h, hY⟩
      exact h Y hY
    · intro hy
      have ho : IsOpen {Z | F Z n = true} :=
        (isOpen_discrete ({true} : Set Bool)).preimage ((continuous_apply n).comp hf)
      obtain ⟨k, hk⟩ := TT.exists_cyl_subset ho (X := Y) hy
      refine ⟨Encodable.encode (initial Y k), ?_⟩
      rw [word_encode]
      exact ⟨fun Z hz => hk ((realizes_initial _ _ _).mp hz).symm,
        (realizes_initial _ _ _).mpr (fun _ _ => rfl)⟩

theorem coding_pattern :
    ∃ (R : Oracle) (C : ℕ → Oracle), ∀ Y, ∃ V, V ≤ₐ join R Y ∧
      ∀ i, C i ≤ₐ V ↔ Y i = true := by
  obtain ⟨C,V,hV,h⟩ := Sparse.continuous_pattern
  obtain ⟨R,hr⟩ := continuous_parameter hV
  exact ⟨R,C,fun Y => ⟨V Y, hr Y, h Y⟩⟩

namespace Representation

/-- Read the set of degrees on a fixed list which lie below W. -/
noncomputable def readBelow (A : ℕ → Oracle) (W : Oracle) : Oracle := by
  classical
  exact fun i => decide (ArithmeticallyReducible (A i) W)

theorem readBelow_iff (A : ℕ → Oracle) (W : Oracle) (i : ℕ) :
    readBelow A W i = true ↔ degree (A i) ≤ degree W := by
  classical
  simp [readBelow, degree_le_iff]

theorem measurable_readBelow (A : ℕ → Oracle) : Measurable (readBelow A) := by
  refine Measurable.of_eval fun i => measurable_to_bool ?_
  have hs : MeasurableSet {W | ArithmeticallyReducible (A i) W} := measurable_le measurable_const measurable_id
  convert hs using 1
  ext W
  exact readBelow_iff A W i


theorem exists_cover (π : Degree ≃o Degree) : ∃ g, Covers π g := by
  obtain ⟨R, C, h⟩ := coding_pattern
  obtain ⟨B, hB⟩ := degree_surjective (π.symm (degree R))
  choose A hA using fun i => degree_surjective (π.symm (degree (C i)))
  refine ⟨fun e X => readBelow A (eval e (join B X)), ?_, ?_⟩
  · intro e
    exact (measurable_readBelow A).comp ((measurable_eval e).comp
      (mJoin measurable_const measurable_id))
  · intro X
    obtain ⟨Y, hY⟩ := degree_surjective (π (degree X))
    obtain ⟨V, hV, hC⟩ := h Y
    obtain ⟨W, hW⟩ := degree_surjective (π.symm (degree V))
    have hx : degree X = π.symm (degree Y) := by rw [hY, OrderIso.symm_apply_apply]
    have hw : degree W ≤ degree (join B X) := by
      rw [hW, map_join hB hx, π.symm.le_iff_le]
      exact hV
    have eq : readBelow A W = Y := by
      funext i
      rw [Bool.eq_iff_iff, readBelow_iff, hA, hW, π.symm.le_iff_le, degree_le_iff, hC]
    obtain ⟨e, he⟩ := le_iff_eval.mp (degree_le_iff.mp hw)
    refine ⟨e, ?_⟩
    rw [he, eq, hY]

end Representation

/-- Borel representation in ZFC. Neither continuity nor a fixed cone
is required of the given order automorphism. -/
theorem inducedByBorel (π : Degree ≃o Degree) : InducedByBorel π := by
  obtain ⟨_, h⟩ := Representation.exists_cover π
  exact h.inducedByBorel

end ArithDegrees
