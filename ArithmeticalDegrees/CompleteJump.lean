module

public import ArithmeticalDegrees.Statement
public import ArithmeticalDegrees.Rigidity

/-!
# Independence of the choice of jump

We verify the relative completeness specification for the oracle halting
set. It then follows by induction that all choices of complete jump give
the same finite-jump comparison. The last two theorems exhibit a concrete
presentation and prove the standalone statement.
-/

@[expose] public section

namespace ArithDegrees.Standard

open OAI.TuringRigidity (Oracle oracleFunction Reduces reduces_refl reduces_trans)
open OAI.TuringRigidity.ArithmeticHierarchy (RecursivePred Form Quant)
open OAI.TuringRigidity.OracleJump (jump iterate halts_sigma exists_recursive_jump jump_mono)

theorem jump_isJump : IsJump jump := by
  classical
  intro Y
  constructor
  · obtain ⟨Q,hQ,he⟩ := halts_sigma Y
    refine ⟨fun i => decide (Q i), ?_, ?_⟩
    · have h : RecursivePred Y Q := hQ
      change Reduces (fun i => decide (Q i)) Y
      apply RecursiveIn.iff_nat.mpr
      exact h.of_eq (fun i => by by_cases hi : Q i <;> simp [oracleFunction,hi])
    · intro x
      simpa [jump, Quant] using he x
  · rintro X ⟨R,hR,hX⟩
    have hr : Nat.RecursiveIn {oracleFunction Y} (oracleFunction R) :=
      RecursiveIn.iff_nat.mp (show Reduces R Y from hR)
    have hp : RecursivePred Y (fun x => R x = true) :=
      hr.of_eq (fun i => by cases hi : R i <;> simp [oracleFunction,hi])
    have hx : RecursivePred (jump Y) (fun x => X x = true) :=
      Form.congr (n := 0) (s := true) (exists_recursive_jump hp) (fun x => (hX x).symm)
    change Reduces X (jump Y)
    apply RecursiveIn.iff_nat.mpr
    exact hx.of_eq (fun i => by cases hi : X i <;> simp [oracleFunction,hi])

/-- Only monotonicity of the concrete jump is needed. -/
theorem iterates {J : Oracle → Oracle} (hJ : IsJump J) (Y : Oracle) (n : ℕ) :
    Reduces (J^[n] Y) (iterate Y n) ∧ Reduces (iterate Y n) (J^[n] Y) := by
  induction n with
  | zero => exact ⟨reduces_refl Y, reduces_refl Y⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have h := hJ (J^[n] Y)
    have k := jump_isJump (J^[n] Y)
    exact ⟨reduces_trans (show Reduces (J (J^[n] Y)) (jump (J^[n] Y)) from k.2 _ h.1)
        (jump_mono ih.1),
      reduces_trans (jump_mono ih.2) (h.2 _ k.1)⟩

theorem finite_jump_iff {J : Oracle → Oracle} (hJ : IsJump J) (X Y : Oracle) :
    (∃ n : ℕ, leT X (J^[n] Y)) ↔ X ≤ₐ Y := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,reduces_trans (show Reduces X (J^[n] Y) from h) (iterates hJ Y n).1⟩
  · rintro ⟨n,h⟩
    exact ⟨n,reduces_trans h (iterates hJ Y n).2⟩

theorem canonical : Presents degree :=
  ⟨degree_surjective, jump, jump_isJump, fun X Y =>
    (degree_le_iff (X := X) (Y := Y)).trans (finite_jump_iff jump_isJump X Y).symm⟩

theorem rigidity : Claim := by
  intro D inst d hd π
  obtain ⟨hs,J,hJ,h⟩ := hd
  exact rigidity_of_presentation d hs (fun X Y =>
    ((h X Y).trans (finite_jump_iff hJ X Y)).trans (le_iff_turingReducible X Y)) π

end ArithDegrees.Standard
