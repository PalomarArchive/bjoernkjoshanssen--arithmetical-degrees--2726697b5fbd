module

public import ArithmeticalDegrees.Category

/-!
# Simultaneous equations for a binary prefix

We work in the unscaled 2-adic group. The isomorphism onto the subgroup
of multiples of 2^k can be absorbed in the map that reads a translation.
Using countably many variables keeps the ambient compact space fixed.
Only finitely many of them occur in any one prefix test.
-/

@[expose] public section

open Filter Topology
open TT (Z2 cons shift zzero)
open OAI.TuringRigidity (Oracle)
open OAI.TuringRigidity.ShuffleRequirements (Realizes)

namespace ArithDegrees.Decoding

scoped instance : TopologicalSpace Z2 := inferInstanceAs (TopologicalSpace Oracle)
scoped instance : CompactSpace Z2 := inferInstanceAs (CompactSpace Oracle)
scoped instance : T2Space Z2 := inferInstanceAs (T2Space Oracle)
scoped instance : SecondCountableTopology Z2 :=
  inferInstanceAs (SecondCountableTopology Oracle)
scoped instance : IsTopologicalAddGroup Z2 where
  continuous_add := TT.continuous_zaddO
  continuous_neg := TT.continuous_znegO

def digit (b : Bool) : Z2 := Z2.of (cons b zzero)

theorem double_digit (x : Z2) (b : Bool) : x + x + digit b = Z2.of (cons b x) := by
  rw [Z2.add_of_disjoint]
  · funext i
    rw [Z2.add_self]
    cases i <;> simp [digit, cons, zzero]
  · intro i
    rw [Z2.add_self]
    cases i <;> simp [digit, cons, zzero]

/-- A residual for each stage. Index zero tests the initial value.
The following indices test the successive digits, ending at s.length. -/
def delta (X : Oracle) (s : List Bool) (i : ℕ) (r : ℕ → Z2) : Z2 :=
  match i with
  | 0 => r 0 - Z2.of X
  | j+1 => r j - r (j+1) - r (j+1) - digit (s.getD j false)

theorem continuous_delta (X : Oracle) (s : List Bool) (i : ℕ) :
    Continuous (delta X s i) := by
  cases i
  · exact (continuous_apply 0).sub continuous_const
  · rename_i i
    have h (j : ℕ) : Continuous (fun r : ℕ → Z2 => r j) := continuous_apply j
    exact (((h i).sub (h (i+1))).sub (h (i+1))).sub (continuous_const (y := digit (s.getD i false)))

theorem delta_succ_iff (X : Oracle) (s : List Bool) (r : ℕ → Z2) (i : ℕ) :
    delta X s (i+1) r = 0 ↔ r i = Z2.of (cons (s.getD i false) (r (i+1))) := by
  rw [← double_digit]
  unfold delta
  simp only [sub_eq_iff_eq_add, zero_add]
  rw [show digit (s.getD i false) + r (i+1) + r (i+1) =
    r (i+1) + r (i+1) + digit (s.getD i false) by abel]

/-- The simultaneous equations in the decoding criterion have a solution
exactly for a true prefix. No jump iteration is used to read a long prefix. -/
theorem prefix_iff_solution (X : Oracle) (s : List Bool) :
    Realizes s X ↔ ∃ r : ℕ → Z2, ∀ i ≤ s.length, delta X s i r = 0 := by
  constructor
  · intro h
    refine ⟨fun i => Z2.of (fun j => X (i+j)), ?_⟩
    intro i hi
    cases i with
    | zero =>
      simp only [delta, zero_add, sub_self]
    | succ i =>
      rw [delta_succ_iff]
      funext j
      cases j with
      | zero => simpa [cons] using (h i hi).symm
      | succ j => simp [cons, Nat.add_assoc, Nat.add_comm 1]
  · rintro ⟨r, hr⟩
    have h0 : r 0 = Z2.of X := sub_eq_zero.mp (hr 0 (Nat.zero_le _))
    have hs : ∀ i ≤ s.length, ∀ j, r i j = X (i+j) := by
      intro i
      induction i with
      | zero => simp [h0]
      | succ i ih =>
        intro hi j
        have h := ih (Nat.le_of_succ_le hi) (j+1)
        rw [(delta_succ_iff _ _ _ _).mp (hr _ hi)] at h
        simpa [cons, Nat.add_assoc, Nat.add_comm 1] using h
    intro i hi
    have h := hs i (Nat.le_of_lt hi) 0
    rw [(delta_succ_iff _ _ _ _).mp (hr (i+1) hi)] at h
    simpa [cons] using h

end ArithDegrees.Decoding
