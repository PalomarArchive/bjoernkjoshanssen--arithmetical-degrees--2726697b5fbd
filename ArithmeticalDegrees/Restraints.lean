module

public import ArithmeticalDegrees.ClosedChoice

/-!
# Finite restraints and a filter of generic colorings

The i-th possible mark tests the cylinder coded by the left projection of i.
The right projection supplies the color and allows arbitrarily late copies
of the same test. A real S selects the active marks. Conditions determine
closed, nonempty sets of such reals.
-/

@[expose] public section

open Filter
open OAI.TuringRigidity (Oracle)
open OAI.TuringRigidity.UniformArithmetic (left right)
open OAI.TuringRigidity.FiniteShuffle
open OAI.TuringRigidity.ShuffleRequirements
open OAI.TuringRigidity.ArithmeticPrefixForcing (realizes_common)
open OAI.TuringRigidity.EncodedForcing (word)

namespace ArithDegrees.Forcing

abbrev Stem := List Bool

def OnPath (i : ℕ) (Z : Oracle) := Realizes (word (left i)) Z
def color (i : ℕ) : Bool := (right i).bodd

def Side (W : Oracle) (F : Set Oracle) : Prop :=
  F.Finite ∧ ∀ Z ∈ F, Z ≤ₐ W

theorem side_empty (W) : Side W ∅ := ⟨Set.finite_empty,by simp⟩

theorem Side.union {W F E} (h : Side W F) (k : Side W E) : Side W (F ∪ E) :=
  ⟨h.1.union k.1, fun Z he => he.elim (h.2 Z) (k.2 Z)⟩

def N (s : Stem) (F : Set Oracle) : Set Oracle :=
  {S | Realizes s S ∧ ∀ i ≥ s.length, S i = true → ∀ Z ∈ F, ¬ OnPath i Z}

def Free (s t : Stem) (F : Set Oracle) : Prop :=
  ∀ i ≥ s.length, i < t.length → t.getD i false = true → ∀ Z ∈ F, ¬ OnPath i Z

theorem nonempty_N (s F) : (N s F).Nonempty := by
  refine ⟨_,realizes_default s,fun i hi ht => ?_⟩
  simp [List.getD,List.getElem?_eq_none hi] at ht

theorem closed_N (s F) : IsClosed (N s F) := by
  have he : N s F = {S | Realizes s S} ∩
      ⋂ i : ℕ, {S : Oracle | s.length ≤ i → S i = true → ∀ Z ∈ F, ¬ OnPath i Z} := by
    ext
    simp only [N, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [he]
  refine (clopen_realizes s).isClosed.inter (isClosed_iInter fun i => ?_)
  have h : Continuous (fun S : Oracle => S i) := continuous_apply i
  exact (isClosed_discrete {b : Bool | s.length ≤ i → b = true → ∀ Z ∈ F, ¬ OnPath i Z}).preimage
    h

variable {W S : Oracle} {s t : Stem} {F E : Set Oracle}

theorem free_of_mem (h : S ∈ N s F) (ht : Realizes t S) : Free s t F :=
  fun i hi hl hb => h.2 i hi ((ht i hl).symm.trans hb)

theorem refine_N (hst : s <+: t) (hf : Free s t F) (he : F ⊆ E) :
    N t E ⊆ N s F := by
  intro X hx
  refine ⟨realizes_mono hst hx.1, fun i hi hb Z hz => ?_⟩
  by_cases hl : i < t.length
  · exact hf i hi hl ((hx.1 i hl).trans hb) Z hz
  · exact hx.2 i (le_of_not_gt hl) hb Z (he hz)

theorem side_mono (h : F ⊆ E) (s : Stem) : N s E ⊆ N s F :=
  fun _ hx => ⟨hx.1,fun i hi hb Z hz => hx.2 i hi hb Z (h hz)⟩

theorem common_N (h : S ∈ N s F) (k : S ∈ N t E) :
    ∃ u, s <+: u ∧ Free s u F ∧ S ∈ N u (F ∪ E) ∧
      N u (F ∪ E) ⊆ N s F ∧ N u (F ∪ E) ⊆ N t E := by
  obtain ⟨u,hs,ht,hu⟩ := realizes_common h.1 k.1
  refine ⟨u,hs,free_of_mem h hu,⟨hu,?_⟩,refine_N hs (free_of_mem h hu) Set.subset_union_left,
    refine_N ht (free_of_mem k hu) Set.subset_union_right⟩
  intro i hi hb Z hz
  exact hz.elim (h.2 i (hs.length_le.trans hi) hb Z) (k.2 i (ht.length_le.trans hi) hb Z)

def Basic (W : Oracle) (A : Set Oracle) : Prop :=
  ∃ s F, Side W F ∧ A = N s F

def Task (W : Oracle) (D : Set Oracle) : Prop :=
  ∀ s F, Side W F → ∃ t E, Side W E ∧ N t E ⊆ N s F ∧ N t E ⊆ D

abbrev generic (W : Oracle) : Filter Oracle := countableGenerate {D | Task W D}

theorem Task.eventually {D : Set Oracle} (h : Task W D) : D ∈ generic W :=
  mem_countableGenerate_iff.mpr ⟨{D}, Set.singleton_subset_iff.mpr h,
    Set.countable_singleton _, by simp⟩

theorem basic_props {A : Set Oracle} (h : Basic W A) : A.Nonempty ∧ IsClosed A := by
  obtain ⟨s,F,_,rfl⟩ := h
  exact ⟨nonempty_N s F,closed_N s F⟩

theorem generic_meets {P : Oracle → Prop} (h : ∀ᶠ S in generic W, P S) (hs : Side W F) (s : Stem) :
    ∃ S ∈ N s F, P S := by
  obtain ⟨T,hT,hc,ht⟩ := mem_countableGenerate_iff.mp h
  obtain ⟨V,he⟩ := (hc.insert Set.univ).exists_eq_range (Set.insert_nonempty _ _)
  have hv (n) : Task W (V n) := by
    have h : V n ∈ insert Set.univ T := he.symm ▸ Set.mem_range_self n
    rcases h with h | h
    · rw [show V n = Set.univ from h]
      exact fun s F hF => ⟨s,F,hF,Set.Subset.rfl,Set.subset_univ _⟩
    · exact hT h
  let B := {A : Set Oracle // Basic W A}
  have step (n : ℕ) (A : B) : ∃ A' : B, A'.val ⊆ A.val ∧ A'.val ⊆ V n := by
    obtain ⟨t,E,hE,he⟩ := A.property
    obtain ⟨u,G,hG,h₁,h₂⟩ := hv n t E hE
    exact ⟨⟨N u G,u,G,hG,rfl⟩, he.symm ▸ h₁,h₂⟩
  choose f hf using step
  let A : ℕ → B := Nat.rec ⟨N s F,s,F,hs,rfl⟩ f
  have ha n := basic_props (A n).property
  obtain ⟨S,hS⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => (A n).val) (fun i => (hf i (A i)).1) (fun i => (ha i).1)
    (ha 0).2.isCompact (fun i => (ha i).2)
  refine ⟨S,Set.mem_iInter.mp hS 0,ht (Set.mem_sInter.mpr ?_)⟩
  intro U hU
  obtain ⟨i,rfl⟩ := (show U ∈ Set.range V by rw [← he]; exact Set.mem_insert_of_mem _ hU)
  exact (hf i (A i)).2 (Set.mem_iInter.mp hS (i+1))

theorem exists_generic {P : Oracle → Prop} (h : ∀ᶠ S in generic W, P S) : ∃ S, P S := by
  obtain ⟨S,_,hs⟩ := generic_meets h (side_empty W) []
  exact ⟨S,hs⟩

end ArithDegrees.Forcing
