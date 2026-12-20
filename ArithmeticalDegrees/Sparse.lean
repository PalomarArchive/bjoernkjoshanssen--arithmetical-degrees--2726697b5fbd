module

public import ArithmeticalDegrees.Meet

/-!
# Coding all subfamilies by sparse columns

Choose two arrays C and D generically, so that each finite replacement of
columns of D by columns of C avoids all omitted columns of C. For infinitely
many replacements, restrict to one sparse set of positions. At each step a
large enough gap protects all earlier open requirements for *every* finite
choice so far. This replaces the search through reservoir columns in `5.
-/

@[expose] public section

open Filter hiding join
open Topology
open OAI.TuringRigidity (Oracle)
open TT.Rigidity (pack col_red hit)

namespace ArithDegrees.Sparse

abbrev Columns := ℕ → Oracle

scoped instance : BorelSpace Columns := Pi.borelSpace (X := fun _ : ℕ => Oracle)

theorem continuous_pack : Continuous pack :=
  continuous_pi fun _ => (continuous_apply _).comp (continuous_apply _)

/-- A dense Gδ set consisting only of pairs (U,X) with X outside
the arithmetical lower cone of the packed columns of U. -/
theorem avoidance_opens :
    ∃ O : ℕ → Set (Columns × Oracle), (∀ n, IsOpen (O n)) ∧ (∀ n, Dense (O n)) ∧
      ∀ U X, (∀ n, (U,X) ∈ O n) → ¬ X ≤ₐ pack U := by
  have hm : MeasurableSet {p : Columns × Oracle | p.2 ≤ₐ pack p.1} :=
    measurable_le measurable_snd (continuous_pack.measurable.comp measurable_fst)
  have h : ∀ᶠ p in residual (Columns × Oracle), ¬ p.2 ≤ₐ pack p.1 := by
    refine residual_of_sections (P := fun U X => ¬ X ≤ₐ pack U)
      hm.compl.baireMeasurableSet (Eventually.of_forall fun U => ?_)
    filter_upwards [TT.diff_countable_mem_residual univ_mem (countable_lower (pack U))]
      with X hx
    exact hx.2
  obtain ⟨S, ho, hd, hc, hs⟩ := mem_residual_iff.mp h
  obtain ⟨O, he⟩ := (hc.insert Set.univ).exists_eq_range (Set.insert_nonempty _ _)
  have ho' (n) : O n = Set.univ ∨ O n ∈ S :=
    show O n ∈ insert Set.univ S from he.symm ▸ Set.mem_range_self n
  refine ⟨O, fun n => (ho' n).elim (fun e => e.symm ▸ isOpen_univ) (ho _),
    fun n => (ho' n).elim (fun e => e.symm ▸ dense_univ) (hd _), ?_⟩
  intro U X hux
  apply hs (a := (U,X))
  apply Set.mem_sInter.mpr
  intro V hv
  obtain ⟨n, rfl⟩ := (show V ∈ Set.range O by rw [← he]; exact Set.mem_insert_of_mem _ hv)
  exact hux n

def pick (S : Finset ℕ) (a : Columns × Columns) : Columns :=
  fun j => if j ∈ S then a.1 j else a.2 j

def project (S : Finset ℕ) (i : ℕ) (a : Columns × Columns) : Columns × Oracle :=
  (pick S a, a.1 i)

theorem continuous_project (S : Finset ℕ) (i : ℕ) : Continuous (project S i) := by
  refine Continuous.prodMk (continuous_pi fun j => ?_) ((continuous_apply i).comp continuous_fst)
  by_cases hj : j ∈ S
  · simp only [pick, hj, ite_true]
    exact (continuous_apply j).comp continuous_fst
  · simp only [pick, hj, ite_false]
    exact (continuous_apply j).comp continuous_snd

theorem open_project (S : Finset ℕ) (i : ℕ) (hi : i ∉ S) : IsOpenMap (project S i) := by
  apply IsOpenMap.of_sections
  intro a
  let s : Columns × Oracle → Columns × Columns := fun p =>
    (fun j => if j = i then p.2 else if j ∈ S then p.1 j else a.1 j,
     fun j => if j ∈ S then a.2 j else p.1 j)
  refine ⟨s, Continuous.continuousAt ?_, ?_, ?_⟩
  · apply Continuous.prodMk
    · apply continuous_pi
      intro j
      by_cases hj : j = i
      · simp only [hj, ite_true]
        exact continuous_snd
      · simp only [hj, ite_false]
        by_cases h : j ∈ S
        · simp only [h, ite_true]
          exact (continuous_apply j).comp continuous_fst
        · simp only [h, ite_false]
          exact continuous_const
    · apply continuous_pi
      intro j
      by_cases hj : j ∈ S
      · simp only [hj, ite_true]
        exact continuous_const
      · simp only [hj, ite_false]
        exact (continuous_apply j).comp continuous_fst
  · apply Prod.ext <;> funext j
    · by_cases hj : j = i
      · simp [s, project, hj]
      · by_cases h : j ∈ S <;> simp [s, project, pick, hj, h]
    · by_cases h : j ∈ S <;> simp [s, project, pick, h]
  · intro p
    refine Prod.ext ?_ (by simp [project, s])
    funext j
    by_cases hj : j = i
    · simp [project, pick, s, hj, hi]
    · by_cases h : j ∈ S <;> simp [project, pick, s, hj, h]

theorem finite_choices {O : ℕ → Set (Columns × Oracle)}
    (ho : ∀ n, IsOpen (O n)) (hd : ∀ n, Dense (O n)) :
    ∃ a : Columns × Columns, ∀ (S : Finset ℕ) i n, i ∉ S → project S i a ∈ O n := by
  have h : ∀ᶠ a in residual (Columns × Columns),
      ∀ (S : Finset ℕ) i n, i ∉ S → project S i a ∈ O n := by
    refine eventually_countable_forall.mpr fun S => eventually_countable_forall.mpr fun i =>
      eventually_countable_forall.mpr fun n => ?_
    by_cases hi : i ∈ S
    · exact Eventually.of_forall fun _ h => (h hi).elim
    have hp := tendsto_residual_of_isOpenMap (continuous_project S i) (open_project S i hi)
    filter_upwards [hp (residual_of_dense_open (ho n) (hd n))] with a ha _
    exact ha
  obtain ⟨a, _, ha⟩ := hit h isOpen_univ Set.univ_nonempty
  exact ⟨a, ha⟩

/-- A neighbourhood of an array can be forced by fixing a finite
initial segment of its columns, without restricting the tail. -/
theorem protect {V : Set (Columns × Oracle)} (hv : IsOpen V)
    {U : Columns} {X : Oracle} (h : (U, X) ∈ V) :
    ∀ᶠ m in atTop, ∀ W : Columns, (∀ j < m, W j = U j) → (W, X) ∈ V := by
  have hs : IsOpen {W : Columns | (W, X) ∈ V} :=
    hv.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨I, t, ht, hsub⟩ := isOpen_pi_iff.mp hs U h
  filter_upwards [eventually_gt_atTop (I.sup id)] with m hm W hw
  apply hsub
  intro j hj
  have hj' : j < m := lt_of_le_of_lt (Finset.le_sup (f := id) hj) hm
  rw [hw j hj']
  exact (ht j hj).2

def Protects (O : ℕ → Set (Columns × Oracle)) (a : Columns × Columns) (k m : ℕ) : Prop :=
  ∀ S ∈ (Finset.range k).powerset, ∀ i ∈ Finset.range k, ∀ n ∈ Finset.range k, i ∉ S →
    ∀ W : Columns, (∀ j < m, W j = pick S a j) → (W, a.1 i) ∈ O n

theorem exists_gaps {O : ℕ → Set (Columns × Oracle)} (ho : ∀ n, IsOpen (O n))
    {a : Columns × Columns} (ha : ∀ S i n, i ∉ S → project S i a ∈ O n) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ r, Protects O a (p r + 1) (p (r+1)) := by
  have h (k : ℕ) : ∀ᶠ m in atTop, Protects O a k m := by
    unfold Protects
    refine (eventually_all_finset _).mpr fun S _ => (eventually_all_finset _).mpr fun i _ =>
      (eventually_all_finset _).mpr fun n _ => ?_
    by_cases hi : i ∈ S
    · exact Eventually.of_forall fun _ h => (h hi).elim
    exact (protect (ho n) (ha S i n hi)).mono fun _ hp _ => hp
  choose f hf using fun k => ((eventually_ge_atTop k).and (h k)).exists
  let p : ℕ → ℕ := Nat.rec 0 fun _ x => f (x + 1)
  exact ⟨p, strictMono_nat_of_lt_succ (fun r => (hf (p r + 1)).1), fun r => (hf (p r + 1)).2⟩

def Chosen (p : ℕ → ℕ) (Y : Oracle) (j : ℕ) : Prop := ∃ i, p i = j ∧ Y i = true

noncomputable def sparse (a : Columns × Columns) (p : ℕ → ℕ) (Y : Oracle) : Columns := by
  classical
  exact fun j => if Chosen p Y j then a.1 j else a.2 j

theorem continuous_sparse (a : Columns × Columns) {p : ℕ → ℕ} (hp : StrictMono p) :
    Continuous (sparse a p) := by
  classical
  apply continuous_pi
  intro j
  by_cases hj : j ∈ Set.range p
  · obtain ⟨i,rfl⟩ := hj
    have he (Y : Oracle) : Chosen p Y (p i) ↔ Y i = true := by
      simp [Chosen, hp.injective.eq_iff]
    simp only [sparse, he]
    exact (continuous_of_discreteTopology (f := fun b : Bool =>
      if b then a.1 (p i) else a.2 (p i))).comp (continuous_apply i)
  · have he (Y : Oracle) : ¬ Chosen p Y j := fun ⟨i,h,_⟩ => hj ⟨i,h⟩
    simp only [sparse, he, ite_false]
    exact continuous_const

theorem omitted {O : ℕ → Set (Columns × Oracle)} {a : Columns × Columns} {p : ℕ → ℕ}
    (hp : StrictMono p) (hg : ∀ r, Protects O a (p r + 1) (p (r+1)))
    {Y : Oracle} {i : ℕ} (hi : ¬ Chosen p Y i) (n : ℕ) :
    (sparse a p Y, a.1 i) ∈ O n := by
  classical
  let r := max i n
  let S := (Finset.range (p r + 1)).filter (Chosen p Y)
  have h : r ≤ p r := hp.id_le r
  have hir : i ≤ r := le_max_left _ _
  have hnr : n ≤ r := le_max_right _ _
  refine hg r S (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
    i (Finset.mem_range.mpr (Nat.lt_succ_of_le (hir.trans h)))
    n (Finset.mem_range.mpr (Nat.lt_succ_of_le (hnr.trans h)))
    (fun h' => hi (Finset.mem_filter.mp h').2) _ ?_
  intro j hj
  have he : j ∈ S ↔ Chosen p Y j := by
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨And.right, fun h' => ⟨?_, h'⟩⟩
    obtain ⟨l, rfl, _⟩ := h'
    have hl : l < r + 1 := hp.lt_iff_lt.mp hj
    exact Nat.lt_succ_of_le (hp.monotone (Nat.le_of_lt_succ hl))
  simp only [pick, sparse, he]

/-- One continuous map codes arbitrary reals by their exact pattern of
arithmetical lower bounds in a fixed sequence. -/
theorem continuous_pattern :
    ∃ (C : ℕ → Oracle) (V : Oracle → Oracle), Continuous V ∧
      ∀ Y i, C i ≤ₐ V Y ↔ Y i = true := by
  obtain ⟨O, ho, hd, hav⟩ := avoidance_opens
  obtain ⟨a, ha⟩ := finite_choices ho hd
  obtain ⟨p, hp, hg⟩ := exists_gaps ho ha
  refine ⟨fun i => a.1 (p i), fun Y => pack (sparse a p Y),
    continuous_pack.comp (continuous_sparse a hp), fun Y i => ?_⟩
  have he : Chosen p Y (p i) ↔ Y i = true := by simp [Chosen, hp.injective.eq_iff]
  constructor
  · intro h
    by_contra h'
    exact hav _ _ (omitted hp hg (he.not.mpr h')) h
  · intro h
    have h' := of_turing (col_red (p i) (sparse a p Y)).reduces
    rwa [show sparse a p Y (p i) = a.1 (p i) by simp [sparse, he, h]] at h'

end ArithDegrees.Sparse
