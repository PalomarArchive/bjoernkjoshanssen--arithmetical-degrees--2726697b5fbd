module

public import ArithmeticalDegrees.Digits
public import ArithmeticalDegrees.Sparse

/-!
# Compactness in the decoding criterion

The tests need have no continuity or uniform modulus. Each must accept
a neighbourhood of zero, and together they must reject a neighbourhood
of every other point.
-/

@[expose] public section

open Filter Topology
open TT (Z2)
open OAI.TuringRigidity (Oracle)
open OAI.TuringRigidity.ShuffleRequirements (Realizes)
open TT.Rigidity (col pack col_pack hit)

namespace ArithDegrees.Decoding

structure DetectsZero (P : ℕ → Z2 → Prop) : Prop where
  accepts : ∀ j, ∀ᶠ z in 𝓝 (0 : Z2), P j z
  rejects : ∀ z : Z2, z ≠ 0 → ∃ j, ∀ᶠ t in 𝓝 z, ¬ P j t

def Passes (X : Oracle) (s : List Bool) (P : ℕ → Z2 → Prop) (m : ℕ) (r : ℕ → Z2) : Prop :=
  ∀ i ≤ s.length, ∀ j < m, P j (delta X s i r)

theorem accepts_solution {P : ℕ → Z2 → Prop} (hp : DetectsZero P)
    {X : Oracle} {s : List Bool} {r : ℕ → Z2}
    (h : ∀ i ≤ s.length, delta X s i r = 0) (m : ℕ) :
    ∀ᶠ v in 𝓝 r, Passes X s P m v := by
  simp only [Passes, ← Finset.mem_range_succ_iff, ← Finset.mem_range]
  refine (eventually_all_finset _).mpr fun i hi => (eventually_all_finset _).mpr fun j _ => ?_
  have ht := (continuous_delta X s i).tendsto r
  rw [h i (Finset.mem_range_succ_iff.mp hi)] at ht
  exact ht.eventually (hp.accepts j)

/-- A wrong prefix fails at a single finite test bound for all tuples. -/
theorem rejects_nonsolution {P : ℕ → Z2 → Prop} (hp : DetectsZero P)
    {X : Oracle} {s : List Bool} (h : ¬ Realizes s X) :
    ∃ m, ∀ r, ¬ Passes X s P m r := by
  let V := fun j => interior {r | ∃ i ≤ s.length, ¬ P j (delta X s i r)}
  have cov : Set.univ ⊆ ⋃ j, V j := by
    intro r _
    have hn : ¬ ∀ i ≤ s.length, delta X s i r = 0 :=
      fun hr => h ((prefix_iff_solution X s).mpr ⟨r, hr⟩)
    push Not at hn
    obtain ⟨i, hi, hd⟩ := hn
    obtain ⟨j,hj⟩ := hp.rejects _ hd
    apply Set.mem_iUnion.mpr
    refine ⟨j, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [((continuous_delta X s i).tendsto r).eventually hj] with v hv
    exact ⟨i, hi, hv⟩
  obtain ⟨T, ht⟩ := isCompact_univ.elim_finite_subcover V (fun _ => isOpen_interior) cov
  refine ⟨T.sup id + 1, fun r hr => ?_⟩
  obtain ⟨j, hj, h'⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ r))
  obtain ⟨i, hi, hf⟩ := interior_subset h'
  exact hf (hr i hi j (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)))

/-- Abstract form of the criterion. Every open neighbourhood of a solution
must be seen on a nonmeager set of samples. -/
theorem prefix_criterion {P : ℕ → Z2 → Prop} (hp : DetectsZero P)
    {sample : Oracle → ℕ → Z2}
    (hs : ∀ V, IsOpen V → V.Nonempty → ¬ ∀ᶠ u in residual Oracle, sample u ∉ V)
    (X : Oracle) (s : List Bool) :
    Realizes s X ↔ ∀ m, ¬ ∀ᶠ u in residual Oracle, ¬ Passes X s P m (sample u) := by
  constructor
  · intro h m
    obtain ⟨r, hr⟩ := (prefix_iff_solution X s).mp h
    have ht := accepts_solution hp hr m
    obtain ⟨V, hv, ho, hm⟩ := mem_nhds_iff.mp ht
    exact fun he => hs V ho ⟨r,hm⟩ (he.mono fun _ h' hv' => h' (hv hv'))
  · intro h
    by_contra hn
    obtain ⟨m, hm⟩ := rejects_nonsolution hp hn
    exact h m (Eventually.of_forall fun _ => hm _)

def columnsHomeo : Sparse.Columns ≃ₜ Oracle where
  toFun := pack
  invFun x i := col i x
  left_inv f := funext fun i => col_pack i f
  right_inv x := by funext n; simp [pack, col]
  continuous_toFun := Sparse.continuous_pack
  continuous_invFun := continuous_pi fun i => (TT.Rigidity.col_functional i).continuous

/-- Packing samples into one oracle does not restrict the number of
coordinates available to the prefix test. -/
theorem sample_dense {w : Oracle → Z2} {D : Set Oracle}
    (hd : D ∈ residual Oracle) (hw : ContinuousOn w D) (hr : Dense (w '' D)) :
    ∀ V : Set (ℕ → Z2), IsOpen V → V.Nonempty →
      ¬ ∀ᶠ u in residual Oracle, (fun i => w (col i u)) ∉ V := by
  rintro V ho ⟨r,hr'⟩ hn
  obtain ⟨I, t, ht, hsub⟩ := isOpen_pi_iff.mp ho r hr'
  have hex : ∀ i ∈ I, ∃ U : Set Oracle, IsOpen U ∧ U.Nonempty ∧
      ∀ y ∈ U, y ∈ D → w y ∈ t i := by
    intro i hi
    obtain ⟨_, hy, x, hx, rfl⟩ :=
      hr.inter_open_nonempty _ (ht i hi).1 ⟨_, (ht i hi).2⟩
    have h := hw x hx ((ht i hi).1.mem_nhds hy)
    obtain ⟨U, hu, hxu, hs⟩ := mem_nhdsWithin.mp h
    exact ⟨U, hu, ⟨x,hxu⟩, fun _ hy hd' => hs ⟨hy,hd'⟩⟩
  choose! U hu hne hU using hex
  have hd' : ∀ᶠ a in residual Sparse.Columns, ∀ i, a i ∈ D :=
    eventually_countable_forall.mpr fun i =>
      tendsto_residual_of_isOpenMap (continuous_apply i) (isOpenMap_eval i) hd
  have hn' := (tendsto_residual_of_isOpenMap columnsHomeo.continuous
    columnsHomeo.isOpenMap).eventually hn
  obtain ⟨a, ha, had, hbad⟩ := hit (hd'.and hn') (isOpen_set_pi I.finite_toSet hu)
    (Set.pi_nonempty_iff.mpr (fun i => by
      by_cases hi : i ∈ I
      · exact ⟨_, fun _ => (hne i hi).choose_spec⟩
      · exact ⟨TT.zzero, fun h => (hi h).elim⟩))
  apply hbad
  apply hsub
  intro i hi
  change w (col i (pack a)) ∈ t i
  rw [col_pack]
  exact hU i hi _ (ha i hi) (had i)

end ArithDegrees.Decoding
