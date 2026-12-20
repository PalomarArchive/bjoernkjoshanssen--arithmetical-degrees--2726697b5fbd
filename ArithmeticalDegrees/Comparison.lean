module

public import ArithmeticalDegrees.Rows
public import RequestProject.TT.CompareRows

/-!
# Testing candidates using a discrete label space

Adapted from RequestProject.TT.TranslatedList, CompareRows and Rigidity.
The arithmetic version varies the first entry of a row by a Cohen real.
No measurability of the automorphism or of a choice of representatives
is assumed.
-/

@[expose] public section

open Filter hiding join
open Topology
open scoped TT.Rigidity
open OAI.TuringRigidity (Oracle join)
open TT (zzero)
open TT.Rigidity (Row Rows Label Labels Space other label translate continuous_label
  continuous_other open_other mAll mImp add_zeroO hit localize move continuous_move
  switchRow switch_spec free_region descend small measurable_small select)

namespace ArithDegrees.Representation

def TestMeet (a b : Row) (d : Degree) : Prop :=
  Meet (degree (join a.1 b.1)) (degree (join a.2 b.2)) d

def replaceFirst (i : ℕ) (p : Space × Oracle) : Space :=
  (Function.update p.1.1 i (p.2, (p.1.1 i).2), p.1.2)

theorem continuous_first (i : ℕ) : Continuous (replaceFirst i) :=
  (continuous_fst.fst.update i (continuous_snd.prodMk
    ((continuous_apply i).comp continuous_fst.fst).snd)).prodMk continuous_fst.snd

theorem open_first (i : ℕ) : IsOpenMap (replaceFirst i) := by
  apply IsOpenMap.of_sections
  rintro ⟨w, t⟩
  refine ⟨fun v => (replaceFirst i (v,(w.1 i).1), (v.1 i).1),
    (((continuous_first i).comp (continuous_id.prodMk continuous_const)).prodMk
      ((continuous_apply i).comp continuous_fst).fst).continuousAt, ?_, ?_⟩
  · simp [replaceFirst]
  · intro v
    simp [replaceFirst]

theorem generic_translate (i : ℕ) :
    ∀ᶠ w in residual Space, TestMeet (w.1 i) (other w i) (degree (label i w)) := by
  let _ := borel Space
  let _ : BorelSpace Space := ⟨rfl⟩
  have h := (continuous_apply i).comp (continuous_fst (Y := Labels) (X := Rows))
  have k := (continuous_apply i).comp continuous_other
  refine generic_meet_of_variation (continuous_join.comp (h.fst.prodMk k.fst))
    (continuous_join.comp (h.snd.prodMk k.snd)) (continuous_label i)
    (fun w => ⟨le_of_add _ _, le_of_add _ _⟩) _ (continuous_first i) (open_first i)
    (fun w => ⟨(w.1 i).1, by simp [replaceFirst]⟩) ?_
  intro w t
  simp only [replaceFirst, Function.update_self, other, TT.Rigidity.translate, label]
  exact ⟨trivial, trivial, (le_join_right _ _).join_le (add_le _ _)⟩

def Same (a b : Row) : Prop := degree a.1 = degree b.1 ∧ degree a.2 = degree b.2

def Tests (p : Oracle → Oracle) (F K : Rows → Rows) (w : Space) : Prop :=
  ∀ i, TestMeet (F w.1 i) (K (other w) i) (degree (p (label i w))) ∧
    (label i w = zzero → Same (F w.1 i) (K (other w) i))

theorem mTestMeet {Ω : Type} [MeasurableSpace Ω] {a b : Ω → Row} {x : Ω → Oracle}
    (ha : Measurable a) (hb : Measurable b) (hx : Measurable x) :
    MeasurableSet {w | TestMeet (a w) (b w) (degree (x w))} :=
  mMeet (mJoin ha.fst hb.fst) (mJoin ha.snd hb.snd) hx

theorem tests_baire (p : Oracle → Oracle) {F K : Rows → Rows} (hf : Measurable F)
    (hk : Measurable K) : BaireMeasurableSet {w | Tests p F K w} := by
  let _ := borel Space
  let _ : BorelSpace Space := ⟨rfl⟩
  apply MeasurableSet.baireMeasurableSet
  unfold Tests
  apply mAll
  intro i
  have ha := (measurable_pi_apply i).comp (hf.comp (continuous_fst (Y := Labels)).measurable)
  have hb := (measurable_pi_apply i).comp (hk.comp continuous_other.measurable)
  have hp : Continuous fun w => p (label i w) :=
    (continuous_of_discreteTopology (f := fun a : Label => p a.val)).comp
      ((continuous_apply i).comp continuous_snd)
  exact (mTestMeet ha hb hp.measurable).inter
    (mImp (measurableSet_eq_fun (continuous_label i).measurable measurable_const)
      ((measurable_degree_eq ha.fst hb.fst).inter (measurable_degree_eq ha.snd hb.snd)))

theorem tests_cover {π : Degree ≃o Degree} {p : Oracle → Oracle} (hp : Induces π p)
    {F : ListCode → Rows → Rows}
    (hf : ∀ᶠ u in residual Rows, ∃ e, ∀ i, Images π (u i) (F e u i)) :
    ∀ᶠ w in residual Space, ∃ e : ListCode × ListCode, Tests p (F e.1) (F e.2) w := by
  have h₁ := (tendsto_residual_of_isOpenMap (continuous_fst (Y := Labels))
    isOpenMap_fst).eventually hf
  have h₂ := (tendsto_residual_of_isOpenMap continuous_other open_other).eventually hf
  filter_upwards [h₁, h₂, eventually_countable_forall.mpr generic_translate] with w hw hv ht
  obtain ⟨e, he⟩ := hw
  obtain ⟨d, hd⟩ := hv
  refine ⟨(e, d), fun i => ?_⟩
  obtain ⟨a, b⟩ := he i
  obtain ⟨c, f⟩ := hd i
  constructor
  · unfold TestMeet
    rw [map_join a c, map_join b f, hp]
    exact (ht i).map π
  · intro hz
    have eq : other w i = w.1 i := by simp only [other, hz, TT.Rigidity.translate, add_zeroO]
    rw [eq] at c f
    exact ⟨a.trans c.symm, b.trans f.symm⟩

/-- Choose one pair of candidates on a nonempty open rectangle. -/
theorem fixed_tests {π : Degree ≃o Degree} {g : Family} (h : Covers π g)
    {p : Oracle → Oracle} (hp : Induces π p) :
    ∃ F K : Rows → Rows, Measurable F ∧ ∃ O : Set Rows, ∃ P : Set Labels,
      IsOpen O ∧ O.Nonempty ∧ IsOpen P ∧ P.Nonempty ∧
      ∀ᶠ w in residual Space, w ∈ O ×ˢ P → Tests p F K w := by
  obtain ⟨F, hm, hf⟩ := generic_list h
  let S := fun e : ListCode × ListCode => {w | Tests p (F e.1) (F e.2) w}
  have hn : ∃ e, ¬ ∀ᶠ w in residual Space, w ∈ Set.univ → w ∉ S e := by
    by_contra hn
    have hall := not_exists_not.mp hn
    obtain ⟨w, _, ⟨e, he⟩, ha⟩ := hit ((tests_cover hp hf).and
      (eventually_countable_forall.mpr hall)) isOpen_univ Set.univ_nonempty
    exact ha e (Set.mem_univ _) he
  obtain ⟨e, he⟩ := hn
  obtain ⟨U, ho, ⟨⟨u, s⟩, hus⟩, _, hg⟩ :=
    localize (tests_baire p (hm e.1) (hm e.2)) isOpen_univ he
  obtain ⟨O, P, hO, hP, hu, hs, sub⟩ := isOpen_prod_iff.mp ho u s hus
  exact ⟨_, _, hm e.1, O, P, hO, ⟨u, hu⟩, hP, ⟨s, hs⟩, hg.mono fun _ hw hmem => hw (sub hmem)⟩


def compares (F : Rows → Rows) (j : ℕ) (X : Oracle) (u : Rows) (Y : Oracle) : Prop :=
  TestMeet (F u j) (F (move j X u) j) (degree Y)

theorem mCompares {Ω : Type} [MeasurableSpace Ω] {F : Rows → Rows} (hf : Measurable F)
    (j : ℕ) {x y : Ω → Oracle} {u : Ω → Rows}
    (hx : Measurable x) (hu : Measurable u) (hy : Measurable y) :
    MeasurableSet {w | compares F j (x w) (u w) (y w)} := by
  have h : Measurable fun w => move j (x w) (u w) := by
    simpa only [Function.comp_def] using (continuous_move j).measurable.comp (hx.prodMk hu)
  exact mTestMeet (a := fun w => F (u w) j) (b := fun w => F (move j (x w) (u w)) j)
    ((measurable_pi_apply j).comp (hf.comp hu))
    ((measurable_pi_apply j).comp (hf.comp h)) hy

theorem compare_at {p : Oracle → Oracle} {F K : Rows → Rows} {w : Space}
    {X : Oracle} {j : ℕ} (hx : w.2 j = ⟨X⟩)
    (h : Tests p F K w) (h' : Tests p F K (switchRow j X w)) :
    compares F j X w.1 (p X) := by
  obtain ⟨hz, he⟩ := switch_spec hx
  have h₁ := (h j).1
  have h₂ := (h' j).2 hz
  rw [he] at h₂
  have hl : label j w = X := congrArg Label.val hx
  rw [hl] at h₁
  unfold compares TestMeet
  have eq : (switchRow j X w).1 = move j X w.1 := rfl
  rw [eq] at h₂
  have j₁ := map_join (π := OrderIso.refl Degree)
    (A := (F w.1 j).1) (A' := (F w.1 j).1) rfl h₂.1
  have j₂ := map_join (π := OrderIso.refl Degree)
    (A := (F w.1 j).2) (A' := (F w.1 j).2) rfl h₂.2
  rw [j₁, j₂]
  exact h₁

/-- A fixed Borel map, row and open set work for **every** X. The exceptional
meager set of lists may depend on X. -/
theorem compare_all {π : Degree ≃o Degree} {g : Family} (h : Covers π g)
    {p : Oracle → Oracle} (hp : Induces π p) :
    ∃ F : Rows → Rows, Measurable F ∧ ∃ j, ∃ V : Set Rows, IsOpen V ∧ V.Nonempty ∧
      ∀ X, ∀ᶠ u in residual Rows, u ∈ V → compares F j X u (p X) := by
  obtain ⟨F, K, hf, O, P, ho, ho', hp₁, hp₂, ht⟩ := fixed_tests h hp
  obtain ⟨V, hv, hv', vo, m, hm⟩ := free_region ho ho'
  obtain ⟨Q, hq, ⟨s, hs⟩, qp, n, hn⟩ := free_region hp₁ hp₂
  let j := max m n
  refine ⟨F, hf, j, V, hv, hv', fun X => ?_⟩
  let R : Set Labels := Q ∩ {t | t j = ⟨X⟩}
  have hr : IsOpen R := hq.inter
    ((isOpen_discrete ({Label.mk X} : Set Label)).preimage (continuous_apply (A := fun _ : ℕ => Label) j))
  have hr' : R.Nonempty := ⟨_, hn j (le_max_right _ _) s hs ⟨X⟩, Function.update_self _ _ _⟩
  refine descend hv hr hr' (s := {u | compares F j X u (p X)})
    (mCompares hf j measurable_const measurable_id measurable_const) ?_
  have hs' := (tendsto_residual_of_isOpenMap (switchRow j X).continuous
    (switchRow j X).isOpenMap).eventually ht
  filter_upwards [ht, hs'] with w hw hw' hmem
  have hvw := hmem.1
  obtain ⟨hqw, hx⟩ := hmem.2
  exact compare_at hx (hw ⟨vo hvw, qp hqw⟩) (hw'
    ⟨vo (hm j (le_max_left _ _) w.1 hvw _), qp (hn j (le_max_right _ _) w.2 hqw _)⟩)


/-- A candidate has the right degree exactly when its comparison test
succeeds on a nonmeager set of lists in V. -/
theorem comparison_iff {F : Rows → Rows} {j : ℕ} {V : Set Rows}
    (ho : IsOpen V) (hne : V.Nonempty) {X Z : Oracle}
    (h : ∀ᶠ u in residual Rows, u ∈ V → compares F j X u Z) (Y : Oracle) :
    degree Y = degree Z ↔ ¬ ∀ᶠ u in residual Rows, u ∈ V → ¬ compares F j X u Y := by
  constructor
  · intro he hn
    obtain ⟨u, hu, h₁, h₂⟩ := hit (h.and hn) ho hne
    apply h₂ hu
    unfold compares
    rw [he]
    exact h₁ hu
  · intro hn
    by_contra he
    apply hn
    filter_upwards [h] with u hu hv hy
    exact he (Meet.unique hy (hu hv))

theorem measurable_correct {π : Degree ≃o Degree} {g : Family} (h : Covers π g)
    {f : Oracle → Oracle} (hf : Measurable f) :
    MeasurableSet {X | degree (f X) = π (degree X)} := by
  choose p hp using fun X => degree_surjective (π (degree X))
  obtain ⟨F, hF, j, V, ho, hne, good⟩ := compare_all h (p := p) hp
  let S : Set (Oracle × Rows) := {z | compares F j z.1 z.2 (f z.1)}
  have hs : MeasurableSet S := mCompares hF j measurable_fst measurable_snd
    (hf.comp measurable_fst)
  have eq : {X | degree (f X) = π (degree X)} = (small S V)ᶜ := by
    ext X
    change degree (f X) = π (degree X) ↔ _
    rw [← hp X]
    exact comparison_iff ho hne (good X) (f X)
  rw [eq]
  exact (measurable_small hs V ho).compl

theorem Covers.inducedByBorel {π : Degree ≃o Degree} {g : Family}
    (h : Covers π g) : InducedByBorel π := by
  obtain ⟨f, hf, hsel⟩ := select g (fun X Y => degree Y = π (degree X))
    h.measurable (fun e => measurable_correct h (h.measurable e))
  exact ⟨f, hf, fun X => hsel X (h.guess_image X)⟩


end ArithDegrees.Representation
