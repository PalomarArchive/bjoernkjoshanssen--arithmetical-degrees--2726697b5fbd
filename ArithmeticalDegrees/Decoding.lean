module

public import ArithmeticalDegrees.Readout

/-!
# Decoding by translations

The step reader is required to work on a generic **triple**, with the same
third argument subtracted twice. No residual set is restricted to its diagonal.
-/

@[expose] public section

open Filter hiding join
open TT (Z2)
open OAI.TuringRigidity (Oracle join)
open OAI.TuringRigidity.ShuffleRequirements (Realizes)
open OAI.TuringRigidity.EncodedForcing (word)
open TT.Rigidity (col)

namespace ArithDegrees.Decoding

structure Evaluates (f : Readers) (M X : Oracle) (a : Z2 → Oracle) (w : Oracle → Z2) : Prop where
  base : ∀ᶠ t in residual Oracle, f.A (join M t) = a (w t)
  initial : ∀ᶠ p in residual (Oracle × Oracle),
    f.start (join M (join p.1 p.2)) = a (w p.1 + w p.2 - Z2.of X)
  next : ∀ d, ∀ᶠ p in residual (Oracle × Oracle × Oracle),
    f.step d (join M (join p.1 (join p.2.1 p.2.2))) =
      a (w p.1 + w p.2.1 - w p.2.2 - w p.2.2 - digit d)

theorem open_two (i : ℕ) :
    IsOpenMap (fun u : Sparse.Columns => (u i, u (i+1))) := by
  apply IsOpenMap.of_sections
  intro u
  refine ⟨fun p : Oracle × Oracle =>
      Function.update (Function.update u i p.1) (i+1) p.2,
    ((continuous_const.update i continuous_fst).update (i+1) continuous_snd).continuousAt, ?_, ?_⟩
  · simp
  · intro p
    simp

theorem residual_pair {Y : Type} [TopologicalSpace Y] {P : Oracle → Y → Prop}
    {f : Oracle → Y} (hc : Continuous f) (ho : IsOpenMap f)
    (h : ∀ᶠ p in residual (Oracle × Y), P p.1 p.2) :
    ∀ᶠ u in residual Oracle, ∀ᶠ t in residual Oracle, P t (f u) := by
  let e := Homeomorph.prodComm Oracle Oracle
  have hm := tendsto_residual_of_isOpenMap ((Homeomorph.refl Oracle).continuous.prodMap hc)
    ((Homeomorph.refl Oracle).isOpenMap.prodMap ho)
  exact residual_sections ((tendsto_residual_of_isOpenMap e.continuous e.isOpenMap).eventually
    (hm.eventually h))

def sample (w : Oracle → Z2) (u : Oracle) : ℕ → Z2 := fun i => w (col i u)

variable {f : Readers} {M X : Oracle} {a : Z2 → Oracle} {w : Oracle → Z2}

theorem Evaluates.value (h : Evaluates f M X a w) (s : List Bool) (i : ℕ) :
    ∀ᶠ u in residual Oracle, ∀ᶠ t in residual Oracle,
      f.value M t u s i = a (w t + delta X s i (sample w u)) := by
  cases i with
  | zero =>
    have hg := residual_pair (P := fun t v => f.start (join M (join t v)) =
        a (w t + w v - Z2.of X)) (f := col 0)
      (TT.Rigidity.col_functional 0).continuous
      ((isOpenMap_eval 0).comp columnsHomeo.symm.isOpenMap) h.initial
    simpa only [Readers.value, ite_true, delta, sample, ← add_sub_assoc] using hg
  | succ i =>
    let g : Oracle → Oracle × Oracle := fun u => (col i u, col (i+1) u)
    have hc : Continuous g := (TT.Rigidity.col_functional i).continuous.prodMk
      (TT.Rigidity.col_functional (i+1)).continuous
    have ho : IsOpenMap g := (open_two i).comp columnsHomeo.symm.isOpenMap
    let d := s.getD i false
    have hg := residual_pair (P := fun t v => f.step d (join M (join t (join v.1 v.2))) =
      a (w t + w v.1 - w v.2 - w v.2 - digit d)) hc ho (h.next d)
    simpa only [Readers.value, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, d,
      g, delta, sample, ← add_sub_assoc] using hg

theorem oftenIn_congr {P Q : Oracle → Prop} (s : List Bool)
    (h : ∀ᶠ t in residual Oracle, P t ↔ Q t) : OftenIn s P ↔ OftenIn s Q := by
  unfold OftenIn
  exact not_congr (eventually_congr (h.mono fun _ ht => imp_congr_right fun _ => not_congr ht))

theorem Evaluates.trials (h : Evaluates f M X a w) (s : List Bool) :
    ∀ᶠ u in residual Oracle, ∀ i j,
      f.trial M u s i j ↔ test w a j (delta X s i (sample w u)) := by
  filter_upwards [eventually_countable_forall.mpr (h.value s)] with u hu i j
  apply oftenIn_congr
  filter_upwards [hu i, h.base] with t ht ht'
  unfold Readers.agrees
  rw [ht, ht']

theorem Evaluates.success (h : Evaluates f M X a w) (hp : DetectsZero (test w a))
    {D : Set Oracle} (hw : Rich w D) (s : List Bool) :
    f.succeeds M s ↔ Realizes s X := by
  rw [prefix_criterion (sample := sample w) hp (sample_dense hw.large hw.cont hw.dense)]
  apply forall_congr'
  intro m
  unfold OftenIn
  apply not_congr
  apply eventually_congr
  filter_upwards [h.trials s] with u hu
  have hr : Realizes [] u := fun _ hi => False.elim ((Nat.not_lt_zero _) hi)
  simp only [hr, true_implies, Readers.batch, hu, Passes]

/-- The decoding lemma. No effectiveness of w, a or their domains is assumed. -/
theorem decode (h : Evaluates f M X a w) {D : Set Oracle} (hw : Rich w D)
    {A : Set Z2} (ha : A ∈ residual Z2) (hc : ContinuousOn a A)
    (hm : Measurable a) (hf : ∀ x, {y | a y = x}.Countable) :
    X ≤ₐ M :=
  f.read (h.success (detects hw ha hc hm hf) hw)

end ArithDegrees.Decoding
