module

public import ArithmeticalDegrees.Geometry

/-!
# Uniform addition for translated images

Three fixed arithmetic maps give the addition and cancellation rules on
a residual part of a rectangle. We may choose the base points so that
all required translates satisfy these rules, including translates with
repetitions, while still avoiding a specified cone.
-/

@[expose] public section

open Filter hiding join
open Topology
open TT (Z2)
open OAI.TuringRigidity (Oracle join)
open TT.Rigidity (hit)
open ArithDegrees.Decoding

namespace ArithDegrees.Sampling

theorem plus_le (x y : Z2) : (x + y : Z2) ≤ₐ join x y := by
  rw [add_comm]
  exact add_le y x

theorem neg_le (x : Z2) : (-x : Z2) ≤ₐ x := of_tt (TT.ttReducible_of_isTTFunctional
  TT.isTTFunctional_neg x)

theorem minus_le (x y : Z2) : (x - y : Z2) ≤ₐ join x y :=
  (plus_le x (-y)).trans (join_mono (ArithmeticallyReducible.refl x) (neg_le y))

theorem scale_le (k : ℕ) (x : Z2) : scale k x ≤ₐ x :=
  (arithmetic_prep _).le x

theorem image_le {π : Degree ≃o Degree} {F : Oracle → Oracle} (hf : Induces π F)
    {X Y Z : Oracle} (h : X ≤ₐ join Y Z) : F X ≤ₐ join (F Y) (F Z) := by
  rw [← degree_le_iff,degree_join,hf,hf,hf,← π.map_sup,π.le_iff_le,← degree_join]
  exact h

abbrev Triple := Code × Code × Code

def Law (F : Oracle → Oracle) (c : Triple) (P Q : Z2) : Prop :=
  eval c.1 (join (F P) (F Q)) = F (P+Q) ∧
  eval c.2.1 (join (F (P+Q)) (F Q)) = F P ∧
  eval c.2.2 (join (F (P+Q)) (F P)) = F Q

theorem measurable_sum {Ω : Type} [MeasurableSpace Ω] {P Q : Ω → Z2}
    (hp : Measurable P) (hq : Measurable Q) : Measurable fun x => P x + Q x :=
  by
    have h : Measurable (fun p : Z2 × Z2 => p.1 + p.2) := continuous_add.measurable
    simpa only [Function.comp_def] using h.comp (hp.prodMk hq)

theorem eval_eq {Ω : Type} [MeasurableSpace Ω] {A B C : Ω → Oracle}
    (c : Code) (a : Measurable A) (b : Measurable B) (d : Measurable C) :
    MeasurableSet {x | eval c (join (A x) (B x)) = C x} :=
  measurableSet_eq_fun ((measurable_eval c).comp (mJoin a b)) d

theorem law_measurable {Ω : Type} [MeasurableSpace Ω] {F : Oracle → Oracle}
    (hm : Measurable F) (c : Triple) {P Q : Ω → Z2} (hp : Measurable P) (hq : Measurable Q) :
    MeasurableSet {x | Law F c (P x) (Q x)} := by
  have a : Measurable (fun x => F (P x)) := hm.comp hp
  have b : Measurable (fun x => F (Q x)) := hm.comp hq
  have d : Measurable (fun x => F (P x + Q x)) := hm.comp (measurable_sum hp hq)
  exact (eval_eq c.1 a b d).inter ((eval_eq c.2.1 d b a).inter (eval_eq c.2.2 d a b))

theorem local_law {π : Degree ≃o Degree} {F : Oracle → Oracle}
    (hm : Measurable F) (hf : Induces π F) :
    ∃ c : Triple, ∃ U : Set (Z2 × Z2), IsOpen U ∧ U.Nonempty ∧
      ∀ᶠ p in residual (Z2 × Z2), p ∈ U → Law F c p.1 p.2 := by
  refine localize_family (P := fun c (p : Z2 × Z2) => Law F c p.1 p.2)
    (fun c => law_measurable hm c measurable_fst measurable_snd) (Eventually.of_forall ?_)
  rintro ⟨x,y⟩
  obtain ⟨a,ha⟩ := le_iff_eval.mp (image_le hf (plus_le x y))
  have hx := minus_le (x+y) y
  have hy := minus_le (x+y) x
  rw [add_sub_cancel_right] at hx
  rw [add_sub_cancel_left] at hy
  obtain ⟨b,hb⟩ := le_iff_eval.mp (image_le hf hx)
  obtain ⟨c,hc⟩ := le_iff_eval.mp (image_le hf hy)
  exact ⟨(a,b,c),ha,hb,hc⟩

abbrev Ω := Oracle × Oracle × Oracle

def coord : ℕ → Ω → Oracle
  | 0 => fun p => p.1
  | 1 => fun p => p.2.1
  | _+2 => fun p => p.2.2

theorem coord_cont (i : ℕ) : Continuous (coord i) := by
  match i with
  | 0 => exact continuous_fst
  | 1 => exact continuous_snd.fst
  | _+2 => exact continuous_snd.snd

theorem coord_open (i : ℕ) : IsOpenMap (coord i) := by
  match i with
  | 0 => exact isOpenMap_fst
  | 1 => exact isOpenMap_fst.comp isOpenMap_snd
  | _+2 => exact isOpenMap_snd.comp isOpenMap_snd

inductive Expr where
  | zero
  | input
  | bit (b : Bool)
  | offset (m i : ℕ)
  | point (s : List Bool) (i : ℕ)
  | sum (e f : Expr)
  | neg (e : Expr)
  deriving Countable

def val (q : Oracle → Z2) (X : Oracle) : Expr → Ω → Z2
  | .zero => fun _ => 0
  | .input => fun _ => Z2.of X
  | .bit b => fun _ => digit b
  | .offset m i => fun p => tag m (TT.evens (coord i p))
  | .point s i => fun p => q (arg s (coord i p))
  | .sum e f => fun p => val q X e p + val q X f p
  | .neg e => fun p => - val q X e p

theorem measurable_val {q : Oracle → Z2} (hq : Measurable q) (X : Oracle) (e : Expr) :
    Measurable (val q X e) := by
  induction e with
  | zero | input | bit => exact measurable_const
  | offset m i =>
    exact (continuous_tag m).measurable.comp (joinHomeo.symm.continuous.fst.measurable.comp (coord_cont i).measurable)
  | point s i => exact hq.comp ((continuous_arg s).comp (coord_cont i)).measurable
  | sum e f he hf => exact measurable_sum he hf
  | neg e he => exact continuous_neg.measurable.comp he

def Shifted (F : Oracle → Oracle) (q : Oracle → Z2) (X : Oracle) (c : Triple)
    (k : ℕ) (P Q : Z2) : Prop :=
  ∀ e f : Expr, ∀ᶠ t in residual Ω, Law F c
    (P + scale k (val q X e t)) (Q + scale k (val q X f t))

theorem shifted_law {π : Degree ≃o Degree} {F : Oracle → Oracle}
    (hm : Measurable F) (hf : Induces π F) {q : Oracle → Z2} (hq : Measurable q)
    (X : Oracle) {B W : Oracle} (hne : ¬ B ≤ₐ W) :
    ∃ (c : Triple) (k : ℕ) (P Q : Z2), Shifted F q X c k P Q ∧
      ¬ B ≤ₐ join W (join P Q) := by
  obtain ⟨c,U,ho,⟨⟨p₀,q₀⟩,hp₀⟩,hh⟩ := local_law hm hf
  obtain ⟨k,hk⟩ := TT.exists_cyl_prod_subset ho hp₀
  let V : Set (Z2 × Z2) := TT.cyl p₀ k ×ˢ TT.cyl q₀ k
  have hv : IsOpen V := by
    unfold V
    rw [← TT.Ncyl_pre, ← TT.Ncyl_pre]
    exact (TT.isOpen_Ncyl _).prod (TT.isOpen_Ncyl _)
  have hg : ∀ᶠ r in residual (Z2 × Z2), r ∈ V → Shifted F q X c k r.1 r.2 := by
    have hall (e f : Expr) : ∀ᶠ r in residual (Z2 × Z2), ∀ᶠ t in residual Ω,
        r ∈ V → Law F c (r.1 + scale k (val q X e t)) (r.2 + scale k (val q X f t)) := by
      let L (t : Ω) (r : Z2 × Z2) := r ∈ V →
        Law F c (r.1 + scale k (val q X e t)) (r.2 + scale k (val q X f t))
      have hmL : MeasurableSet {p : Ω × Z2 × Z2 | L p.1 p.2} := by
        apply TT.Rigidity.mImp (hv.measurableSet.preimage measurable_snd)
        have ht (e) : Measurable (fun p : Ω × Z2 × Z2 => scale k (val q X e p.1)) :=
          ((scale_cont k).measurable.comp (measurable_val hq X e)).comp measurable_fst
        exact law_measurable hm c (measurable_sum measurable_snd.fst (ht e))
          (measurable_sum measurable_snd.snd (ht f))
      have hprod : ∀ᶠ p in residual (Ω × Z2 × Z2), L p.1 p.2 := by
        refine residual_of_sections (P := L) hmL.baireMeasurableSet (Eventually.of_forall fun t => ?_)
        let u := scale k (val q X e t)
        let v := scale k (val q X f t)
        let g := (Homeomorph.addRight u).prodCongr (Homeomorph.addRight v)
        filter_upwards [(tendsto_residual_of_isOpenMap g.continuous g.isOpenMap).eventually hh]
          with r hr hmem
        apply hr
        apply hk
        exact ⟨fun i hi => (Z2.add_low (T := u) (scale_low _ _) r.1 hi).trans (hmem.1 i hi),
          fun i hi => (Z2.add_low (T := v) (scale_low _ _) r.2 hi).trans (hmem.2 i hi)⟩
      let g := Homeomorph.prodComm (Z2 × Z2) Ω
      exact residual_sections (P := fun r t => L t r)
        ((tendsto_residual_of_isOpenMap g.continuous g.isOpenMap).eventually hprod)
    filter_upwards [eventually_countable_forall.mpr
      (fun e => eventually_countable_forall.mpr (hall e))] with r hr hmem e f
    exact (hr e f).mono fun _ h => h hmem
  have ha : ∀ᶠ r in residual (Z2 × Z2), ¬ B ≤ₐ join W (join r.1 r.2) :=
    (tendsto_residual_of_isOpenMap joinHomeo.continuous joinHomeo.isOpenMap).eventually
      (cone_avoidance hne)
  obtain ⟨r,hr,hs,ha'⟩ := hit (hg.and ha) hv
    ⟨(p₀,q₀), (fun _ _ => rfl), fun _ _ => rfl⟩
  exact ⟨c,k,r.1,r.2,hs hr,ha'⟩

end ArithDegrees.Sampling
