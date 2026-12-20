module

public import ArithmeticalDegrees.Arithmetic
public import OAI.Computability.DegreeRigidity.Computability.ArithmeticGenericTruth
public import RequestProject.TT.GenericList
public import RequestProject.TT.CategoryQuantifier

/-!
# Arithmetic category quantification and cone avoidance

This is the effective Cantor-space case of Lemma 2. The cylinder index may
vary primitive recursively with the integer argument. The proof uses the
arithmetic truth lemma for Cohen generic inputs from DegreeRigidity.
-/

@[expose] public section

open Filter Topology
open OAI.TuringRigidity (Oracle Reduces join reduces_refl)
open OAI.TuringRigidity.ArithmeticPrefixForcing
open OAI.TuringRigidity.ArithmeticGenericTruth
open OAI.TuringRigidity.UniformArithmetic
open OAI.TuringRigidity.FiniteShuffle
open OAI.TuringRigidity.ShuffleRequirements
open OAI.TuringRigidity.EncodedForcing (word)
open TT.Rigidity (hit localize pack col_red)

namespace ArithDegrees

/-- A nonmeager set of oracles in a cylinder. -/
def OftenIn (s : List Bool) (P : Oracle → Prop) : Prop :=
  ¬ ∀ᶠ G in residual Oracle, Realizes s G → ¬ P G

theorem residual_openSet {D : List Bool → Prop} (hd : DenseOpen D) :
    ∀ᶠ G in residual Oracle, G ∈ OpenSet D := by
  apply residual_of_dense_open (openSet_isOpen D)
  rw [dense_iff_inter_open]
  rintro U hu ⟨A, ha⟩
  obtain ⟨n, hn⟩ := TT.exists_cyl_subset hu ha
  obtain ⟨s, hs, hD⟩ := hd.1 (initial A n)
  refine ⟨_, hn ?_, s, hD, realizes_default s⟩
  exact ((realizes_initial A _ n).mp (realizes_mono hs (realizes_default s))).symm

theorem word_encode (s : List Bool) : word (Encodable.encode s) = s := by
  simp [word]

/-- Each fixed list of oracles has only countably many arithmetic dense
requirements. We count their truth sets below the packed oracle. -/
theorem generic_residual (O : Oracles) :
    ∀ᶠ G in residual Oracle, Generic O G := by
  classical
  let I := {A : Oracle // A ≤ₐ pack O}
  have : Countable I := (countable_lower (pack O)).to_subtype
  let D (a : I) (s : List Bool) := a.val (Encodable.encode s) = true
  have hg : ∀ᶠ G in residual Oracle, ∀ a : I, DenseOpen (D a) → G ∈ OpenSet (D a) := by
    refine eventually_countable_forall.mpr fun a => ?_
    by_cases h : DenseOpen (D a)
    · exact (residual_openSet h).mono fun _ hg _ => hg
    · exact Eventually.of_forall fun _ hd => (h hd).elim
  filter_upwards [hg] with G hG
  intro R hr hd
  let A : Oracle := fun n => decide (R O (word n))
  have ha : A ≤ₐ pack O := of_arith hr O (fun i => (col_red i O).reduces)
    (fun n => by simp [A])
  have he : D ⟨A, ha⟩ = R O := by
    funext s
    simp [D, A, word_encode]
  exact he ▸ hG ⟨A, ha⟩ (he.symm ▸ hd)

theorem oftenIn_iff_extension {Q : List Bool → Prop} {P : Oracle → Prop}
    (hup : Upward Q) (h : ∀ᶠ G in residual Oracle, P G ↔ G ∈ OpenSet Q)
    (s : List Bool) : OftenIn s P ↔ ∃ t, s <+: t ∧ Q t := by
  constructor
  · intro hn
    by_contra hempty
    apply hn
    filter_upwards [h] with G hG hs hp
    obtain ⟨t, ht, hg⟩ := hG.mp hp
    obtain ⟨u, hsu, htu, _⟩ := realizes_common hs hg
    exact hempty ⟨u, hsu, hup _ _ htu ht⟩
  · rintro ⟨t, hst, ht⟩ hn
    obtain ⟨G, hg, hG, hN⟩ := hit (h.and hn) (realizes_isOpen t) ⟨_, realizes_default t⟩
    exact hN (realizes_mono hst hg) (hG.mpr ⟨t, ht, hg⟩)

/-- The nonmeager-section quantifier does not leave the arithmetic class. -/
theorem arith_oftenIn {P : Predicate} (hp : Arith P) {f : ℕ → ℕ} (hf : Primrec f) :
    Arith (fun O n => OftenIn (word (f n)) fun G => P (Function.update O 0 G) n) := by
  obtain ⟨Q, hQ, hup, ht⟩ := arithmetic_generic_truth hp
  have hs := OAI.TuringRigidity.ArithmeticCommonRequirement.prefix_arith
    (hf.comp left_primrec) right_primrec
  apply (hs.and hQ).ex.congr
  intro O n
  rw [oftenIn_iff_extension (hup O n) ((generic_residual O).mono (fun G hg => ht O n G hg))]
  simp only [left, right, Nat.unpair_pair]
  exact ⟨fun ⟨m, hm⟩ => ⟨word m, hm⟩,
    fun ⟨t, ht'⟩ => ⟨Encodable.encode t, by simpa only [word_encode] using ht'⟩⟩

theorem arith_oftenIn_fixed {P : Predicate} (hp : Arith P) (s : List Bool) :
    Arith (fun O n => OftenIn s fun G => P (Function.update O 0 G) n) := by
  simpa only [word_encode] using arith_oftenIn hp (Primrec.const (Encodable.encode s))

/-- A fixed arithmetic procedure agreeing with X on a comeager part of a
cylinder makes X arithmetic in the parameter alone. -/
theorem remove_generic {W X : Oracle} {f : Oracle → Oracle} (hf : IsArithmetic f)
    {s : List Bool} (h : ∀ᶠ G in residual Oracle, Realizes s G → f (join W G) = X) :
    X ≤ₐ W := by
  have ha : Arith (fun O n => f (join (O 1) (O 0)) n = true) :=
    query_at (hf.subst (join_arith (parameter_arith 1) (parameter_arith 0)))
      (Primrec.const 0) Primrec.id
  refine of_arith (arith_oftenIn_fixed ha s) (fun _ => W) (fun _ => reduces_refl W) ?_
  intro n
  simp only [Function.update_self, Function.update_of_ne (show (1 : ℕ) ≠ 0 by decide)]
  constructor
  · intro hn
    by_contra hx
    apply hn
    filter_upwards [h] with G hG hs
    rwa [hG hs]
  · intro hx hn
    obtain ⟨G, hs, hG, hN⟩ := hit (h.and hn) (realizes_isOpen s) ⟨_, realizes_default s⟩
    exact hN hs (by simpa only [hG hs] using hx)

/-- The first assertion of Lemma 3. -/
theorem cone_avoidance {B W : Oracle} (h : ¬ B ≤ₐ W) :
    ∀ᶠ G in residual Oracle, ¬ B ≤ₐ join W G := by
  have hc : ∀ c : Code, ∀ᶠ G in residual Oracle, eval c (join W G) ≠ B := by
    intro c
    have hm : Measurable (fun G => join W G) := by
      apply Measurable.of_eval
      intro n
      by_cases ht : n.bodd = true
      · simp only [OAI.TuringRigidity.join, ht, ite_true]
        exact measurable_pi_apply _
      · simp only [OAI.TuringRigidity.join, ht]
        exact measurable_const
    have hb := (measurableSet_eq_fun ((measurable_eval c).comp hm)
      (measurable_const (a := B))).baireMeasurableSet
    by_contra hn
    obtain ⟨U, hu, ⟨G, hg⟩, _, he⟩ := localize hb isOpen_univ
      (fun k => hn (k.mono fun _ hk => hk trivial))
    obtain ⟨n, hs⟩ := TT.exists_cyl_subset hu hg
    apply h
    apply remove_generic (eval_arithmetic c) (s := initial G n)
    filter_upwards [he] with H hh hH
    exact hh (hs (((realizes_initial _ _ _).mp hH).symm))
  filter_upwards [eventually_countable_forall.mpr hc] with G hG hB
  obtain ⟨c, he⟩ := le_iff_eval.mp hB
  exact hG c he

end ArithDegrees
