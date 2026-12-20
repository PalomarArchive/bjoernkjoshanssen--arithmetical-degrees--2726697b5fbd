module

public import ArithmeticalDegrees.Addition

/-!
# Arithmetic evaluation of sums of shifts

The two base points are chosen once. For each shift we keep the two
translated values. The three addition rules then implement a uniform
addition operation on these pairs.
-/

@[expose] public section

open Filter hiding join
open TT (Z2)
open OAI.TuringRigidity (Oracle join)
open ArithDegrees.Decoding

namespace ArithDegrees.Sampling

structure Frame where
  π : Degree ≃o Degree
  F : Oracle → Oracle
  G : Oracle → Oracle
  hf : Induces π F
  hm : Measurable F
  hg : Induces π.symm G
  X : Oracle
  S : Oracle
  q : Oracle → Z2
  hq : Measurable q
  bound : ∀ᶠ h in residual Oracle, q h ≤ₐ join S (G h)
  c : Triple
  k : ℕ
  P : Z2
  Q : Z2
  rule : Shifted F q X c k P Q

namespace Frame

variable (d : Frame)

def R : Oracle := join (join d.X d.S) (join d.P d.Q)

def M : Oracle := d.F d.R

def A (x : Z2) : Oracle := d.F (d.P + scale d.k x)

def C (x : Z2) : Oracle := d.F (d.Q + scale d.k x)

def point (e : Expr) := val d.q d.X e

theorem base_le (p : Z2) (hp : p ≤ₐ d.R) {x : Z2} (hx : x ≤ₐ d.R) :
    d.F (p + scale d.k x) ≤ₐ d.M := by
  have h := (plus_le p (scale d.k x)).trans (hp.join_le ((scale_le _ _).trans hx))
  rw [← degree_le_iff, M, d.hf, d.hf, d.π.le_iff_le]
  exact h

theorem leP : d.P ≤ₐ d.R := (le_join_left d.P d.Q).trans (le_join_right _ _)
theorem leQ : d.Q ≤ₐ d.R := (le_join_right d.P d.Q).trans (le_join_right _ _)
theorem leX : d.X ≤ₐ d.R := (le_join_left d.X d.S).trans (le_join_left _ _)
theorem leS : d.S ≤ₐ d.R := (le_join_right d.X d.S).trans (le_join_left _ _)

theorem leA {x : Z2} (hx : x ≤ₐ d.R) : d.A x ≤ₐ d.M := d.base_le _ d.leP hx
theorem leC {x : Z2} (hx : x ≤ₐ d.R) : d.C x ≤ₐ d.M := d.base_le _ d.leQ hx

theorem add_rule (e f : Expr) :
    ∀ᶠ t in residual Ω,
      let L := eval d.c.1 (join (d.A (d.point e t)) (d.C (d.point f t)))
      eval d.c.2.1 (join L (d.C 0)) = d.A (d.point (.sum e f) t) ∧
      eval d.c.2.2 (join L (d.A 0)) = d.C (d.point (.sum e f) t) := by
  filter_upwards [d.rule e f, d.rule (.sum e f) .zero, d.rule .zero (.sum e f)]
    with t h h₁ h₂
  have hs : d.P + scale d.k (d.point e t) + (d.Q + scale d.k (d.point f t)) =
      d.P + scale d.k (d.point (.sum e f) t) + (d.Q + scale d.k 0) := by
    change _ = d.P + scale d.k (d.point e t + d.point f t) + _
    rw [scale_add,scale_zero]
    abel
  have ht : d.P + scale d.k (d.point e t) + (d.Q + scale d.k (d.point f t)) =
      d.P + scale d.k 0 + (d.Q + scale d.k (d.point (.sum e f) t)) := by
    change _ = _ + (d.Q + scale d.k (d.point e t + d.point f t))
    rw [scale_add,scale_zero]
    abel
  have he : eval d.c.1 (join (d.A (d.point e t)) (d.C (d.point f t))) =
      d.F (d.P + scale d.k (d.point e t) + (d.Q + scale d.k (d.point f t))) := h.1
  dsimp only
  rw [he]
  constructor
  · rw [hs]
    exact h₁.2.1
  · rw [ht]
    exact h₂.2.2

structure Known (I : Ω → Oracle) (e : Expr) : Prop where
  input : Uniform I (fun _ => d.M)
  fst : Uniform I (fun t => d.A (d.point e t))
  snd : Uniform I (fun t => d.C (d.point e t))

variable {d} {I : Ω → Oracle}

theorem Known.add {e f : Expr} (h : d.Known I e) (k : d.Known I f) :
    d.Known I (.sum e f) := by
  have h₀ : (0 : Z2) ≤ₐ d.R := of_tt (TT.ttComputable_const_false.ttReducible _)
  have hl := (h.fst.pair k.snd).apply (eval_arithmetic d.c.1)
  exact ⟨h.input,
    ((hl.pair (h.input.const (d.leC h₀))).apply (eval_arithmetic d.c.2.1)).congr
      ((d.add_rule e f).mono fun _ h => h.1),
    ((hl.pair (h.input.const (d.leA h₀))).apply (eval_arithmetic d.c.2.2)).congr
      ((d.add_rule e f).mono fun _ h => h.2)⟩

theorem known_constant (hi : Uniform I (fun _ => d.M)) (e : Expr)
    {x : Z2} (hx : x ≤ₐ d.R) (he : ∀ t, d.point e t = x) : d.Known I e :=
  ⟨hi, (hi.const (d.leA hx)).congr (Eventually.of_forall fun t => congrArg d.A (he t).symm),
    (hi.const (d.leC hx)).congr (Eventually.of_forall fun t => congrArg d.C (he t).symm)⟩

theorem known_input (hi : Uniform I (fun _ => d.M)) : d.Known I (.neg .input) :=
  known_constant hi _ ((neg_le (Z2.of d.X)).trans d.leX) (fun _ => rfl)

theorem known_bit (hi : Uniform I (fun _ => d.M)) (b : Bool) :
    d.Known I (.neg (.bit b)) := by
  have hb : digit b ≤ₐ d.R := by
    cases b with
    | false =>
      have he : digit false = 0 := by
        funext i
        cases i <;> simp [digit,TT.cons,TT.zzero,Z2.zero_def]
      rw [he]
      exact of_tt (TT.ttComputable_const_false.ttReducible _)
    | true =>
      have he : digit true = TT.zpow2 0 := by
        funext i
        cases i <;> simp [digit,TT.cons,TT.zzero,TT.zpow2_apply]
      rw [he]
      exact of_tt ((TT.ttComputable_zpow2 0).ttReducible _)
  exact known_constant hi _ ((neg_le _).trans hb) (fun _ => rfl)

end Frame
end ArithDegrees.Sampling
