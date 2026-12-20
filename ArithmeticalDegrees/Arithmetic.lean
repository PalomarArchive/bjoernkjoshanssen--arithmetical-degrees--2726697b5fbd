module

public import ArithmeticalDegrees.Basic
public import OAI.Computability.DegreeRigidity.Computability.ArithmeticRelations

/-!
# Uniform arithmetic predicates and the finite-jump definition

`Arith` has primitive recursive atoms, oracle queries, Boolean operations,
number quantification and primitive recursive substitution. The bound below
depends on the formula alone. A pair of natural numbers (jump level, machine)
then enumerates the entire lower cone by total Borel functions.
-/

@[expose] public section

open OAI.TuringRigidity (Oracle Reduces oracleFunction reduces_refl join)
open OAI.TuringRigidity.UniformArithmetic
open OAI.TuringRigidity.OracleJump
open OAI.TuringRigidity.ArithmeticHierarchy

namespace ArithDegrees

/-- A direct bound by induction on arithmetic predicates. In particular the
conjunction step uses the larger bound and existential quantification adds one. -/
theorem uniform_bound {P : Predicate} (h : Arith P) :
    ∃ k, ∀ (O : Oracles) (Y : Oracle), (∀ i, Reduces (O i) Y) →
      RecursivePred (iterate Y k) (P O) := by
  induction h with
  | pure P hP =>
    classical
    refine ⟨0, fun _ _ _ => ?_⟩
    exact OAI.TuringRigidity.UniformOracle.total_primrec
      (Primrec.ite hP (Primrec.const 1) (Primrec.const 0))
  | query i =>
    refine ⟨0, fun _ _ h => ?_⟩
    exact (RecursiveIn.iff_nat.mp (h i)).of_eq (fun v => by simp [oracleFunction])
  | neg _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k, fun O Y h => recursive_not (hk O Y h)⟩
  | and _ _ ih ik =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨n, hn⟩ := ik
    refine ⟨max m n, fun O Y h => recursive_and ?_ ?_⟩
    · exact recursive_transfer (hm O Y h) (iterate_increasing Y (le_max_left m n))
    · exact recursive_transfer (hn O Y h) (iterate_increasing Y (le_max_right m n))
  | ex _ ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k + 1, fun O Y h => exists_recursive_jump (hk O Y h)⟩
  | comp f _ hf ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨k, fun O Y h => recursive_comp (hk O Y h) hf⟩

theorem of_arith {P : Predicate} (hp : Arith P) (O : Oracles) {X Y : Oracle}
    (hO : ∀ i, Reduces (O i) Y) (hX : ∀ n, P O n ↔ X n = true) : X ≤ₐ Y := by
  obtain ⟨k, hk⟩ := uniform_bound hp
  refine ⟨k, RecursiveIn.iff_nat.mpr ?_⟩
  exact (hk O Y hO).of_eq (fun n => by simp [oracleFunction, hX])

/-- All parameters in a unary predicate are copies of the one oracle. -/
def IsArithmetic (f : Oracle → Oracle) : Prop :=
  Arith (fun O n => f (O 0) n = true)

theorem IsArithmetic.le {f : Oracle → Oracle} (h : IsArithmetic f) (Y : Oracle) :
    f Y ≤ₐ Y :=
  of_arith h (fun _ => Y) (fun _ => reduces_refl Y) (fun _ => Iff.rfl)

theorem IsArithmetic.subst {f : Oracle → Oracle} (h : IsArithmetic f)
    {g : OracleFamily} (hg : ArithmeticOracle g) :
    ArithmeticOracle (fun O n => f (g O n)) :=
  Arith.substitute h (fun O n _ => g O n) (fun _ => hg)

theorem IsArithmetic.comp {f g : Oracle → Oracle}
    (hf : IsArithmetic f) (hg : IsArithmetic g) : IsArithmetic (f ∘ g) := by
  have h : ArithmeticOracle (fun O _ => g (O 0)) := Arith.comp _ hg right_primrec
  exact query_at (hf.subst h) (Primrec.const 0) Primrec.id

abbrev Code := ℕ × ℕ

/-- On a partial or inconsistent table, read the set of inputs on which a
finite computation outputs 1. This convention gives a total map on all reals. -/
noncomputable def eval (c : Code) (Y : Oracle) : Oracle :=
  tableOracle (iterate Y c.1) c.2

theorem eval_arithmetic (c : Code) : IsArithmetic (eval c) := by
  have h := tableOracle_arith (iterate_arith (parameter_arith 0) c.1) (Primrec.const c.2)
  exact query_at h (Primrec.const 0) Primrec.id

theorem le_iff_eval {X Y : Oracle} : X ≤ₐ Y ↔ ∃ c : Code, eval c Y = X := by
  constructor
  · rintro ⟨k, h⟩
    obtain ⟨d, hd⟩ := OAI.TuringRigidity.TableIndices.reduces_represents h
    refine ⟨(k, Encodable.encode d), ?_⟩
    apply tableOracle_eq
    simpa only [OAI.TuringRigidity.IndexMatrix.machine_encode] using hd
  · rintro ⟨c, rfl⟩
    exact (eval_arithmetic c).le Y

theorem le_iff_arithmetic {X Y : Oracle} :
    X ≤ₐ Y ↔ ∃ f : Oracle → Oracle, IsArithmetic f ∧ f Y = X := by
  constructor
  · intro h
    obtain ⟨c, rfl⟩ := le_iff_eval.mp h
    exact ⟨eval c, eval_arithmetic c, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact hf.le Y

section Borel

variable {Ω : Type} [MeasurableSpace Ω]

/-- The parameters may themselves be arbitrary Borel functions. -/
theorem measurable_arith {P : Predicate} (hp : Arith P)
    {F : Ω → Oracles} (hF : ∀ i, Measurable (fun x => F x i)) (n : ℕ) :
    MeasurableSet {x | P (F x) n} := by
  induction hp generalizing n with
  | pure P _ => by_cases h : P n <;> simp [h]
  | query i => exact measurableSet_eq_fun ((measurable_pi_apply n).comp (hF i)) measurable_const
  | neg _ ih => exact (ih n).compl
  | and _ _ ih ik => exact (ih n).inter (ik n)
  | ex _ ih =>
    rw [Set.ofPred_exists]
    exact MeasurableSet.iUnion fun k => ih (Nat.pair n k)
  | comp f _ _ ih => exact ih (f n)

theorem IsArithmetic.measurable {f : Oracle → Oracle} (h : IsArithmetic f) :
    Measurable f := by
  refine Measurable.of_eval fun n => measurable_to_bool ?_
  exact measurable_arith h (F := fun X _ => X) (fun _ => measurable_id) n

theorem measurable_eval (c : Code) : Measurable (eval c) := (eval_arithmetic c).measurable

theorem measurable_le {A B : Ω → Oracle} (ha : Measurable A) (hb : Measurable B) :
    MeasurableSet {x | A x ≤ₐ B x} := by
  simp only [le_iff_eval, Set.ofPred_exists]
  exact MeasurableSet.iUnion fun c => measurableSet_eq_fun ((measurable_eval c).comp hb) ha

theorem measurable_degree_eq {A B : Ω → Oracle} (ha : Measurable A) (hb : Measurable B) :
    MeasurableSet {x | degree (A x) = degree (B x)} := by
  simp only [degree_eq_iff, ArithmeticallyEquivalent]
  exact (measurable_le ha hb).inter (measurable_le hb ha)

end Borel

end ArithDegrees
