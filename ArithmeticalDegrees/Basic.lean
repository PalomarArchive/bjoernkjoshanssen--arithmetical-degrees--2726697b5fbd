module

public import OAI.Computability.DegreeRigidity.Computability.JumpProperties
public import OAI.Computability.DegreeRigidity.Computability.Joins

/-!
# Arithmetical reducibility

Oracles are infinite binary sequences. The underlying reduction is Mathlib's
`TuringReducible` on partial characteristic functions. `OracleJump.jump` is the
universal oracle halting set, with a paired program number and input.

This file defines the relation on *reals*. We take the antisymmetrization only
after proving that the existential finite jump bound gives a preorder.
-/

@[expose] public section

namespace ArithDegrees

open OAI.TuringRigidity (Oracle oracleFunction Reduces reduces_refl reduces_trans
  join reduces_join_left reduces_join_right join_reduces countable_reduces)
open OAI.TuringRigidity.OracleJump (iterate jump reduces_jump iterate_mono)

/-- A single finite jump of the right-hand oracle suffices for all input bits. -/
def ArithmeticallyReducible (X Y : Oracle) : Prop :=
  ∃ n : ℕ, Reduces X (iterate Y n)

scoped infix:50 " ≤ₐ " => ArithmeticallyReducible

theorem le_iff_turingReducible (X Y : Oracle) :
    X ≤ₐ Y ↔ ∃ n : ℕ, TuringReducible (oracleFunction X) (oracleFunction (iterate Y n)) :=
  Iff.rfl

theorem iterate_add (Y : Oracle) (m n : ℕ) :
    iterate Y (m + n) = iterate (iterate Y m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change jump (iterate Y (m + n)) = jump (iterate (iterate Y m) n)
    exact congrArg jump ih

theorem iterate_increasing (Y : Oracle) {m n : ℕ} (h : m ≤ n) :
    Reduces (iterate Y m) (iterate Y n) := by
  induction h with
  | refl => exact reduces_refl _
  | step _ ih => exact reduces_trans ih (reduces_jump _)

/-- Bound composition keeps track of the order in which jumps appear. -/
theorem compose_bounds {X Y Z : Oracle} {m n : ℕ}
    (h : Reduces X (iterate Y m)) (k : Reduces Y (iterate Z n)) :
    Reduces X (iterate Z (n + m)) := by
  rw [iterate_add]
  exact reduces_trans h (iterate_mono k m)

theorem of_turing {X Y : Oracle} (h : Reduces X Y) : X ≤ₐ Y := ⟨0, h⟩

namespace ArithmeticallyReducible

@[refl] theorem refl (X : Oracle) : X ≤ₐ X := of_turing (reduces_refl _)

theorem trans {X Y Z : Oracle} (h : X ≤ₐ Y) (k : Y ≤ₐ Z) : X ≤ₐ Z := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := k
  exact ⟨n + m, compose_bounds hm hn⟩

theorem join_le {X Y Z : Oracle} (h : X ≤ₐ Z) (k : Y ≤ₐ Z) : join X Y ≤ₐ Z := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, hn⟩ := k
  exact ⟨max m n, join_reduces
    (reduces_trans hm (iterate_increasing Z (le_max_left m n)))
    (reduces_trans hn (iterate_increasing Z (le_max_right m n)))⟩

end ArithmeticallyReducible

instance : IsPreorder Oracle ArithmeticallyReducible where
  refl := ArithmeticallyReducible.refl
  trans _ _ _ := ArithmeticallyReducible.trans

theorem le_join_left (X Y : Oracle) : X ≤ₐ join X Y :=
  of_turing (reduces_join_left X Y)

theorem le_join_right (X Y : Oracle) : Y ≤ₐ join X Y :=
  of_turing (reduces_join_right X Y)

theorem join_le_iff (X Y Z : Oracle) : join X Y ≤ₐ Z ↔ X ≤ₐ Z ∧ Y ≤ₐ Z :=
  ⟨fun h => ⟨(le_join_left X Y).trans h, (le_join_right X Y).trans h⟩,
    fun h => h.1.join_le h.2⟩

theorem join_mono {X Y X' Y' : Oracle} (h : X ≤ₐ X') (k : Y ≤ₐ Y') :
    join X Y ≤ₐ join X' Y' :=
  (h.trans (le_join_left X' Y')).join_le (k.trans (le_join_right X' Y'))

/-- Equivalence of reals under mutual arithmetical reducibility. -/
def ArithmeticallyEquivalent (X Y : Oracle) : Prop := X ≤ₐ Y ∧ Y ≤ₐ X

scoped infix:50 " ≡ₐ " => ArithmeticallyEquivalent

theorem iterate_equiv (X : Oracle) (n : ℕ) : iterate X n ≡ₐ X :=
  ⟨⟨n, reduces_refl _⟩, of_turing (iterate_increasing X (Nat.zero_le n))⟩

/-- Countability holds already on representatives, before taking the quotient. -/
theorem countable_lower (Y : Oracle) : {X : Oracle | X ≤ₐ Y}.Countable := by
  apply (Set.countable_iUnion (fun n => countable_reduces (iterate Y n))).mono
  rintro X ⟨n, hn⟩
  exact Set.mem_iUnion.mpr ⟨n, hn⟩

/-- The partial order of arithmetical degrees. -/
def Degree := Antisymmetrization Oracle ArithmeticallyReducible

instance : PartialOrder Degree :=
  @instPartialOrderAntisymmetrization Oracle
    { le := ArithmeticallyReducible
      lt X Y := X ≤ₐ Y ∧ ¬ Y ≤ₐ X
      lt_iff_le_not_ge _ _ := Iff.rfl
      le_refl := ArithmeticallyReducible.refl
      le_trans _ _ _ := ArithmeticallyReducible.trans }

def degree (X : Oracle) : Degree := toAntisymmetrization ArithmeticallyReducible X

@[simp] theorem degree_le_iff {X Y : Oracle} : degree X ≤ degree Y ↔ X ≤ₐ Y := Iff.rfl

theorem degree_eq_iff {X Y : Oracle} : degree X = degree Y ↔ X ≡ₐ Y := Quotient.eq

theorem degree_surjective : Function.Surjective degree := fun a =>
  ⟨ofAntisymmetrization ArithmeticallyReducible a,
    toAntisymmetrization_ofAntisymmetrization _ a⟩

@[simp] theorem degree_iterate (X : Oracle) (n : ℕ) : degree (iterate X n) = degree X :=
  degree_eq_iff.mpr (iterate_equiv X n)

@[simp] theorem degree_jump (X : Oracle) : degree (jump X) = degree X := degree_iterate X 1

def degreeJoin (a b : Degree) : Degree :=
  Quotient.liftOn₂ a b (fun X Y => degree (join X Y))
    (fun _ _ _ _ h k => degree_eq_iff.mpr
      ⟨join_mono h.1 k.1, join_mono h.2 k.2⟩)

instance : SemilatticeSup Degree where
  sup := degreeJoin
  le_sup_left a b := by
    obtain ⟨X, rfl⟩ := degree_surjective a
    obtain ⟨Y, rfl⟩ := degree_surjective b
    exact le_join_left X Y
  le_sup_right a b := by
    obtain ⟨X, rfl⟩ := degree_surjective a
    obtain ⟨Y, rfl⟩ := degree_surjective b
    exact le_join_right X Y
  sup_le a b c := by
    obtain ⟨X, rfl⟩ := degree_surjective a
    obtain ⟨Y, rfl⟩ := degree_surjective b
    obtain ⟨Z, rfl⟩ := degree_surjective c
    exact ArithmeticallyReducible.join_le

@[simp] theorem degree_join (X Y : Oracle) : degree (join X Y) = degree X ⊔ degree Y := rfl

instance : OrderBot Degree where
  bot := degree (fun _ => false)
  bot_le a := by
    obtain ⟨X, rfl⟩ := degree_surjective a
    apply of_turing
    apply RecursiveIn.iff_nat.mpr
    change Nat.RecursiveIn {oracleFunction X} (fun _ => Part.some 0)
    exact .zero

theorem countable_Iic (a : Degree) : (Set.Iic a).Countable := by
  obtain ⟨Y, rfl⟩ := degree_surjective a
  apply ((countable_lower Y).image degree).mono
  intro b hb
  obtain ⟨X, rfl⟩ := degree_surjective b
  exact ⟨X, hb, rfl⟩

theorem countable_fiber (a : Degree) : {X | degree X = a}.Countable := by
  obtain ⟨Y, rfl⟩ := degree_surjective a
  exact (countable_lower Y).mono fun _ h => (degree_eq_iff.mp h).1

/-- The rigidity statement for this quotient. -/
def Rigidity : Prop := ∀ π : Degree ≃o Degree, ∀ a, π a = a

def Induces (π : Degree ≃o Degree) (F : Oracle → Oracle) : Prop :=
  ∀ X, degree (F X) = π (degree X)

theorem Induces.countable_fibers {π : Degree ≃o Degree} {F : Oracle → Oracle}
    (hF : Induces π F) (Y : Oracle) : {X | F X = Y}.Countable := by
  apply (countable_fiber (π.symm (degree Y))).mono
  intro X hX
  apply π.injective
  rw [← hF X, π.apply_symm_apply, show F X = Y from hX]

theorem Induces.map_join {π : Degree ≃o Degree} {F : Oracle → Oracle}
    (hF : Induces π F) (X Y : Oracle) : F (join X Y) ≡ₐ join (F X) (F Y) := by
  apply degree_eq_iff.mp
  rw [degree_join, hF, degree_join, hF, hF, π.map_sup]

/-- The last order-theoretic step only needs the inflationary inequality. -/
theorem rigidity_of_inflationary (h : ∀ π : Degree ≃o Degree, ∀ X, degree X ≤ π (degree X)) :
    Rigidity := by
  intro π a
  obtain ⟨X, rfl⟩ := degree_surjective a
  exact le_antisymm (by simpa using π.monotone (h π.symm X)) (h π X)

end ArithDegrees
