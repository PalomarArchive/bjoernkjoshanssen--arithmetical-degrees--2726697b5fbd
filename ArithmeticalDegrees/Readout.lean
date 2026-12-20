module

public import ArithmeticalDegrees.Tests

/-!
# Keeping the jump bound independent of the prefix length

There is one formula for all simultaneous tests. It takes the putative
prefix, equation number and test number as *integer arguments*. Its two
category quantifiers are over single oracles, the outer one packing an
entire sequence of samples.
-/

@[expose] public section

open Filter hiding join
open OAI.TuringRigidity (Oracle join reduces_refl)
open OAI.TuringRigidity.UniformArithmetic
open OAI.TuringRigidity.EncodedForcing (word word_primrec)
open OAI.TuringRigidity.ShuffleRequirements (Realizes realizes_initial)
open OAI.TuringRigidity.FiniteShuffle (initial)
open TT.Rigidity (col)

namespace ArithDegrees.Decoding

/-- Four arithmetic maps, two of them indexed by a Boolean. -/
structure Readers where
  A : Oracle → Oracle
  start : Oracle → Oracle
  step : Bool → Oracle → Oracle
  arithA : IsArithmetic A
  arithStart : IsArithmetic start
  arithStep : ∀ d, IsArithmetic (step d)

namespace Readers

def value (f : Readers) (M t u : Oracle) (s : List Bool) (i : ℕ) : Oracle :=
  if i = 0 then f.start (join M (join t (col 0 u)))
  else f.step (s.getD (i-1) false) (join M (join t (join (col (i-1) u) (col i u))))

def agrees (f : Readers) (M t u : Oracle) (s : List Bool) (i j : ℕ) : Prop :=
  f.value M t u s i (right j) = f.A (join M t) (right j)

def trial (f : Readers) (M u : Oracle) (s : List Bool) (i j : ℕ) : Prop :=
  OftenIn (word (left j)) fun t => f.agrees M t u s i j

def batch (f : Readers) (M u : Oracle) (s : List Bool) (m : ℕ) : Prop :=
  ∀ i ≤ s.length, ∀ j < m, f.trial M u s i j

def succeeds (f : Readers) (M : Oracle) (s : List Bool) : Prop :=
  ∀ m, OftenIn [] fun u => f.batch M u s m

theorem arith_value (f : Readers) {s i l : ℕ → ℕ}
    (hs : Primrec s) (hi : Primrec i) (hl : Primrec l) :
    Arith (fun O n => f.value (O 2) (O 0) (O 1) (word (s n)) (i n) (l n) = true) := by
  have hpred : Primrec (fun n => i n - 1) := Primrec.nat_sub.comp hi (Primrec.const 1)
  have hzero := equal hi (Primrec.const 0)
  have hd := Arith.pure _ (Primrec.eq.comp ((Primrec.list_getD false).comp
    (word_primrec.comp hs) hpred) (Primrec.const true))
  have hstart := query_at (f.arithStart.subst (join_arith (parameter_arith 2)
    (join_arith (parameter_arith 0) (column_arith (parameter_arith 1) (Primrec.const 0)))))
    Primrec.id hl
  have hx := join_arith (parameter_arith 2) (join_arith (parameter_arith 0)
    (join_arith (column_arith (parameter_arith 1) hpred) (column_arith (parameter_arith 1) hi)))
  have hstep (b) := query_at ((f.arithStep b).subst hx) Primrec.id hl
  apply ((hzero.and hstart).or (hzero.neg.and
    ((hd.and (hstep true)).or (hd.neg.and (hstep false))))).congr
  intro O n
  by_cases h : i n = 0
  · simp [value, h]; rfl
  · cases hd' : (word (s n)).getD (i n - 1) false <;>
      simp only [value, h, ite_false, hd'] <;> simp <;> rfl

theorem arith_trial (f : Readers) {s i j : ℕ → ℕ}
    (hs : Primrec s) (hi : Primrec i) (hj : Primrec j) :
    Arith (fun O n => f.trial (O 2) (O 1) (word (s n)) (i n) (j n)) := by
  have h := (f.arith_value hs hi (right_primrec.comp hj)).iff
    (query_at (f.arithA.subst (join_arith (parameter_arith 2) (parameter_arith 0)))
      Primrec.id (right_primrec.comp hj))
  have he : Arith (fun O n => f.agrees (O 2) (O 0) (O 1) (word (s n)) (i n) (j n)) :=
    h.congr fun _ _ => Bool.eq_iff_iff.symm
  apply (arith_oftenIn he (left_primrec.comp hj)).congr
  intro O n
  simp [trial, Function.update]

theorem arith_batch (f : Readers) :
    Arith (fun O n => f.batch (O 2) (O 1) (word (left n)) (right n)) := by
  have ht := f.arith_trial (left_primrec.comp (left_primrec.comp left_primrec))
    (right_primrec.comp left_primrec) right_primrec
  have hm := less right_primrec (right_primrec.comp (left_primrec.comp left_primrec))
  have hi := (less (Primrec.list_length.comp (word_primrec.comp (left_primrec.comp left_primrec)))
    right_primrec).neg
  apply (hi.imp (hm.imp ht).all).all.congr
  intro O n
  simp only [batch, left, right, Nat.unpair_pair, not_lt]

theorem arith_succeeds (f : Readers) :
    Arith (fun O n => f.succeeds (O 1) (word n)) := by
  have h := f.arith_batch.substitute (fun O _ i => O (i-1))
    (fun i => (Arith.query (i-1)).comp _ right_primrec)
  have h' : Arith (fun O n => f.batch (O 1) (O 0) (word (left n)) (right n)) :=
    (h.comp _ (Primrec₂.natPair.comp (Primrec.const 0) Primrec.id)).congr
      (fun O n => by simp [right])
  apply (arith_oftenIn_fixed h' []).all.congr
  intro O n
  simp [succeeds, left, right]

theorem read (f : Readers) {M X : Oracle} (h : ∀ s, f.succeeds M s ↔ Realizes s X) :
    X ≤ₐ M := by
  have hl := less left_primrec (Primrec.list_length.comp (word_primrec.comp right_primrec))
  have hb := Arith.pure _ (Primrec.eq.comp ((Primrec.list_getD false).comp
    (word_primrec.comp right_primrec) left_primrec) (Primrec.const true))
  have ha := ((hl.and hb).and (f.arith_succeeds.comp _ right_primrec)).ex
  refine of_arith ha (fun _ => M) (fun _ => reduces_refl _) ?_
  intro n
  simp only [left, right, Nat.unpair_pair, h]
  constructor
  · rintro ⟨s, ⟨hl,hb⟩,hs⟩
    exact (hs n hl).symm.trans hb
  · intro hn
    refine ⟨Encodable.encode (initial X (n+1)), ?_⟩
    rw [word_encode]
    have hs := (realizes_initial X X (n+1)).mpr (fun _ _ => rfl)
    have hl : n < (initial X (n+1)).length := by simp
    exact ⟨⟨hl,(hs n hl).trans hn⟩,hs⟩

end Readers
end ArithDegrees.Decoding
