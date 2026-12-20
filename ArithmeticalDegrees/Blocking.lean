module

public import ArithmeticalDegrees.Restraints

/-!
# Eliminating finite restraints from the forcing predicate

A tuple of paths blocks an extension if it meets a newly selected mark.
For fixed tuple length the requirements are clopen tests on a single
packed oracle. Compactness and arithmetic closed choice remove the real
quantifier, including when the tuple is empty.
-/

@[expose] public section

open OAI.TuringRigidity (Oracle)
open OAI.TuringRigidity.UniformArithmetic
open OAI.TuringRigidity.EncodedForcing (word word_primrec)
open OAI.TuringRigidity.ArithmeticJoinSections (realizes_arith)
open OAI.TuringRigidity.ArithmeticCommonRequirement (prefix_arith)
open TT.Rigidity (col pack col_pack)

namespace ArithDegrees.Forcing

def tuple (m : ℕ) (Y : Oracle) : Set Oracle := {Z | ∃ j < m, col j Y = Z}

theorem tuple_side {W Y : Oracle} (h : Y ≤ₐ W) (m : ℕ) : Side W (tuple m Y) := by
  constructor
  · exact (Set.finite_Iio m).image (fun j => col j Y)
  · rintro _ ⟨j,_,rfl⟩
    exact (of_tt (TT.ttReducible_of_isTTFunctional (TT.Rigidity.col_functional j) Y)).trans h

theorem exists_tuple {F : Set Oracle} (hf : F.Finite) : ∃ m Y, F = tuple m Y := by
  classical
  let _ := hf.fintype
  let m := Fintype.card F
  let e : F ≃ Fin m := Fintype.equivFin F
  let a : ℕ → Oracle := fun j => if h : j < m then (e.symm ⟨j,h⟩).val else TT.zzero
  refine ⟨m,pack a,?_⟩
  ext Z
  constructor
  · intro hz
    refine ⟨(e ⟨Z,hz⟩).val,(e ⟨Z,hz⟩).isLt,?_⟩
    rw [col_pack]
    simp [a]
  · rintro ⟨j,hj,rfl⟩
    rw [col_pack]
    simp only [a,dite_eq_left hj]
    exact Subtype.property _

theorem free_tuple_iff (s t m Y) :
    Free s t (tuple m Y) ↔ ∀ i < t.length, s.length ≤ i → t.getD i false = true →
      ∀ j < m, ¬ OnPath i (col j Y) := by
  constructor
  · exact fun h i hi hs ht j hj => h i hs hi ht _ ⟨j,hj,rfl⟩
  · rintro h i hs hi ht _ ⟨j,hj,rfl⟩
    exact h i hi hs ht j hj

theorem clopen_free (s t m) : IsClopen {Y | Free s t (tuple m Y)} := by
  simp only [free_tuple_iff]
  apply clopen_all
  intro i
  by_cases h : s.length ≤ i ∧ t.getD i false = true
  · simp only [h.1,h.2,true_implies]
    apply clopen_all
    intro j
    exact ((clopen_realizes (word (left i))).preimage
      (TT.Rigidity.col_functional j).continuous).compl
  · simp only [← and_imp, h, false_implies, Set.ofPred_true]
    exact isClopen_univ

theorem arith_free {s t m : ℕ → ℕ} (hs : Primrec s) (ht : Primrec t) (hm : Primrec m) :
    Arith (fun O v => Free (word (s v)) (word (t v)) (tuple (m v) (O 0))) := by
  have hcol := column_arith (parameter_arith 0) right_primrec
  have hpath := realizes_arith hcol (left_primrec.comp (right_primrec.comp left_primrec))
    Primrec.id
  have hj := less right_primrec (hm.comp (left_primrec.comp left_primrec))
  have hl := less right_primrec (Primrec.list_length.comp (word_primrec.comp (ht.comp left_primrec)))
  have hi := (less right_primrec
    (Primrec.list_length.comp (word_primrec.comp (hs.comp left_primrec)))).neg
  have hb := arith_get (ht.comp left_primrec) right_primrec
  apply (hl.imp (hi.imp (hb.imp (hj.imp hpath.neg).all))).all.congr
  intro O n
  rw [free_tuple_iff]
  simp only [left,right,OnPath,Nat.unpair_pair,id_eq,not_lt]
  exact Iff.rfl

abbrev StemPredicate := Oracle → ℕ → Stem → Prop
abbrev Effective (U : StemPredicate) :=
  Arith (fun O n => U (O 1) (left n) (word (right n)))

def Excludes (U : StemPredicate) (W : Oracle) (n : ℕ) (s : Stem) (F : Set Oracle) : Prop :=
  ∀ t, s <+: t → U W n t → ¬ Free s t F

def blockTest (U : StemPredicate) (W : Oracle) (n : ℕ) (Y : Oracle) (j : ℕ) : Prop :=
  let s := word (right (left n))
  s <+: word j → U W (left (left n)) (word j) → ¬ Free s (word j) (tuple (right n) Y)

theorem clopen_blockTest (U W n j) : IsClopen {Y | blockTest U W n Y j} := by
  let s := word (right (left n))
  by_cases h : s <+: word j ∧ U W (left (left n)) (word j)
  · simp only [blockTest,show word (right (left n)) = s from rfl,h.1,h.2,true_implies]
    exact (clopen_free s (word j) (right n)).compl
  · have he : {Y | blockTest U W n Y j} = Set.univ := Set.eq_univ_of_forall (fun Y hp hu => (h ⟨hp,hu⟩).elim)
    rw [he]
    exact isClopen_univ

theorem arith_blockTest {U} (hu : Effective U) :
    Arith (fun O v => blockTest U (O 1) (left v) (O 0) (right v)) := by
  have hs := right_primrec.comp (left_primrec.comp left_primrec)
  have hn := left_primrec.comp (left_primrec.comp left_primrec)
  have ha := hu.comp _ (Primrec₂.natPair.comp hn right_primrec)
  apply ((prefix_arith hs right_primrec).imp (ha.imp
    (arith_free hs right_primrec (right_primrec.comp left_primrec)).neg)).congr
  intro O n
  simp only [blockTest,left,right,Nat.unpair_pair]

theorem blockTest_iff (U W n Y) :
    (∀ j, blockTest U W n Y j) ↔
      Excludes U W (left (left n)) (word (right (left n))) (tuple (right n) Y) := by
  constructor
  · intro h t
    simpa only [blockTest,word_encode] using h (Encodable.encode t)
  · exact fun h j => h (word j)

theorem effective_excludes {U} (hu : Effective U) :
    Effective (fun W n s => ∃ F, Side W F ∧ Excludes U W n s F) := by
  have hp := arith_blockTest hu
  apply (arith_compact hp (clopen_blockTest U)).ex.congr
  intro O n
  constructor
  · rintro ⟨m,Y,hy⟩
    have ha := hp.comp _ (Primrec₂.natPair.comp (Primrec.const (Nat.pair n m)) Primrec.id)
    simp only [left,right,Nat.unpair_pair,id_eq] at ha
    obtain ⟨Z,hZ,hb⟩ := closed_choice (P := fun W Y => blockTest U W (Nat.pair n m) Y)
      ha (fun W => clopen_blockTest U W _) (O 1) ⟨Y,hy⟩
    refine ⟨tuple m Z,tuple_side hZ m,?_⟩
    simpa only [left,right,Nat.unpair_pair] using (blockTest_iff _ _ _ _).mp hb
  · rintro ⟨F,hF,h⟩
    obtain ⟨m,Y,rfl⟩ := exists_tuple hF.1
    refine ⟨m,Y,(blockTest_iff _ _ _ _).mpr ?_⟩
    simpa only [left,right,Nat.unpair_pair] using h

end ArithDegrees.Forcing
