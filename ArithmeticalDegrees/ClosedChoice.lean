module

public import ArithmeticalDegrees.Representation

/-!
# Arithmetic choice for closed classes

Nonemptiness of an intersection of uniformly arithmetic clopen tests
is arithmetic, by finite intersection and category quantification.
A leftmost path through such a class is arithmetic in the same oracle.
-/

@[expose] public section

open Filter Topology
open OAI.TuringRigidity (Oracle reduces_refl)
open OAI.TuringRigidity.UniformArithmetic
open OAI.TuringRigidity.FiniteShuffle
open OAI.TuringRigidity.ShuffleRequirements
open OAI.TuringRigidity.EncodedForcing (word word_primrec)
open OAI.TuringRigidity.ArithmeticJoinSections (default_arith realizes_arith)
open TT.Rigidity (hit)

namespace ArithDegrees.Forcing

theorem clopen_all {Y : Type} [TopologicalSpace Y] {P : Y → ℕ → Prop} (n : ℕ)
    (h : ∀ i, IsClopen {y | P y i}) : IsClopen {y | ∀ i < n, P y i} := by
  have he : {y | ∀ i < n, P y i} = ⋂ i ∈ Finset.range n, {y | P y i} := by ext; simp
  rw [he]
  exact isClopen_biInter_finset fun i _ => h i

theorem clopen_realizes (s : List Bool) : IsClopen {Y : Oracle | Realizes s Y} := by
  refine clopen_all (P := fun (Y : Oracle) i => s.getD i false = Y i) s.length ?_
  intro i
  exact (isClopen_discrete ({b : Bool | s.getD i false = b})).preimage (continuous_apply i)

theorem compact_iff {P : Oracle → ℕ → Prop} (hc : ∀ i, IsClopen {Y | P Y i}) :
    (∃ Y, ∀ i, P Y i) ↔ ∀ m, OftenIn [] fun Y => ∀ i < m, P Y i := by
  constructor
  · rintro ⟨Y,hY⟩ m hn
    obtain ⟨y,hy,he⟩ := hit hn (clopen_all m hc).isOpen ⟨Y,fun i _ => hY i⟩
    exact he (fun _ hi => False.elim ((Nat.not_lt_zero _) hi)) hy
  · intro h
    by_contra hn
    have hd : Disjoint Set.univ (⋂ i, {Y | P Y i}) :=
      Set.disjoint_left.mpr fun Y _ hY => hn ⟨Y,fun i => Set.mem_iInter.mp hY i⟩
    obtain ⟨I,hI⟩ := isCompact_univ.elim_finite_subfamily_closed _ (fun i => (hc i).isClosed) hd
    apply h (I.sup id + 1)
    exact Eventually.of_forall fun Y _ hY => Set.disjoint_left.mp hI (Set.mem_univ Y)
      (Set.mem_iInter₂.mpr fun i hi => hY i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)))

/-- Index v is an arbitrary tuple of number parameters. -/
theorem arith_compact {P : Oracle → ℕ → Oracle → ℕ → Prop}
    (hp : Arith (fun O v => P (O 1) (left v) (O 0) (right v)))
    (hc : ∀ W n i, IsClopen {Y | P W n Y i}) :
    Arith (fun O n => ∃ Y, ∀ i, P (O 1) n Y i) := by
  have h := (less right_primrec (right_primrec.comp left_primrec)).imp
    (hp.comp _ (Primrec₂.natPair.comp (left_primrec.comp left_primrec) right_primrec))
  apply (arith_oftenIn_fixed h.all []).all.congr
  intro O n
  rw [compact_iff (hc _ _)]
  simp [left, right]

/-- Viability of finite prefixes. -/
def viable (K : Oracle → Set Oracle) (W : Oracle) (s : List Bool) : Prop :=
  ∃ Y ∈ K W, Realizes s Y

theorem arith_viable {P : Oracle → Oracle → ℕ → Prop}
    (hp : Arith (fun O i => P (O 1) (O 0) i))
    (hc : ∀ W i, IsClopen {Y | P W Y i}) :
    Arith (fun O n => viable (fun W => {Y | ∀ i, P W Y i}) (O 1) (word n)) := by
  let R := fun W n Y i => Realizes (word n) Y ∧ P W Y i
  have ha := (realizes_arith (parameter_arith 0) left_primrec (Primrec.const 0)).and
    (hp.comp _ right_primrec)
  apply (arith_compact (P := R) ha (fun W n i => (clopen_realizes _).inter (hc W i))).congr
  intro O n
  exact ⟨fun ⟨Y,h⟩ => ⟨Y,fun i => (h i).2,(h 0).1⟩,
    fun ⟨Y,h,k⟩ => ⟨Y,fun i => ⟨k,h i⟩⟩⟩

def Best (K : Set Oracle) (n : ℕ) (X : Oracle) : Prop :=
  ∀ Y ∈ K, ∀ i < n, Agree i X Y → X i = true → Y i = true

theorem best_exists {K : Set Oracle} (hk : K.Nonempty) (n : ℕ) :
    ∃ X ∈ K, Best K n X := by
  induction n with
  | zero => exact ⟨hk.choose,hk.choose_spec,fun _ _ _ hi => by omega⟩
  | succ n ih =>
    obtain ⟨X,hX,h⟩ := ih
    by_cases he : ∃ Y ∈ K, Agree n X Y ∧ Y n = false
    · obtain ⟨Y,hY,ha,hb⟩ := he
      refine ⟨Y,hY,fun Z hz i hi hag ht => ?_⟩
      by_cases hl : i = n
      · simp [hl,hb] at ht
      have hin : i < n := by omega
      exact h Z hz i hin (fun j hj => (ha j (hj.trans hin)).trans (hag j hj))
        ((ha i hin).trans ht)
    · refine ⟨X,hX,fun Z hz i hi hag ht => ?_⟩
      by_cases hl : i = n
      · subst i
        exact Bool.eq_true_of_not_eq_false (fun h' => he ⟨Z,hz,hag,h'⟩)
      exact h Z hz i (by omega) hag ht

theorem best_agree {K : Set Oracle} {n m : ℕ} {X Y : Oracle}
    (hx : X ∈ K) (hy : Y ∈ K) (hX : Best K n X) (hY : Best K m Y) :
    ∀ i < n, i < m → X i = Y i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hin him
    have h : Agree i X Y := fun j hj => ih j hj (hj.trans hin) (hj.trans him)
    exact Bool.eq_iff_iff.mpr ⟨hX Y hy i hin h,hY X hx i him (fun j hj => (h j hj).symm)⟩

def BestWord (K : Oracle → Set Oracle) (W : Oracle) (n : ℕ) (s : List Bool) : Prop :=
  n < s.length ∧ s.getD n false = true ∧ viable K W s ∧
    ∀ t : List Bool, viable K W t → ∀ i, i ≤ n → i < t.length →
      (∀ j < i, s.getD j false = t.getD j false) → s.getD i false = true → t.getD i false = true

theorem best_word_iff (K : Oracle → Set Oracle) (W : Oracle) (n : ℕ) :
    (∃ s, BestWord K W n s) ↔ ∃ X ∈ K W, Best (K W) (n+1) X ∧ X n = true := by
  constructor
  · rintro ⟨s,hs,hb,⟨X,hx,hr⟩,h⟩
    refine ⟨X,hx,?_,(hr n hs).symm.trans hb⟩
    intro Y hy i hi ha ht
    have ht' := (realizes_initial Y Y (i+1)).mpr (fun _ _ => rfl)
    have hl : i < (initial Y (i+1)).length := by simp
    have hi' := Nat.le_of_lt_succ hi
    apply (ht' i hl).symm.trans
    exact h _ ⟨Y,hy,ht'⟩ i hi' hl (fun j hj =>
      (hr j (hj.trans (lt_of_le_of_lt hi' hs))).trans ((ha j hj).trans
        (ht' j (hj.trans hl)).symm)) ((hr i (lt_of_le_of_lt hi' hs)).trans ht)
  · rintro ⟨X,hx,h,ht⟩
    have hr := (realizes_initial X X (n+1)).mpr (fun _ _ => rfl)
    have hl : n < (initial X (n+1)).length := by simp
    refine ⟨_,hl,(hr n hl).trans ht,⟨X,hx,hr⟩,?_⟩
    rintro t ⟨Y,hy,hY⟩ i hi hi' ha hb
    have hlt := lt_of_le_of_lt hi hl
    exact (hY i hi').trans (h Y hy i (Nat.lt_succ_of_le hi)
      (fun j hj => (hr j (hj.trans hlt)).symm.trans ((ha j hj).trans (hY j (hj.trans hi'))))
      ((hr i hlt).symm.trans hb))


theorem arith_get {s i : ℕ → ℕ} (hs : Primrec s) (hi : Primrec i) :
    Arith (fun _ n => (word (s n)).getD (i n) false = true) :=
  query_at (default_arith hs) Primrec.id hi

theorem arith_agree {s t i : ℕ → ℕ} (hs : Primrec s) (ht : Primrec t) (hi : Primrec i) :
    Arith (fun _ n => ∀ j < i n, (word (s n)).getD j false = (word (t n)).getD j false) := by
  have h := (arith_get (hs.comp left_primrec) right_primrec).iff
    (arith_get (ht.comp left_primrec) right_primrec)
  apply ((less right_primrec (hi.comp left_primrec)).imp h).all.congr
  intro O n
  simp only [left, right, Nat.unpair_pair, ← Bool.eq_iff_iff]

theorem arith_best {K : Oracle → Set Oracle}
    (hv : Arith (fun O n => viable K (O 1) (word n))) :
    Arith (fun O n => ∃ s, BestWord K (O 1) n s) := by
  -- The arguments on the innermost line are (((n,s),t),i).
  have hn := left_primrec.comp (left_primrec.comp left_primrec)
  have hs := right_primrec.comp (left_primrec.comp left_primrec)
  have ht := right_primrec.comp left_primrec
  have h := (less hn right_primrec).neg.imp <|
    (less right_primrec (Primrec.list_length.comp (word_primrec.comp ht))).imp <|
    (arith_agree hs ht right_primrec).imp <|
    (arith_get hs right_primrec).imp (arith_get ht right_primrec)
  have hu := ((hv.comp _ right_primrec).imp h.all).all
  have hl := less left_primrec (Primrec.list_length.comp (word_primrec.comp right_primrec))
  apply (hl.and ((arith_get right_primrec left_primrec).and ((hv.comp _ right_primrec).and hu))).ex.congr
  intro O n
  simp only [left,right,Nat.unpair_pair,not_lt]
  constructor
  · rintro ⟨m,hm,hb,hv',hh⟩
    refine ⟨word m,hm,hb,hv',fun t => ?_⟩
    simpa only [word_encode] using hh (Encodable.encode t)
  · rintro ⟨s,hs',hb,hv',hh⟩
    refine ⟨Encodable.encode s,?_⟩
    rw [word_encode]
    exact ⟨hs',hb,hv',fun n => hh (word n)⟩

theorem closed_choice {P : Oracle → Oracle → ℕ → Prop}
    (hp : Arith (fun O i => P (O 1) (O 0) i))
    (hc : ∀ W i, IsClopen {Y | P W Y i}) (W : Oracle)
    (hne : ∃ Y, ∀ i, P W Y i) : ∃ Y, Y ≤ₐ W ∧ ∀ i, P W Y i := by
  let K := fun W => {Y | ∀ i, P W Y i}
  choose f hf hb using best_exists (K := K W) hne
  let Y : Oracle := fun n => f (n+1) n
  have ha : Y ≤ₐ W := by
    refine of_arith (arith_best (arith_viable hp hc)) (fun _ => W) (fun _ => reduces_refl _) ?_
    intro n
    rw [best_word_iff]
    exact ⟨fun ⟨X,hx,hb',ht⟩ => (best_agree hx (hf (n+1)) hb' (hb (n+1)) n
      (by omega) (by omega)).symm.trans ht, fun h => ⟨_,hf _,hb _,h⟩⟩
  refine ⟨Y,ha,fun i => ?_⟩
  by_contra hn
  obtain ⟨k,hk⟩ := TT.exists_cyl_subset (hc W i).isClosed.isOpen_compl (X := Y) hn
  exact hk (show f k ∈ TT.cyl Y k from fun j hj =>
    best_agree (hf k) (hf (j+1)) (hb k) (hb _) j hj (by omega)) (hf k i)

end ArithDegrees.Forcing
