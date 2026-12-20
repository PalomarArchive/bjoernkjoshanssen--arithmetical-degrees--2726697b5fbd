module

public import ArithmeticalDegrees.Auxiliary

/-!
# Uniform arithmetic evaluation on residual sets

These operations keep track of a single formula for all arguments in
a residual set. In particular, a reduction involving a finite table is
assembled using finitely many bit tests.
-/

@[expose] public section

open Filter hiding join
open OAI.TuringRigidity (Oracle join)
open OAI.TuringRigidity.UniformArithmetic
open TT.Rigidity (hit localize)

namespace ArithDegrees

theorem arithmetic_join {f g : Oracle → Oracle} (hf : IsArithmetic f)
    (hg : IsArithmetic g) : IsArithmetic (fun X => join (f X) (g X)) :=
  query_at (join_arith (hf.subst (parameter_arith 0)) (hg.subst (parameter_arith 0)))
    (Primrec.const 0) Primrec.id

theorem arithmetic_evens : IsArithmetic TT.evens :=
  (Arith.query 0).comp _ (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)

theorem arithmetic_odds : IsArithmetic TT.odds :=
  (Arith.query 0).comp _ (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1))

theorem arithmetic_prep (s : List Bool) : IsArithmetic (TT.prep s) := by
  have hl := less Primrec.id (Primrec.const s.length)
  have hb := Arith.pure _ (Primrec.eq.comp
    ((Primrec.list_getD false).comp (Primrec.const s) (Primrec.id (α := ℕ))) (Primrec.const true))
  have ht := (Arith.query 0).comp _ (Primrec.nat_sub.comp Primrec.id (Primrec.const s.length))
  apply ((hl.and hb).or (hl.neg.and ht)).congr
  intro O n
  by_cases h : n < s.length <;> simp [TT.prep, h]

/-- Uniform realization of the second family using the first. -/
def Uniform {Ω : Type} [TopologicalSpace Ω] (I Y : Ω → Oracle) : Prop :=
  ∃ f : Oracle → Oracle, IsArithmetic f ∧ ∀ᶠ x in residual Ω, f (I x) = Y x

namespace Uniform

variable {Ω Ω' : Type} [TopologicalSpace Ω] [TopologicalSpace Ω']
  {I A B C : Ω → Oracle}

theorem refl (I : Ω → Oracle) : Uniform I I :=
  ⟨id,Arith.query 0,Eventually.of_forall fun _ => rfl⟩

theorem congr (h : Uniform I A) (he : ∀ᶠ x in residual Ω, A x = B x) : Uniform I B := by
  obtain ⟨f,hf,hg⟩ := h
  exact ⟨f,hf,(hg.and he).mono fun _ h => h.1.trans h.2⟩

theorem apply (h : Uniform I A) {f : Oracle → Oracle} (hf : IsArithmetic f) :
    Uniform I (fun x => f (A x)) := by
  obtain ⟨g,hg,he⟩ := h
  exact ⟨f ∘ g, hf.comp hg, he.mono fun _ e => congrArg f e⟩

theorem pull (h : Uniform I A) {g : Ω' → Ω} (hc : Continuous g) (ho : IsOpenMap g) :
    Uniform (fun x => I (g x)) (fun x => A (g x)) := by
  obtain ⟨f,hf,he⟩ := h
  exact ⟨f,hf,(tendsto_residual_of_isOpenMap hc ho).eventually he⟩

theorem bind (h : Uniform I A) (k : Uniform A B) : Uniform I B := by
  obtain ⟨f,hf,he⟩ := k
  exact (h.apply hf).congr he

theorem pair (h : Uniform I A) (k : Uniform I B) :
    Uniform I (fun x => join (A x) (B x)) := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨g,hg,hk⟩ := k
  refine ⟨_, arithmetic_join hf hg, ?_⟩
  filter_upwards [he,hk] with x hx hy
  rw [hx,hy]

theorem first (h : Uniform I (fun x => join (A x) (B x))) : Uniform I A := by
  apply (h.apply arithmetic_evens).congr
  exact Eventually.of_forall fun x => by simp only [← ojoin_eq, TT.evens_ojoin]

theorem second (h : Uniform I (fun x => join (A x) (B x))) : Uniform I B := by
  apply (h.apply arithmetic_odds).congr
  exact Eventually.of_forall fun x => by simp only [← ojoin_eq, TT.odds_ojoin]

theorem const {M R : Oracle} (h : Uniform I (fun _ => M)) (hr : R ≤ₐ M) :
    Uniform I (fun _ => R) := by
  obtain ⟨c,rfl⟩ := le_iff_eval.mp hr
  exact h.apply (eval_arithmetic c)

theorem branch (h : Uniform I A) (i : ℕ) (k : Bool → Ω → Oracle)
    (hk : ∀ b, Uniform I (k b)) : Uniform I (fun x => k (A x i) x) := by
  obtain ⟨f,hf,he⟩ := h
  choose g hg ht using hk
  let u : Oracle → Oracle := fun R => g (f R i) R
  have ha : IsArithmetic u := by
    have hb := Arith.comp _ hf (Primrec.const i)
    apply ((hb.and (hg true)).or (hb.neg.and (hg false))).congr
    intro O n
    cases h' : f (O 0) i <;> simp [u,h']
  refine ⟨u,ha,?_⟩
  filter_upwards [he, eventually_all.mpr ht] with x hx hxx
  simp only [u, hx, hxx]

theorem table (h : Uniform I A) (k : ℕ) (g : Oracle → Oracle)
    (hg : ∀ s, Uniform I (fun _ => g (TT.prep s TT.zzero))) :
    Uniform I (fun x => g (TT.prep (TT.pre (A x) k) TT.zzero)) := by
  induction k generalizing g with
  | zero =>
    have he (X : Oracle) : TT.pre X 0 = [] := by simp [TT.pre]
    simp only [he]
    exact hg _
  | succ k ih =>
    let G := fun b X => g (TT.prep (TT.pre X k ++ [b]) TT.zzero)
    have hk (b) := ih (G b) (fun _ => hg _)
    refine (h.branch k _ hk).congr (Eventually.of_forall fun x => ?_)
    have he := TT.pre_prep (TT.pre (A x) k) TT.zzero
    rw [TT.length_pre] at he
    simp only [G, he, TT.pre_succ]

end Uniform

/-- A countable Borel cover is constant in its choice of index on a residual
part of some nonempty open set. -/
theorem localize_family {Ω ι : Type} [TopologicalSpace Ω] [BaireSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [Nonempty Ω] [Countable ι]
    {P : ι → Ω → Prop} (hm : ∀ i, MeasurableSet {x | P i x})
    (h : ∀ᶠ x in residual Ω, ∃ i, P i x) :
    ∃ i, ∃ U : Set Ω, IsOpen U ∧ U.Nonempty ∧ ∀ᶠ x in residual Ω, x ∈ U → P i x := by
  have hn : ∃ i, ¬ ∀ᶠ x in residual Ω, x ∈ Set.univ → ¬ P i x := by
    by_contra hn
    obtain ⟨x,_,⟨i,hi⟩,hall⟩ := hit (h.and (eventually_countable_forall.mpr
      (not_exists_not.mp hn))) isOpen_univ Set.univ_nonempty
    exact hall i trivial hi
  obtain ⟨i,hi⟩ := hn
  obtain ⟨U,ho,hne,_,hg⟩ := localize (hm i).baireMeasurableSet isOpen_univ hi
  exact ⟨i,U,ho,hne,hg⟩

end ArithDegrees
