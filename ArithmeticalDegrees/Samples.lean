module

public import ArithmeticalDegrees.Translated

/-!
# Supplying positive and negative arguments

After localizing four reductions on one cylinder, transfer them to
each of three independent coordinates. Finite translations are selected
arithmetically from the even bits of the appropriate coordinate.
-/

@[expose] public section

open Filter hiding join
open OAI.TuringRigidity (Oracle join)
open TT (Z2 prep pre zzero)
open ArithDegrees.Decoding

namespace ArithDegrees.Sampling.Frame

variable (d : Frame)

def four (h : Oracle) : Oracle :=
  join (join (d.A (d.q h)) (d.C (d.q h))) (join (d.A (-d.q h)) (d.C (-d.q h)))

theorem cont_translate (P : Z2) : Continuous (fun x : Z2 => P + scale d.k x) :=
  continuous_const.add (scale_cont d.k)

theorem measurable_A : Measurable d.A := d.hm.comp (d.cont_translate d.P).measurable
theorem measurable_C : Measurable d.C := d.hm.comp (d.cont_translate d.Q).measurable

theorem measurable_four : Measurable d.four := by
  have hn : Measurable (fun x => -d.q x) := continuous_neg.measurable.comp d.hq
  exact mJoin (mJoin (d.measurable_A.comp d.hq) (d.measurable_C.comp d.hq))
    (mJoin (d.measurable_A.comp hn) (d.measurable_C.comp hn))

theorem four_le : ∀ᶠ h in residual Oracle, d.four h ≤ₐ join d.M h := by
  filter_upwards [d.bound] with h hh
  have hq : d.q h ≤ₐ join d.R (d.G h) :=
    hh.trans (join_mono d.leS (ArithmeticallyReducible.refl _))
  have ht (P : Z2) (hp : P ≤ₐ d.R) (x : Z2) (hx : x ≤ₐ join d.R (d.G h)) :
      d.F (P + scale d.k x) ≤ₐ join d.M h := by
    have hk := (plus_le P (scale d.k x)).trans
      ((hp.trans (le_join_left _ _)).join_le ((scale_le _ _).trans hx))
    have he := image_le d.hf hk
    rw [← degree_le_iff, degree_join, d.hf (d.G h), d.hg, d.π.apply_symm_apply] at he
    exact he
  have hn := (neg_le (d.q h)).trans hq
  exact ((ht _ d.leP _ hq).join_le (ht _ d.leQ _ hq)).join_le
    ((ht _ d.leP _ hn).join_le (ht _ d.leQ _ hn))

def Localized (s : List Bool) : Prop :=
  Uniform (fun t => join d.M t) (fun t => d.four (arg s t))

theorem localize_four : ∃ s : List Bool, d.Localized s := by
  have hm (c : Code) : MeasurableSet {h | eval c (join d.M h) = d.four h} :=
    measurableSet_eq_fun ((measurable_eval c).comp (mJoin measurable_const measurable_id))
      d.measurable_four
  obtain ⟨c,U,ho,⟨x,hx⟩,ht⟩ := localize_family hm (d.four_le.mono fun _ h => le_iff_eval.mp h)
  obtain ⟨k,hk⟩ := TT.exists_cyl_subset ho hx
  let s := pre x k
  have hh : ∀ t, arg s t ∈ U := fun t => hk (TT.mem_Ncyl_pre.mp (TT.prep_mem _ _))
  refine ⟨s,?_⟩
  have h := Uniform.refl (fun t => join d.M t)
  have hu := h.first.pair (h.second.apply ((arithmetic_prep s).comp arithmetic_odds))
  apply (hu.apply (eval_arithmetic c)).congr
  exact ((tendsto_residual_of_isOpenMap (continuous_arg s) (open_arg s)).eventually ht).mono
    fun t he => he (hh t)

variable {d} {s : List Bool} {I : Ω → Oracle} {i : ℕ}

theorem Localized.samples (hc : d.Localized s) (hi : Uniform I (fun _ => d.M))
    (ht : Uniform I (coord i)) :
    d.Known I (.point s i) ∧ d.Known I (.neg (.point s i)) := by
  unfold Localized at hc
  have h := (hi.pair ht).bind (hc.pull (coord_cont i) (coord_open i))
  unfold four at h
  exact ⟨⟨hi,h.first.first,h.first.second⟩,⟨hi,h.second.first,h.second.second⟩⟩

theorem known_offset (hi : Uniform I (fun _ => d.M))
    (ht : Uniform I (coord i)) (m : ℕ) :
    d.Known I (.offset m i) ∧ d.Known I (.neg (.offset m i)) := by
  have h := ht.apply arithmetic_evens
  have hr (g : Z2 → Oracle) (hg : ∀ x : Z2, x ≤ₐ d.R → g x ≤ₐ d.M) :
      Uniform I (fun t => g (tag m (TT.evens (coord i t)))) ∧
      Uniform I (fun t => g (-tag m (TT.evens (coord i t)))) := by
    constructor
    · exact h.table m (fun x => g (Z2.of x))
        (fun x => hi.const (hg _ (of_tt ((TT.ttComputable_prep _).ttReducible _))))
    · exact h.table m (fun x => g (-Z2.of x))
        (fun x => hi.const (hg _ ((neg_le _).trans
          (of_tt ((TT.ttComputable_prep _).ttReducible _)))))
  obtain ⟨a,b⟩ := hr d.A (fun _ => d.leA)
  obtain ⟨c,e⟩ := hr d.C (fun _ => d.leC)
  exact ⟨⟨hi,a,c⟩,⟨hi,b,e⟩⟩

def pos (s : List Bool) (m i : ℕ) := Expr.sum (.offset m i) (.point s i)
def neg (s : List Bool) (m i : ℕ) := Expr.sum (.neg (.offset m i)) (.neg (.point s i))

theorem Localized.known (hc : d.Localized s) (hi : Uniform I (fun _ => d.M))
    (ht : Uniform I (coord i)) (m : ℕ) :
    d.Known I (pos s m i) ∧ d.Known I (neg s m i) := by
  obtain ⟨a,b⟩ := hc.samples hi ht
  obtain ⟨c,e⟩ := known_offset hi ht m
  exact ⟨c.add a,e.add b⟩

end ArithDegrees.Sampling.Frame
