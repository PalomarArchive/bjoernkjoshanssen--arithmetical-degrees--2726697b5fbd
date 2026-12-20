module

public import ArithmeticalDegrees.Uniform

/-!
# Sampling the whole 2-adic group from a local range

Restrict to a cylinder of arguments. A finite table of translations
recovers a dense range on the full group. The even bits of the new
argument select a translation and the odd bits give the original sample.
-/

@[expose] public section

open Filter hiding join
open Topology
open TT (Z2 prep pre zzero dropF Ncyl evens odds)
open OAI.TuringRigidity (Oracle join)
open ArithDegrees.Decoding

namespace ArithDegrees

def joinHomeo : (Oracle × Oracle) ≃ₜ Oracle where
  toFun p := join p.1 p.2
  invFun x := (evens x, odds x)
  left_inv := by intro p; simp [← ojoin_eq]
  right_inv := by intro x; simp [← ojoin_eq, TT.ojoin_evens_odds]
  continuous_toFun := continuous_join
  continuous_invFun := (continuous_pi fun _ => continuous_apply _).prodMk
    (continuous_pi fun _ => continuous_apply _)

theorem drop_prep (s : List Bool) (X : Oracle) : dropF s.length (prep s X) = X := by
  funext i
  simp [dropF, TT.prep_ge _ _ (Nat.le_add_left _ _)]

theorem open_prep (s : List Bool) : IsOpenMap (prep s) := by
  intro U hu
  have h : prep s '' U = Ncyl s ∩ dropF s.length ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨X,hX,rfl⟩
      exact ⟨TT.prep_mem _ _, by simpa only [Set.mem_preimage, drop_prep]⟩
    · rintro ⟨hx,hy⟩
      exact ⟨_,hy,(TT.eq_prep_of_mem hx).symm⟩
  rw [h]
  exact (TT.isOpen_Ncyl _).inter (hu.preimage (TT.isTTFunctional_dropF _).continuous)

namespace Sampling

def scale (k : ℕ) (x : Z2) : Z2 := Z2.of (prep (List.replicate k false) x)

theorem scale_low (k : ℕ) (x : Z2) : TT.LowZero k (scale k x) := TT.lowZero_prep_rep _ _

theorem scale_inj (k : ℕ) : Function.Injective (scale k) := by
  intro x y he
  have h := congrArg (dropF (List.replicate k false).length) he
  exact (drop_prep _ _).symm.trans (h.trans (drop_prep _ _))

theorem scale_cont (k : ℕ) : Continuous (scale k) :=
  (TT.isTTFunctional_prep (List.replicate k false)).continuous

theorem scale_open (k : ℕ) : IsOpenMap (scale k) := open_prep _

theorem scale_succ (k : ℕ) (x : Z2) : scale (k+1) x = scale k x + scale k x := by
  rw [Z2.add_self]
  funext i
  cases i with
  | zero => exact scale_low (k+1) x 0 (by omega)
  | succ i => exact congrFun (TT.shift_prep_rep_succ k x) i

theorem scale_zero (k : ℕ) : scale k 0 = 0 := by
  induction k with
  | zero => funext i; simp [scale, prep, Z2.zero_def, TT.zzero]
  | succ k ih => rw [scale_succ, ih, add_zero]

theorem scale_add (k : ℕ) (x y : Z2) : scale k (x+y) = scale k x + scale k y := by
  induction k with
  | zero =>
    have h (z : Z2) : scale 0 z = z := by funext i; simp [scale,prep]
    rw [h,h,h]
  | succ k ih => rw [scale_succ,scale_succ,scale_succ,ih]; abel

def tag (m : ℕ) (X : Oracle) : Z2 := Z2.of (prep (pre X m) zzero)

theorem tag_const (m : ℕ) (X : Oracle) : ∀ᶠ Y in 𝓝 X, tag m Y = tag m X := by
  filter_upwards [(TT.isOpen_Ncyl (pre X m)).mem_nhds (show X ∈ Ncyl (pre X m) from TT.mem_Ncyl_pre.mpr (fun _ _ => rfl))]
    with Y h
  exact congrArg (fun s => Z2.of (prep s zzero)) (TT.mem_Ncyl_pre.mp h |> TT.pre_eq_iff.mpr)

theorem continuous_tag (m : ℕ) : Continuous (tag m) := by
  apply continuous_iff_continuousAt.mpr
  intro X
  exact tendsto_const_nhds.congr' ((tag_const m X).mono (fun _ h => h.symm))

theorem remainder (y x : Z2) (m : ℕ) : y - tag m (y-x) ∈ TT.cyl x m := by
  let t := Z2.of (prep (List.replicate m false) (dropF m (y-x)))
  have h : tag m (y-x) + t = y-x := by
    have hs := TT.prep_add_prep (pre (y-x) m) (dropF m (y-x))
    rw [TT.length_pre] at hs
    have he := TT.eq_prep_of_mem (τ := pre (y-x) m) (X := y-x) (TT.mem_Ncyl_pre.mpr (fun _ _ => rfl))
    rw [TT.length_pre] at he
    exact hs.trans he.symm
  have eq : y - tag m (y-x) = x + t := by
    rw [show tag m (y-x) = y - x - t from eq_sub_of_add_eq h]
    abel
  rw [eq]
  exact fun _ hi => Z2.add_low (T := t) (TT.lowZero_prep_rep _ _) x hi

def arg (s : List Bool) (t : Oracle) := prep s (odds t)

theorem continuous_arg (s : List Bool) : Continuous (arg s) :=
  (TT.isTTFunctional_prep s).continuous.comp joinHomeo.symm.continuous.snd

theorem open_arg (s : List Bool) : IsOpenMap (arg s) :=
  (open_prep s).comp (isOpenMap_snd.comp joinHomeo.symm.isOpenMap)

def spread (q : Oracle → Z2) (s : List Bool) (m : ℕ) (t : Oracle) : Z2 :=
  tag m (evens t) + q (arg s t)

theorem spread_dense {q : Oracle → Z2} {D : Set Oracle} {s : List Bool} {m : ℕ}
    {x : Z2} (hs : TT.cyl x m ⊆ closure (q '' (Ncyl s ∩ D))) :
    Dense (spread q s m '' (arg s ⁻¹' D)) := by
  intro y
  let r := (y - x : Z2)
  let f := Homeomorph.addLeft (tag m r)
  have h := image_closure_subset_closure_image f.continuous
    (Set.mem_image_of_mem f (hs (remainder y x m)))
  rw [show f (y - tag m (y-x)) = y from add_sub_cancel _ _] at h
  apply closure_mono _ h
  rintro _ ⟨_,⟨z,⟨hz,hd⟩,rfl⟩,rfl⟩
  refine ⟨TT.ojoin r (dropF s.length z), ?_, ?_⟩
  · simpa only [Set.mem_preimage, arg, TT.odds_ojoin, ← TT.eq_prep_of_mem hz]
  · simp only [spread, arg, TT.odds_ojoin, TT.evens_ojoin, ← TT.eq_prep_of_mem hz]
    rfl

theorem rich_spread {q : Oracle → Z2} {D : Set Oracle} (hq : LocalRange q D)
    (s : List Bool) : ∃ m, Rich (spread q s m) (arg s ⁻¹' D) := by
  obtain ⟨x,hx⟩ := hq.somewhere _ (TT.isOpen_Ncyl s) ⟨_,TT.prep_mem s zzero⟩
  obtain ⟨m,hm⟩ := TT.exists_cyl_subset isOpen_interior hx
  refine ⟨m, tendsto_residual_of_isOpenMap (continuous_arg s) (open_arg s) hq.large,
    ((continuous_tag m).comp joinHomeo.symm.continuous.fst).continuousOn.add
      (hq.cont.comp (continuous_arg s).continuousOn (fun _ h => h)),
    spread_dense (x := x) (hm.trans interior_subset), ?_⟩
  rintro U hu ⟨t,ht⟩
  have he := ((joinHomeo.symm.continuous.fst.tendsto t).eventually (tag_const m (evens t)))
  obtain ⟨V,hv,ho,htv⟩ := mem_nhds_iff.mp (inter_mem (hu.mem_nhds ht) he)
  let f := Homeomorph.addLeft (tag m (evens t))
  let B := q '' ((arg s '' V) ∩ D)
  have hb : (interior (closure B)).Nonempty :=
    hq.somewhere _ (open_arg s V ho) ⟨_,t,htv,rfl⟩
  have hs : f '' B ⊆ spread q s m '' (U ∩ arg s ⁻¹' D) := by
    rintro _ ⟨_,⟨_,⟨⟨v,hv',rfl⟩,hd⟩,rfl⟩,rfl⟩
    refine ⟨v,⟨(hv hv').1,hd⟩,?_⟩
    change tag m (evens v) + _ = _
    rw [show tag m (evens v) = tag m (evens t) from (hv hv').2]
    rfl
  have hsub : f '' interior (closure B) ⊆ interior (closure (spread q s m '' (U ∩ arg s ⁻¹' D))) :=
    interior_maximal ((Set.image_mono interior_subset).trans
      ((image_closure_subset_closure_image f.continuous).trans (closure_mono hs)))
      (f.isOpenMap _ isOpen_interior)
  exact (hb.image f).mono hsub

end Sampling
end ArithDegrees
