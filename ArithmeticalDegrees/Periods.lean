module

public import ArithmeticalDegrees.Criterion

/-!
# No nonzero generic translation period

The generic periods form a closed group. If one were nonzero, repeated
doubling would give nonzero periods converging to zero, so there would
be no isolated period. Kuratowski–Ulam and the countable fibers then
give a contradiction, without needing a classification of closed subgroups.
-/

@[expose] public section

open Filter Topology
open TT (Z2)
open OAI.TuringRigidity (Oracle)
open TT.Rigidity (hit)

namespace ArithDegrees.Decoding

scoped instance : MeasurableSpace Z2 := inferInstanceAs (MeasurableSpace Oracle)
scoped instance : BorelSpace Z2 := inferInstanceAs (BorelSpace Oracle)

def Period (a : Z2 → Oracle) (z : Z2) : Prop :=
  ∀ᶠ y in residual Z2, a (y + z) = a y

theorem translate_residual (z : Z2) {P : Z2 → Prop} (h : ∀ᶠ y in residual Z2, P y) :
    ∀ᶠ y in residual Z2, P (y + z) :=
  (tendsto_residual_of_isOpenMap (Homeomorph.addRight z).continuous
    (Homeomorph.addRight z).isOpenMap).eventually h

theorem Period.add {a : Z2 → Oracle} {z v : Z2} (h : Period a z) (k : Period a v) :
    Period a (z + v) := by
  unfold Period at *
  filter_upwards [h, translate_residual z k] with y hy hv
  rw [← add_assoc, hv, hy]

/-- At a point of relative continuity, the indicated bit is fixed on
the intersection of the domain with an ambient open neighbourhood. -/
theorem bit_patch {a : Z2 → Oracle} {D : Set Z2} (ha : ContinuousOn a D)
    {y : Z2} (hy : y ∈ D) (l : ℕ) :
    ∃ V : Set Z2, IsOpen V ∧ y ∈ V ∧ ∀ t ∈ V, t ∈ D → a t l = a y l := by
  have h := ha y hy (((isOpen_discrete ({a y l} : Set Bool)).preimage
    (continuous_apply l)).mem_nhds (show a y l ∈ ({a y l} : Set Bool) from rfl))
  obtain ⟨V,ho,he,hs⟩ := mem_nhdsWithin.mp h
  exact ⟨V,ho,he,fun t ht hd => hs ⟨ht,hd⟩⟩

theorem comparison_patch {a : Z2 → Oracle} {D : Set Z2} (ha : ContinuousOn a D)
    {y z : Z2} (hy : y ∈ D) (hz : y + z ∈ D) (l : ℕ) :
    ∃ U V : Set Z2, IsOpen U ∧ y ∈ U ∧ IsOpen V ∧ z ∈ V ∧
      ∀ u ∈ U, ∀ v ∈ V, u ∈ D → u + v ∈ D →
        a (u+v) l = a (y+z) l ∧ a u l = a y l := by
  obtain ⟨A, ha₁, ha₂, ha₃⟩ := bit_patch ha hy l
  obtain ⟨B, hb₁, hb₂, hb₃⟩ := bit_patch ha hz l
  obtain ⟨U,V,hu,hv,he,hf,hs⟩ :=
    isOpen_prod_iff.mp (hb₁.preimage continuous_add) y z hb₂
  exact ⟨U ∩ A, V, hu.inter ha₁, ⟨he,ha₂⟩, hv, hf, fun u h v k hd hd' =>
    ⟨hb₃ (u+v) (hs (show (u,v) ∈ U ×ˢ V from ⟨h.1,k⟩)) hd', ha₃ u h.2 hd⟩⟩

theorem separated {a : Z2 → Oracle} {D : Set Z2} (hd : D ∈ residual Z2)
    (ha : ContinuousOn a D) {z : Z2} (hz : ¬ Period a z) :
    ∃ l : ℕ, ∃ U V : Set Z2, IsOpen U ∧ U.Nonempty ∧ IsOpen V ∧ z ∈ V ∧
      ∀ u ∈ U, ∀ v ∈ V, u ∈ D → u + v ∈ D → a (u+v) l ≠ a u l := by
  have hg : ∀ᶠ y in residual Z2, y ∈ D := hd
  have he : ∃ y, y ∈ D ∧ y + z ∈ D ∧ a (y + z) ≠ a y := by
    by_contra hn
    apply hz
    filter_upwards [hg, translate_residual z hg] with y hy hy'
    exact by_contra fun h => hn ⟨y,hy,hy',h⟩
  obtain ⟨y,hy,hz',hne⟩ := he
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hne
  obtain ⟨U,V,hu,he,hv,hf,hs⟩ := comparison_patch ha hy hz' l
  refine ⟨l,U,V,hu,⟨y,he⟩,hv,hf,fun u h v k h₁ h₂ => ?_⟩
  obtain ⟨h₃,h₄⟩ := hs u h v k h₁ h₂
  rwa [h₃,h₄]

theorem closed_periods {a : Z2 → Oracle} {D : Set Z2} (hd : D ∈ residual Z2)
    (ha : ContinuousOn a D) : IsClosed {z | Period a z} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro z hz
  obtain ⟨l,U,V,hu,hne,hv,hz',hs⟩ := separated hd ha hz
  refine ⟨V, ?_, hv, hz'⟩
  intro v hv' hp
  have hg : ∀ᶠ y in residual Z2, y ∈ D := hd
  obtain ⟨y,hy,h₁,h₂,h₃⟩ := hit (hg.and ((translate_residual v hg).and hp)) hu hne
  exact hs y hy v hv' h₁ h₂ (congrFun h₃ l)


theorem small_period {a : Z2 → Oracle} {z : Z2} (hp : Period a z) (hne : z ≠ 0)
    (k : ℕ) : ∃ u : Z2, Period a u ∧ u ≠ 0 ∧ TT.LowZero k u := by
  induction k with
  | zero => exact ⟨z,hp,hne,fun _ h => by omega⟩
  | succ k ih =>
    obtain ⟨u, hu, hn, hl⟩ := ih
    refine ⟨u + u, hu.add hu, fun h => hn ?_, ?_⟩
    · rw [Z2.add_self] at h
      funext i
      simpa [TT.cons, Z2.zero_def, TT.zzero] using congrFun h (i + 1)
    · rw [Z2.add_self]
      exact TT.lowZero_cons hl

theorem dense_other_periods {a : Z2 → Oracle} {z : Z2}
    (hp : Period a z) (hne : z ≠ 0) (h : {u // Period a u}) :
    Dense ({h}ᶜ : Set {u // Period a u}) := by
  rw [dense_iff_inter_open]
  rintro U ho ⟨x, hx⟩
  by_cases he : x = h
  · subst x
    obtain ⟨V, hv, rfl⟩ := isOpen_induced_iff.mp ho
    have he : IsOpen {t : Z2 | h.val + t ∈ V} :=
      hv.preimage (continuous_const.add continuous_id)
    have hh : h.val + 0 ∈ V := by rw [add_zero]; exact hx
    obtain ⟨k,hk⟩ := TT.exists_cyl_subset he (X := (0 : Z2)) hh
    obtain ⟨u, hu, hn, hl⟩ := small_period hp hne k
    refine ⟨⟨_,h.property.add hu⟩,hk hl,?_⟩
    intro eq
    have heq : h.val + u = h.val := congrArg Subtype.val eq
    exact hn (add_left_cancel (heq.trans (add_zero h.val).symm))
  · exact ⟨x,hx,he⟩

theorem no_period {a : Z2 → Oracle} {D : Set Z2} (hd : D ∈ residual Z2)
    (ha : ContinuousOn a D) (hm : Measurable a) (hc : ∀ x, {y | a y = x}.Countable)
    {z : Z2} (hne : z ≠ 0) : ¬ Period a z := by
  intro hp
  let H := {u : Z2 | Period a u}
  let : CompactSpace H := isCompact_iff_compactSpace.mp (closed_periods hd ha).isCompact
  let : Nonempty H := ⟨⟨z,hp⟩⟩
  have he : ∀ᶠ p in residual (H × Z2), a (p.2 + p.1.val) = a p.2 := by
    have h : Continuous (fun p : H × Z2 => p.2 + p.1.val) :=
      continuous_snd.add (continuous_subtype_val.comp continuous_fst)
    exact residual_of_sections (P := fun t : H => fun y => a (y + t.val) = a y)
      (measurableSet_eq_fun (hm.comp h.measurable) (hm.comp measurable_snd)).baireMeasurableSet
      (Eventually.of_forall fun t => t.property)
  have hf : ∀ᶠ y in residual Z2, ∀ᶠ t in residual H, a (y + t.val) = a y := by
    let e := Homeomorph.prodComm Z2 H
    exact residual_sections ((tendsto_residual_of_isOpenMap e.continuous e.isOpenMap).eventually he)
  obtain ⟨y, _, hy⟩ := hit hf isOpen_univ Set.univ_nonempty
  let S := {t : H | a (y + t.val) = a y}
  have hs : S.Countable :=
    (hc (a y)).preimage (f := fun t : H => y + t.val)
      (fun _ _ eq => Subtype.ext (add_left_cancel eq))
  have hg : (⋂ t ∈ S, ({t}ᶜ : Set H)) ∈ residual H :=
    (countable_bInter_mem hs).mpr fun t _ => residual_of_dense_open
      isClosed_singleton.isOpen_compl (dense_other_periods hp hne t)
  obtain ⟨t, _, ht, ht'⟩ := hit (hy.and hg) isOpen_univ Set.univ_nonempty
  exact Set.mem_iInter₂.mp ht' t ht rfl

end ArithDegrees.Decoding
