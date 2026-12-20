module

public import ArithmeticalDegrees.Periods

/-!
# Translation tests

Each test asks for agreement of one bit on a nonmeager set in a cylinder.
The maps need only be continuous on a residual set. Neither map needs
an effective description.
-/

@[expose] public section

open Filter Topology
open TT (Z2)
open OAI.TuringRigidity (Oracle)
open OAI.TuringRigidity.ArithmeticPrefixForcing
open OAI.TuringRigidity.ShuffleRequirements
open OAI.TuringRigidity.FiniteShuffle
open OAI.TuringRigidity.EncodedForcing (word)
open OAI.TuringRigidity.UniformArithmetic (left right)
open TT.Rigidity (hit)

namespace ArithDegrees.Decoding

structure Rich (w : Oracle → Z2) (D : Set Oracle) : Prop where
  large : D ∈ residual Oracle
  cont : ContinuousOn w D
  dense : Dense (w '' D)
  somewhere : ∀ U : Set Oracle, IsOpen U → U.Nonempty →
    (interior (closure (w '' (U ∩ D)))).Nonempty

theorem Rich.pull_open {w : Oracle → Z2} {D : Set Oracle} (h : Rich w D)
    {V : Set Z2} (ho : IsOpen V) (hd : Dense V) : ∀ᶠ t in residual Oracle, w t ∈ V := by
  let B := {t | t ∈ D → w t ∈ V}
  have hb : Dense (interior B) := by
    rw [dense_iff_inter_open]
    intro U hu hne
    obtain ⟨x,hx,hv⟩ := hd.inter_open_nonempty _ isOpen_interior (h.somewhere U hu hne)
    obtain ⟨_,hy,t,⟨ht,ht'⟩,rfl⟩ :=
      mem_closure_iff.mp (interior_subset hx) V ho hv
    obtain ⟨W, hw, htw, hs⟩ := mem_nhdsWithin.mp (h.cont t ht' (ho.mem_nhds hy))
    refine ⟨t,ht,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [hw.mem_nhds htw] with s hs'
    exact fun hsd => hs ⟨hs',hsd⟩
  filter_upwards [h.large, residual_of_dense_open isOpen_interior hb] with t ht ht'
  exact (show t ∈ B from interior_subset ht') ht

theorem Rich.pull {w : Oracle → Z2} {D : Set Oracle} (h : Rich w D)
    {V : Set Z2} (hv : V ∈ residual Z2) : ∀ᶠ t in residual Oracle, w t ∈ V := by
  obtain ⟨S,ho,hd,hc,hs⟩ := mem_residual_iff.mp hv
  have : Countable S := hc.to_subtype
  have hg : ∀ᶠ t in residual Oracle, ∀ U : S, w t ∈ U.val :=
    eventually_countable_forall.mpr fun U => h.pull_open (ho _ U.property) (hd _ U.property)
  filter_upwards [hg] with t ht
  exact hs (Set.mem_sInter.mpr fun U hU => ht ⟨U,hU⟩)

theorem Rich.both {w : Oracle → Z2} {D : Set Oracle} (h : Rich w D)
    {A : Set Z2} (ha : A ∈ residual Z2) (z : Z2) :
    ∀ᶠ t in residual Oracle, t ∈ D ∧ w t ∈ A ∧ w t + z ∈ A := by
  have ht : {y : Z2 | y + z ∈ A} ∈ residual Z2 :=
    translate_residual z (P := fun y => y ∈ A) ha
  exact Eventually.and h.large ((h.pull ha).and (h.pull ht))

def test (w : Oracle → Z2) (a : Z2 → Oracle) (j : ℕ) (z : Z2) : Prop :=
  OftenIn (word (left j)) fun t => a (w t + z) (right j) = a (w t) (right j)

theorem test_accepts {w : Oracle → Z2} {D : Set Oracle} (h : Rich w D)
    {a : Z2 → Oracle} {A : Set Z2} (ha : A ∈ residual Z2) (hc : ContinuousOn a A)
    (j : ℕ) : ∀ᶠ z in 𝓝 (0 : Z2), test w a j z := by
  let s := word (left j)
  obtain ⟨t, ht, h₁, h₂, h₃⟩ := hit (h.both ha 0) (realizes_isOpen s) ⟨_, realizes_default s⟩
  obtain ⟨U,V,hu,he,hv,hz,hs⟩ := comparison_patch hc h₂ h₃ (right j)
  obtain ⟨W,hw,htw,hsub⟩ := mem_nhdsWithin.mp (h.cont t h₁ (hu.mem_nhds he))
  filter_upwards [hv.mem_nhds hz] with z hz'
  intro hn
  obtain ⟨u,⟨huw,hus⟩,⟨hd,hu₁,hu₂⟩,hk⟩ := hit ((h.both ha z).and hn)
    (hw.inter (realizes_isOpen s)) ⟨t,htw,ht⟩
  obtain ⟨h₄,h₅⟩ := hs (w u) (hsub ⟨huw,hd⟩) z hz' hu₁ hu₂
  apply hk hus
  rw [h₄, add_zero, h₅]

theorem detects {w : Oracle → Z2} {D : Set Oracle} (h : Rich w D)
    {a : Z2 → Oracle} {A : Set Z2} (ha : A ∈ residual Z2) (hc : ContinuousOn a A)
    (hm : Measurable a) (hf : ∀ x, {y | a y = x}.Countable) :
    DetectsZero (test w a) := by
  refine ⟨test_accepts h ha hc, fun z hn => ?_⟩
  obtain ⟨l,U,V,hu,hne,hv,hz,hs⟩ := separated ha hc (no_period ha hc hm hf hn)
  obtain ⟨_,he,t,ht,rfl⟩ := h.dense.inter_open_nonempty _ hu hne
  obtain ⟨W,hw,hwt,hsub⟩ := mem_nhdsWithin.mp (h.cont t ht (hu.mem_nhds he))
  obtain ⟨n,hcyl⟩ := TT.exists_cyl_subset hw hwt
  refine ⟨Nat.pair (Encodable.encode (initial t n)) l, ?_⟩
  filter_upwards [hv.mem_nhds hz] with v hv'
  simp only [test, left, right, Nat.unpair_pair, word_encode, OftenIn, not_not]
  filter_upwards [h.both ha v] with u h' hr
  exact hs _ (hsub ⟨hcyl (((realizes_initial _ _ _).mp hr).symm), h'.1⟩) _ hv' h'.2.1 h'.2.2

end ArithDegrees.Decoding
