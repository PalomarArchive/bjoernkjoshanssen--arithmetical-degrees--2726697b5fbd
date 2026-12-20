module

public import ArithmeticalDegrees.Marks

/-!
# Extending a trace away from finitely many protected paths
-/

@[expose] public section

open Filter Topology
open OAI.TuringRigidity (Oracle)
open OAI.TuringRigidity.FiniteShuffle
open OAI.TuringRigidity.ShuffleRequirements
open OAI.TuringRigidity.UniformArithmetic (left right)
open TT.Rigidity (hit)

namespace ArithDegrees.Forcing

variable {F : Set Oracle} {s : Stem} {S Z : Oracle} {k : ℕ}

theorem agree_initial (h : S ∈ N s F) {T : Oracle} (ha : Agree s.length S T) :
    Realizes s T := fun i hi => (h.1 i hi).trans (ha i hi)

theorem preserves (h : S ∈ N s F) (hk : s.length ≤ k) : N (initial S k) F ⊆ N s F := by
  intro T ht
  have ha := (realizes_initial _ _ _).mp ht.1
  refine ⟨agree_initial h (fun i hi => ha i (hi.trans_le hk)), fun i hi hb => ?_⟩
  by_cases he : i < k
  · exact h.2 i hi ((ha i he).trans hb)
  · exact ht.2 i (by simpa using le_of_not_gt he) hb

theorem fresh (hf : F.Finite) (hz : Z ∉ F) (b : Bool) (k : ℕ) :
    ∃ i ≥ k, color i = b ∧ OnPath i Z ∧ ∀ Y ∈ F, ¬ OnPath i Y := by
  obtain ⟨n,hn⟩ := TT.exists_cyl_subset hf.isClosed.isOpen_compl (X := Z) hz
  have he : ∃ j ≥ k, j.bodd = b := by
    cases b
    · exact ⟨2*k,by omega,by simp⟩
    · exact ⟨2*k+1,by omega,by simp⟩
  obtain ⟨j,hj,hb⟩ := he
  refine ⟨Nat.pair (Encodable.encode (initial Z n)) j,hj.trans (Nat.right_le_pair _ _),?_⟩
  simp only [color,OnPath,left,right,Nat.unpair_pair,word_encode]
  exact ⟨hb,(realizes_initial _ _ _).mpr (fun _ _ => rfl),fun Y hy h =>
    hn (((realizes_initial _ _ _).mp h).symm) hy⟩

def Blank (S : Oracle) (k : ℕ) : Prop := ∀ i ≥ k, S i = false

theorem one_more (hf : F.Finite) (hz : Z ∉ F) (hs : Blank S k) (b : Bool) :
    ∃ (T : Oracle) (m : ℕ), k ≤ m ∧ Blank T m ∧ N (initial T m) F ⊆ N (initial S k) F ∧
      trace T Z m = trace S Z k ++ [b] := by
  obtain ⟨i,hi,hb,ha,hf'⟩ := fresh hf hz b k
  let T := Function.update S i true
  have hsame : Agree i S T := fun j hj => (Function.update_of_ne (ne_of_lt hj) _ _).symm
  have hblank : Blank T (i+1) := by
    intro j hj
    rw [show T j = S j from Function.update_of_ne (by omega) _ _]
    exact hs j (by omega)
  have he : T ∈ N (initial S k) F := by
    refine ⟨(realizes_initial _ _ _).mpr (fun j hj => hsame j (hj.trans_le hi)),?_⟩
    intro j hj hT
    rw [prefix_length] at hj
    by_cases h : j = i
    · exact h.symm ▸ hf'
    · simp [T,h,hs j hj] at hT
  refine ⟨T,i+1,by omega,hblank,preserves he (by simp; omega),?_⟩
  have hflag : flags T Z i = true := (flags_iff _ _ _).mpr ⟨Function.update_self _ _ _, ha⟩
  have ht : trace S Z i = trace S Z k :=
    trace_const _ _ hi (fun j hj _ h => by simpa [hs j hj] using (flags_iff _ _ _).mp h)
  rw [trace_succ,hflag,hb,← trace_agree hsame,ht]
  rfl

theorem extend_trace (hf : F.Finite) (hz : Z ∉ F) (hs : Blank S k) (τ : Stem) :
    ∃ (T : Oracle) (m : ℕ), k ≤ m ∧ N (initial T m) F ⊆ N (initial S k) F ∧
      trace T Z m = trace S Z k ++ τ := by
  induction τ generalizing S k with
  | nil => exact ⟨S,k,le_rfl,Set.Subset.rfl,by simp⟩
  | cons b τ ih =>
    obtain ⟨T,m,hm,ht,he,htr⟩ := one_more hf hz hs b
    obtain ⟨U,n,hn,hu,htr'⟩ := ih ht
    exact ⟨U,n,hm.trans hn,hu.trans he,by rw [htr',htr,List.append_assoc]; rfl⟩

theorem stop {W : Oracle} (hz : Z ≤ₐ W) :
    ∀ᶠ S in generic W, ∃ n, ∀ i ≥ n, flags S Z i ≠ true := by
  apply Task.eventually
  intro s F hf
  have hZ : Side W {Z} := ⟨Set.finite_singleton _,by simpa using hz⟩
  refine ⟨s,_,hf.union hZ,side_mono Set.subset_union_left _,fun T ht => ⟨s.length,?_⟩⟩
  intro i hi h
  obtain ⟨hb,ha⟩ := (flags_iff _ _ _).mp h
  exact ht.2 i hi hb Z (Set.mem_union_right _ rfl) ha

/-- A nearby input can be chosen with its trace unchanged up to k
while its image avoids all current restraints. -/
theorem nearby {G : Oracle → Oracle} {E U : Set Oracle} (he : E ∈ residual Oracle)
    (hg : ContinuousOn G E) (hc : ∀ y, {x | G x = y}.Countable)
    (ho : IsOpen U) {x : Oracle} (hx : x ∈ U ∩ E)
    (hf : F.Finite) (S : Oracle) (k : ℕ) :
    ∃ y ∈ U ∩ E, G y ∉ F ∧ trace S (G y) k = trace S (G x) k := by
  have hcnt : {y | G y ∈ F}.Countable := by
    apply (hf.countable.biUnion (fun z _ => hc z)).mono
    exact fun y hy => Set.mem_iUnion₂.mpr ⟨G y,hy,rfl⟩
  have hn := hg x hx.2 (trace_local S (G x) k)
  obtain ⟨V,hv,ht,hs⟩ := mem_nhdsWithin.mp hn
  obtain ⟨y,⟨hu,hy⟩,hE,hF⟩ := hit (TT.diff_countable_mem_residual he hcnt)
    (ho.inter hv) ⟨x,hx.1,ht⟩
  exact ⟨y,⟨hu,hE⟩,hF,hs ⟨hy,hE⟩⟩

theorem extend_nearby {W : Oracle} {G : Oracle → Oracle} {E U : Set Oracle}
    (he : E ∈ residual Oracle) (hg : ContinuousOn G E) (hc : ∀ y, {x | G x = y}.Countable)
    (ho : IsOpen U) {x : Oracle} (hx : x ∈ U ∩ E) (n : ℕ) (τ : Stem) :
    ∀ᶠ S in generic W, (∀ i ≥ n, flags S (G x) i ≠ true) →
      ∃ y ∈ U ∩ E, ∃ m, trace S (G y) m = trace S (G x) n ++ τ := by
  apply Task.eventually
  intro s F hf
  let S : Oracle := fun i => s.getD i false
  let k := max n s.length
  have hks : s.length ≤ k := le_max_right _ _
  have hkn : n ≤ k := le_max_left _ _
  have hb : Blank S s.length := by
    intro i hi
    simp [S,List.getD,List.getElem?_eq_none hi]
  have hS : S ∈ N s F :=
    ⟨realizes_default s,fun i hi h => by simp [hb i hi] at h⟩
  obtain ⟨y,hy,hf',heq⟩ := nearby he hg hc ho hx hf.1 S k
  obtain ⟨T,m,hm,ht,htr⟩ := extend_trace hf.1 hf' (S := S) (k := k)
    (fun i hi => hb i (hks.trans hi)) τ
  refine ⟨initial T m,F,hf,ht.trans (preserves hS hks),fun R hr hn => ⟨y,hy,m,?_⟩⟩
  have ha := (realizes_initial _ _ _).mp hr.1
  have ha' := (realizes_initial _ _ _).mp (ht hr).1
  rw [← trace_agree ha,htr,heq,trace_agree ha',trace_const R (G x) hkn (fun i hi _ => hn i hi)]

end ArithDegrees.Forcing
