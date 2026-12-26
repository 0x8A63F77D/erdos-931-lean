module
public import Conjectures.Erdos.P931.StrictInteriorTwistedGrid

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
variable {K : Type*} [Field K] [DecidableEq K] {n m : ℕ}

omit [DecidableEq K] in
theorem strictTwistedSpan_mono (H : K[X])
    (U V : Submodule K (StrictShiftIndex n m→K[X])) (h : U≤V) :
    strictTwistedSpan H U≤strictTwistedSpan H V := by
  unfold strictTwistedSpan
  apply Submodule.span_mono
  rintro _ ⟨p,rfl⟩
  exact ⟨⟨p.val,h p.property⟩,rfl⟩

/-- For the actual AP kernel with n+1 layers, lowering the polynomial
degree caps by n loses at least two rational row ranks whenever the
two nonzero spaces are nonstable. The n=3 specialization is exactly
the rank step in the long-late cutoff argument. -/
theorem strictAPKernel_twistedGrowth (k l : ℕ) (d : StrictShiftIndex n m→ℕ)
    (hnU : strictSigmaSpace (strictRatShiftEquiv (algebraMap K (RatFunc K) 2))
      (strictTwistedSpan (strictAPRootPoly k) (strictAPKernel (K:=K) k l d))≠
      strictTwistedSpan (strictAPRootPoly k) (strictAPKernel (K:=K) k l d))
    (hnV : strictSigmaSpace (strictRatShiftEquiv (algebraMap K (RatFunc K) 2))
      (strictTwistedSpan (strictAPRootPoly k) (strictAPKernel (K:=K) k l (fun i=>d i+n)))≠
      strictTwistedSpan (strictAPRootPoly k) (strictAPKernel (K:=K) k l (fun i=>d i+n))) :
    Module.finrank (RatFunc (RatFunc K))
      (strictTwistedSpan (strictAPRootPoly k) (strictAPKernel (K:=K) k l d))+2≤
      Module.finrank (RatFunc (RatFunc K))
        (strictTwistedSpan (strictAPRootPoly k) (strictAPKernel (K:=K) k l (fun i=>d i+n))) := by
  let U := strictAPKernel (K:=K) k l d
  let V := strictAPKernel (K:=K) k l (fun i=>d i+n)
  have hUV : U≤V := strictAPKernel_cap_mono k l d _ (fun i=>Nat.le_add_right _ _)
  let σ := strictRatShiftEquiv (algebraMap K (RatFunc K) 2)
  apply strictSigmaSpace_twoSidedGrowth σ _ _
    (strictTwistedSpan_mono (strictAPRootPoly k) U V hUV) _ _ hnU hnV
  · exact strictTwistedSpan_shift_le (strictAPRootPoly k) 2 (-(k:K)-1) ((k:K)-1)
      (strictAPRootPoly_shift_pos k) U V hUV
      (fun p hp=>strictAPKernel_shift_pos k l d ⟨p,hp⟩)
  · have hs : σ.symm=strictRatShiftEquiv (algebraMap K (RatFunc K) (-2)) := by
      ext f
      change strictRatShift (-(algebraMap K (RatFunc K) 2)) f=
        strictRatShift (algebraMap K (RatFunc K) (-2)) f
      rw [map_neg]
    rw [hs]
    exact strictTwistedSpan_shift_le (strictAPRootPoly k) (-2) ((k:K)+1) (1-(k:K))
      (strictAPRootPoly_shift_neg k) U V hUV
      (fun p hp=>strictAPKernel_shift_neg k l d ⟨p,hp⟩)

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictTwistedSpan_mono
#print axioms Conjectures.Erdos.P931.strictAPKernel_twistedGrowth
