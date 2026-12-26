module
public import Erdos931.Geometry.Comparable.ComparableDoublePoleOriginal
public import Erdos931.Bounds.Upper.UpperEndpointProjectiveShift

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial LowerEndpoint UpperEndpoint ProjectiveTransport TripleProjective

/-- A finite value really is a positive order of the shifted function at
the given finite parameter, including at a nonpolar unrecentered chart. -/
theorem comparableFiniteValue_order (f : RatFunc ℂ) (z c : ℂ)
    (hf : ∀ d : ℂ,f≠RatFunc.C d) :
    0<pOrder (some z) (f-RatFunc.C c) ↔
      f.denom.eval z≠0 ∧ normalizedMapAt f z=c := by
  let p := f.num-C c*f.denom
  have hq := RatFunc.algebraMap_ne_zero f.denom_ne_zero
  have e : f-RatFunc.C c =
      algebraMap ℂ[X] (RatFunc ℂ) p/algebraMap ℂ[X] (RatFunc ℂ) f.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom f]
    rw [show p=f.num-C c*f.denom by rfl,map_sub,map_mul,RatFunc.algebraMap_C,sub_div,
      mul_div_cancel_right₀ _ hq]
  have hp : p≠0 := by
    intro he
    rw [he,map_zero,zero_div,sub_eq_zero] at e
    exact hf c e
  rw [e,pOrder_div _ (RatFunc.algebraMap_ne_zero hp) hq,pOrder_poly,pOrder_poly]
  change (0:ℤ)<(rootMultiplicity z p:ℤ)-rootMultiplicity z f.denom ↔ _
  have hev : p.eval z=f.num.eval z-c*f.denom.eval z := by
    simp only [p,eval_sub,eval_mul,eval_C]
  constructor
  · intro h
    have hm : 0<rootMultiplicity z p := by omega
    have h0 : p.eval z=0 := (rootMultiplicity_pos hp).mp hm
    have hd : f.denom.eval z≠0 := by
      intro hz
      apply not_both_eval_zero f z _ hz
      rw [hev,hz,mul_zero,sub_zero] at h0
      exact h0
    refine ⟨hd,?_⟩
    unfold normalizedMapAt
    apply (div_eq_iff hd).mpr
    rw [hev,sub_eq_zero] at h0
    exact h0
  · rintro ⟨hd,hc⟩
    have h0 : p.eval z=0 := by
      rw [hev,sub_eq_zero]
      exact (div_eq_iff hd).mp hc
    have hm := (rootMultiplicity_pos hp).mpr h0
    have hm0 : rootMultiplicity z f.denom=0 :=
      rootMultiplicity_eq_zero (show ¬ f.denom.IsRoot z from hd)
    rw [hm0]
    omega

/-- At actual projective points, retain nonoverlap and both positive
starts escaping every prescribed bounded interval. -/
@[expose] def comparableProjectiveEscape (f g : RatFunc ℂ) (k : ℕ) : Prop :=
  ∀ K : ℝ, ∃ P : Point ℂ,∃ u v : ℝ,
    0<u ∧ K<u ∧ u+k≤v ∧
      0<pOrder P (f-RatFunc.C (u:ℂ)) ∧
      0<pOrder P (g-RatFunc.C (v:ℂ))

/-- If a real coordinate chart places a pole at infinity, every escaping
finite value in the projective model has a genuine finite evaluation. -/
theorem comparableProjectiveEscape_finite (f g : RatFunc ℂ) (k : ℕ)
    (hf : ∀ c : ℂ,f≠RatFunc.C c) (hg : ∀ c : ℂ,g≠RatFunc.C c)
    (hinf : pOrder none f<0) (h : comparableProjectiveEscape f g k) :
    comparableOriginalEscape f g k := by
  intro K
  obtain ⟨P,u,v,hu,hK,huv,hU,hV⟩ := h K
  cases P with
  | none =>
    have he := affine_polePart (1:ℂ) (-(u:ℂ)) one_ne_zero f hf none
    have e : affine 1 (-(u:ℂ)) f=f-RatFunc.C (u:ℂ) := by simp [affine,sub_eq_add_neg]
    rw [e,polePart,polePart] at he
    omega
  | some z =>
    obtain ⟨hd,hval⟩ := (comparableFiniteValue_order f z (u:ℂ) hf).mp hU
    obtain ⟨hd',hval'⟩ := (comparableFiniteValue_order g z (v:ℂ) hg).mp hV
    have hv : K<v := by linarith [Nat.cast_nonneg (α:=ℝ) k]
    exact ⟨z,u,v,hu.le,huv,hv,hd,hd',hval,hval'⟩

/-- Positive orders, not an assumed affine value identity, transport
the actual escaping points through an invertible projective chart. -/
theorem comparableProjectiveEscape_transport
    (φ : RatFunc ℂ →ₐ[ℂ] RatFunc ℂ) (e : Point ℂ≃Point ℂ)
    (ho : ∀ P r, r≠0 → pOrder P (φ r)=pOrder (e P) r)
    (f g : RatFunc ℂ) (k : ℕ)
    (hf : ∀ c : ℂ,f≠RatFunc.C c) (hg : ∀ c : ℂ,g≠RatFunc.C c)
    (h : comparableProjectiveEscape f g k) :
    comparableProjectiveEscape (φ f) (φ g) k := by
  intro K
  obtain ⟨P,u,v,hu,hK,huv,hU,hV⟩ := h K
  refine ⟨e.symm P,u,v,hu,hK,huv,?_,?_⟩
  · have he := ho (e.symm P) (f-RatFunc.C (u:ℂ)) (sub_ne_zero.mpr (hf _))
    have hc (c : ℂ) : φ (RatFunc.C c)=RatFunc.C c := φ.commutes c
    rw [map_sub,hc,Equiv.apply_symm_apply] at he
    rwa [he]
  · have he := ho (e.symm P) (g-RatFunc.C (v:ℂ)) (sub_ne_zero.mpr (hg _))
    have hc (c : ℂ) : φ (RatFunc.C c)=RatFunc.C c := φ.commutes c
    rw [map_sub,hc,Equiv.apply_symm_apply] at he
    rwa [he]

theorem comparableProjectiveEscape_parameterChange (base : Point ℂ)
    (f g : RatFunc ℂ) (k : ℕ) (hf : ∀ c : ℂ,f≠RatFunc.C c)
    (hg : ∀ c : ℂ,g≠RatFunc.C c) (h : comparableProjectiveEscape f g k) :
    comparableProjectiveEscape (parameterChange base f) (parameterChange base g) k :=
  comparableProjectiveEscape_transport (parameterChange base) (pointChange base)
    (fun P _ hr=>parameterChange_order base P hr) f g k hf hg h

theorem comparableProjectiveEscape_upperShift (t : ℂ)
    (f g : RatFunc ℂ) (k : ℕ) (hf : ∀ c : ℂ,f≠RatFunc.C c)
    (hg : ∀ c : ℂ,g≠RatFunc.C c) (h : comparableProjectiveEscape f g k) :
    comparableProjectiveEscape (upperShift t f) (upperShift t g) k :=
  comparableProjectiveEscape_transport _ _ (fun P r hr=>upperShift_order t P r hr)
    f g k hf hg h

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.comparableFiniteValue_order
#print axioms Conjectures.Erdos.P931.comparableProjectiveEscape_finite
#print axioms Conjectures.Erdos.P931.comparableProjectiveEscape_transport
#print axioms Conjectures.Erdos.P931.comparableProjectiveEscape_parameterChange
#print axioms Conjectures.Erdos.P931.comparableProjectiveEscape_upperShift
