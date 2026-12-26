module
public import Erdos931.Bounds.Upper.UpperEndpointNormalized
public import Erdos931.Geometry.Projective.ProjectiveTransportAffine
public import Mathlib.LinearAlgebra.Complex.Module

/-! Reality of a rational function is conjugation-fixedness, not
an unverified assertion about a numerical normalization. The
reduced numerator and monic denominator then have real coefficients.
The same property survives real reciprocal charts and real affine
changes on the target. -/
@[expose] public section
namespace Conjectures.Erdos.P931.UpperEndpoint
open Polynomial ProjectiveTransport
noncomputable section

def conjPoly : ℂ[X] →+* ℂ[X] :=
  Polynomial.mapRingHom Complex.conjAe.toRingHom

theorem conjPoly_injective : Function.Injective conjPoly :=
  Polynomial.map_injective Complex.conjAe.toRingHom Complex.conjAe.injective

def conjRat : RatFunc ℂ →+* RatFunc ℂ :=
  RatFunc.mapRingHom conjPoly
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ conjPoly_injective)

theorem conjRat_fraction (p q : ℂ[X]) :
    conjRat (algebraMap ℂ[X] (RatFunc ℂ) p/algebraMap ℂ[X] (RatFunc ℂ) q)=
      algebraMap ℂ[X] (RatFunc ℂ) (conjPoly p)/algebraMap ℂ[X] (RatFunc ℂ) (conjPoly q) :=
  RatFunc.map_apply_div conjPoly (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ conjPoly_injective) p q

theorem conjRat_C (a : ℂ) : conjRat (RatFunc.C a)=RatFunc.C (Complex.conjAe a) := by
  simpa [conjPoly] using conjRat_fraction (C a) 1

theorem conjRat_X : conjRat (RatFunc.X : RatFunc ℂ)=RatFunc.X := by
  simpa [conjPoly] using conjRat_fraction (X:ℂ[X]) 1

theorem conjPoly_of_real_coeffs (p : ℂ[X]) (h : ∀ i,(p.coeff i).im=0) :
    conjPoly p=p := by
  ext i
  change (p.map Complex.conjAe.toRingHom).coeff i=p.coeff i
  rw [Polynomial.coeff_map]
  change Complex.conjAe (p.coeff i)=p.coeff i
  apply Complex.ext
  · simp
  · simp only [Complex.conjAe_coe,Complex.conj_im,h i,neg_zero]

theorem real_coeffs_of_conjPoly (p : ℂ[X]) (h : conjPoly p=p) :
    ∀ i,(p.coeff i).im=0 := by
  intro i
  have hc := congrArg (fun p : ℂ[X] => (p.coeff i).im) h
  change ((p.map Complex.conjAe.toRingHom).coeff i).im=(p.coeff i).im at hc
  rw [Polynomial.coeff_map] at hc
  change (Complex.conjAe (p.coeff i)).im=(p.coeff i).im at hc
  rw [Complex.conjAe_coe,Complex.conj_im] at hc
  linarith only [hc]

theorem realFraction_fixed (f : RatFunc ℂ)
    (hnum : ∀ i,(f.num.coeff i).im=0)
    (hden : ∀ i,(f.denom.coeff i).im=0) : conjRat f=f := by
  conv_lhs => rw [← RatFunc.num_div_denom f]
  rw [conjRat_fraction,conjPoly_of_real_coeffs _ hnum,conjPoly_of_real_coeffs _ hden,
    RatFunc.num_div_denom]

theorem conjFixed_reduced (f : RatFunc ℂ) (h : conjRat f=f) :
    conjPoly f.num=f.num ∧ conjPoly f.denom=f.denom := by
  let p := conjPoly f.num
  let q := conjPoly f.denom
  have hq : q.Monic := by
    change (f.denom.map Complex.conjAe.toRingHom).Monic
    exact (RatFunc.monic_denom f).map _
  have hcop : IsCoprime p q := (RatFunc.isCoprime_num_denom f).map conjPoly
  have hfrac : f=algebraMap ℂ[X] (RatFunc ℂ) p/algebraMap ℂ[X] (RatFunc ℂ) q := by
    rw [← h]
    conv_lhs => rw [← RatFunc.num_div_denom f]
    exact conjRat_fraction _ _
  have he : f.num*q=p*f.denom := (RatFunc.num_mul_eq_mul_denom_iff hq.ne_zero).mpr hfrac
  have hd : f.denom∣q := (RatFunc.denom_dvd hq.ne_zero).mpr ⟨p,hfrac⟩
  have hd' : q∣f.denom := hcop.symm.dvd_of_dvd_mul_left
    (by rw [← he]; exact dvd_mul_left q f.num)
  have hden : q=f.denom :=
    Polynomial.eq_of_monic_of_associated hq (RatFunc.monic_denom f) (associated_of_dvd_dvd hd' hd)
  have hnum : f.num=p := by
    rw [← hden] at he
    exact mul_right_cancel₀ hq.ne_zero he
  exact ⟨hnum.symm,hden⟩

theorem conjFixed_realCoeffs (f : RatFunc ℂ) (h : conjRat f=f) :
    (∀ i,(f.num.coeff i).im=0) ∧ (∀ i,(f.denom.coeff i).im=0) := by
  obtain ⟨hn,hd⟩ := conjFixed_reduced f h
  exact ⟨real_coeffs_of_conjPoly _ hn,real_coeffs_of_conjPoly _ hd⟩

theorem conjFixed_leading (f : RatFunc ℂ) (h : conjRat f=f) :
    f.num.leadingCoeff.im=0 := by
  rw [← Polynomial.coeff_natDegree]
  exact (conjFixed_realCoeffs f h).1 f.num.natDegree

theorem conjAe_fixed_iff (a : ℂ) : Complex.conjAe a=a ↔ a.im=0 := by
  constructor
  · intro h
    have hh := congrArg Complex.im h
    rw [Complex.conjAe_coe,Complex.conj_im] at hh
    linarith only [hh]
  · intro h
    apply Complex.ext
    · simp
    · simp [h]

theorem conjRat_chartParameter (a : ℂ) (ha : a.im=0) :
    conjRat (chartParameter a)=chartParameter a := by
  unfold chartParameter
  rw [map_add,conjRat_C,map_inv₀,conjRat_X,(conjAe_fixed_iff a).mpr ha]

theorem conjRat_chartPoly (a : ℂ) (ha : a.im=0) (p : ℂ[X]) :
    conjRat (chartPoly a p)=chartPoly a (conjPoly p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,hp,hq]
  | monomial n c =>
    change conjRat (chartPoly a (monomial n c))=
      chartPoly a ((monomial n c).map Complex.conjAe.toRingHom)
    rw [Polynomial.map_monomial]
    simp only [chartPoly,aeval_monomial]
    change conjRat (RatFunc.C c*(chartParameter a)^n)=
      RatFunc.C (Complex.conjAe c)*(chartParameter a)^n
    rw [map_mul,map_pow,conjRat_C,conjRat_chartParameter a ha]

theorem chartMap_fixed (a : ℂ) (ha : a.im=0) (f : RatFunc ℂ) (hf : conjRat f=f) :
    conjRat (chartMap a f)=chartMap a f := by
  obtain ⟨hn,hd⟩ := conjFixed_reduced f hf
  rw [chartMap_apply,map_div₀,conjRat_chartPoly a ha,conjRat_chartPoly a ha,hn,hd]

def realPoint (P : Point ℂ) : Prop :=
  match P with
  | none => True
  | some a => a.im=0

theorem parameterChange_fixed (base : Point ℂ) (hb : realPoint base)
    (f : RatFunc ℂ) (hf : conjRat f=f) :
    conjRat (parameterChange base f)=parameterChange base f := by
  cases base with
  | none => exact hf
  | some a => exact chartMap_fixed a hb f hf

theorem affine_fixed (u v : ℂ) (hu : u.im=0) (hv : v.im=0)
    (f : RatFunc ℂ) (hf : conjRat f=f) :
    conjRat (affine u v f)=affine u v f := by
  unfold affine
  rw [map_add,map_mul,conjRat_C,conjRat_C,hf,
    (conjAe_fixed_iff u).mpr hu,(conjAe_fixed_iff v).mpr hv]

end
end Conjectures.Erdos.P931.UpperEndpoint
#print axioms Conjectures.Erdos.P931.UpperEndpoint.conjFixed_realCoeffs
#print axioms Conjectures.Erdos.P931.UpperEndpoint.parameterChange_fixed
#print axioms Conjectures.Erdos.P931.UpperEndpoint.affine_fixed
