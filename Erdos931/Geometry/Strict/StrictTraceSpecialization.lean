module
public import Erdos931.Geometry.Late.StrictLateFourFactor
public import Mathlib.RingTheory.Trace.Basic

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
variable {K A : Type*} [Field K] [CharZero K] [Field A] [Algebra K A]

/-- Exact-degree specialization to a pure power of Z-1 forces every
positive-degree factor's coefficient just below the leading one to
be nonzero, before specialization. -/
theorem strictTrace_specialized_factor (P Q : K[X][X]) (hQ : Q≠0)
    (hdiv : P∣Q) (hp : 0<P.natDegree) (c : K) (hc : c≠0) (n : ℕ)
    (hspec : Q.map (evalRingHom 0)=C c*(X-C 1)^n)
    (hdeg : Q.natDegree=n) :
    P.coeff (P.natDegree-1)≠0 := by
  obtain ⟨R,rfl⟩ := hdiv
  have hP : P≠0 := fun h=>hQ (by rw [h,zero_mul])
  have hR : R≠0 := fun h=>hQ (by rw [h,mul_zero])
  let ψ := evalRingHom (0:K)
  have he : P.map ψ*R.map ψ=C c*(X-C 1)^n := by simpa [ψ] using hspec
  have hn : C c*(X-C 1)^n≠0 := mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ (X_sub_C_ne_zero 1))
  have hPn : P.map ψ≠0 := by intro h; rw [h,zero_mul] at he; exact hn he.symm
  have hRn : R.map ψ≠0 := by intro h; rw [h,mul_zero] at he; exact hn he.symm
  have hd := congrArg Polynomial.natDegree he
  rw [natDegree_mul hPn hRn,natDegree_C_mul hc,natDegree_pow,natDegree_X_sub_C,mul_one] at hd
  rw [natDegree_mul hP hR] at hdeg
  have hPdeg : (P.map ψ).natDegree=P.natDegree := by
    have h1 : (P.map ψ).natDegree≤P.natDegree := natDegree_map_le
    have h2 : (R.map ψ).natDegree≤R.natDegree := natDegree_map_le
    omega
  have hD : P.map ψ∣(X-C 1:K[X])^n := by
    refine ⟨R.map ψ*C c⁻¹,?_⟩
    calc
      _=C c⁻¹*(C c*(X-C 1)^n) := by rw [← mul_assoc,← C_mul,inv_mul_cancel₀ hc,C_1,one_mul]
      _=_ := by rw [← he]; ring
  obtain ⟨d,hdn,hassoc⟩ := (dvd_prime_pow (prime_X_sub_C (1:K)) n).mp hD
  obtain ⟨u,hu⟩ := hassoc
  obtain ⟨a,ha,haeq⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← haeq] at hu
  have hd := congrArg Polynomial.natDegree hu
  rw [natDegree_mul hPn (C_ne_zero.mpr ha.ne_zero),natDegree_C,add_zero,hPdeg,
    natDegree_pow,natDegree_X_sub_C,mul_one] at hd
  intro hzero
  have hc := congrArg (fun T : K[X]=>T.coeff (P.natDegree-1)) hu
  rw [coeff_mul_C,coeff_map,hzero,map_zero,zero_mul,hd] at hc
  have hnext := (monic_X_sub_C (1:K)).nextCoeff_pow d
  simp only [nextCoeff_X_sub_C,nsmul_eq_mul,mul_neg,mul_one] at hnext
  change ((X-C 1:K[X])^d).nextCoeff=-(d:K) at hnext
  have hdp : 0<d := by omega
  rw [nextCoeff_of_natDegree_pos (by rw [natDegree_pow,natDegree_X_sub_C,mul_one]; exact hdp),natDegree_pow,natDegree_X_sub_C,mul_one] at hnext
  rw [hnext] at hc
  exact (Nat.cast_ne_zero.mpr hdp.ne') (neg_eq_zero.mp hc.symm)

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictTrace_specialized_factor
