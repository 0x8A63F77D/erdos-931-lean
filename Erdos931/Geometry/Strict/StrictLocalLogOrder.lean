module
public import Erdos931.Geometry.Strict.StrictLocalLogProjection
public import Mathlib.Algebra.Polynomial.Derivation

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
variable {K : Type*} [Field K]

theorem strictReverseLogPolynomial_zero (s : List K) :
    (strictReverseLogPolynomial s).coeff 0=1 := by
  induction s with
  | nil => simp [strictReverseLogPolynomial]
  | cons a s ih =>
    change ((1-C a*X)*strictReverseLogPolynomial s).coeff 0=1
    simp [coeff_mul,ih]

theorem strictReverseLogPolynomial_ne_zero (s : List K) :
    strictReverseLogPolynomial s≠0 := by
  intro hz
  have hh := strictReverseLogPolynomial_zero s
  rw [hz,coeff_zero] at hh
  exact zero_ne_one hh

theorem strictRationalDerivation_X :
    strictRationalDerivation (K:=K) RatFunc.X=1 := by
  change rationalDerivative (RatFunc.X : RatFunc K)=1
  simp [rationalDerivative,RatFunc.num_X,RatFunc.denom_X,wronskian]

theorem strictRationalDerivation_poly (P : K[X]) :
    strictRationalDerivation (K:=K) (algebraMap K[X] (RatFunc K) P)=
      algebraMap K[X] (RatFunc K) P.derivative := by
  rw [←RatFunc.aeval_X_left_eq_algebraMap,Derivation.comp_aeval_eq,strictRationalDerivation_X,
    smul_eq_mul,mul_one,RatFunc.aeval_X_left_eq_algebraMap]

/-- If the reciprocal logarithm derivative has nonzero coefficient
at order n−1, its numerator-minus-denominator cannot vanish beyond n.
The proof needs no expansion of the residue product. -/
theorem strictLocalLog_order_algebra (A B L : K[X]) (hA : A.coeff 0=1) (hB : B.coeff 0=1)
    (c : K) (hc : c≠0) (n : ℕ) (hn : 0<n)
    (he : (A.derivative*B-A*B.derivative)*L=C c*X^(n-1)*(A*B)) :
    ¬ (X:K[X])^(n+1)∣A-B := by
  rintro ⟨Q,hQ⟩
  have hd : (A-B).derivative=C (n+1:K)*X^n*Q+X^(n+1)*Q.derivative := by
    rw [hQ,derivative_mul,derivative_X_pow_succ]
  have hfac : X^n∣(A.derivative*B-A*B.derivative)*L := by
    have e1 : (A.derivative*B-A*B.derivative)=(A-B).derivative*B-(A-B)*B.derivative := by
      rw [derivative_sub]; ring
    rw [e1,hd,hQ]
    refine ⟨(C (n+1:K)*Q*B+X*Q.derivative*B-X*Q*B.derivative)*L,?_⟩
    rw [pow_succ]
    ring
  rw [he] at hfac
  obtain ⟨T,hT⟩ := hfac
  have hh := congrArg (fun p : K[X]=>p.coeff (n-1)) hT
  rw [mul_assoc,coeff_C_mul,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self,coeff_mul,Finset.Nat.antidiagonal_zero] at hh
  simp only [Finset.sum_singleton,hA,hB,mul_one] at hh
  rw [coeff_X_pow_mul',ite_eq_right (by omega)] at hh
  exact hc hh

variable [CharZero K]

omit [CharZero K] in
/-- In the actual reciprocal coordinate y=1/x, the transformed
log-sum identity determines the exact local order without expanding
any high powers in the products. -/
theorem strictLocalLog_order (s t : List K) (hlen : s.length=t.length)
    (L : K[X]) (hL : L≠0) (c : K) (hc : c≠0) (n : ℕ) (hn : 0<n)
    (hSum : strictLogSum (RatFunc.X:RatFunc K)⁻¹ s-
      strictLogSum (RatFunc.X:RatFunc K)⁻¹ t =
      algebraMap K (RatFunc K) c*(RatFunc.X:RatFunc K)^(n+1)/
      algebraMap K[X] (RatFunc K) L) :
    ¬(X:K[X])^(n+1)∣strictReverseLogPolynomial s-strictReverseLogPolynomial t := by
  let A := strictReverseLogPolynomial s
  let B := strictReverseLogPolynomial t
  let ψ := algebraMap K[X] (RatFunc K)
  let z : RatFunc K := RatFunc.X
  let g := z⁻¹
  let δ := strictRationalDerivation (K:=K)
  have hz : z≠0 := RatFunc.X_ne_zero
  have hg : ¬∃ d : K,g=RatFunc.C d := by
    rintro ⟨d,hd⟩
    have he := congrArg Inv.inv hd
    change g⁻¹=(RatFunc.C d)⁻¹ at he
    unfold g at he
    rw [inv_inv,←map_inv₀] at he
    have h := (transcendental_iff_injective.mp (RatFunc.transcendental_X (K:=K)))
    apply X_sub_C_ne_zero d⁻¹
    apply h
    simp only [map_sub,map_zero,aeval_X,aeval_C]
    change z-RatFunc.C d⁻¹=0
    rw [he,sub_self]
  have hB0 := strictReverseLogPolynomial_ne_zero t
  have hBn : ψ B≠0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hB0
  have hLn : ψ L≠0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hL
  have hratio : ψ A/ψ B=strictLogValue g s/strictLogValue g t := by
    rw [←RatFunc.aeval_X_left_eq_algebraMap,←RatFunc.aeval_X_left_eq_algebraMap]
    rw [show (RatFunc.X:RatFunc K)=g⁻¹ from (inv_inv z).symm]
    -- g⁻¹ is definitionally not X; normalize explicitly.
    rw [strictReverseLogPolynomial_eval _ (inv_ne_zero hz),
      strictReverseLogPolynomial_eval _ (inv_ne_zero hz),hlen]
    exact mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero (inv_ne_zero hz)))
  have hδg : δ g= -z⁻¹^2 := by
    rw [show g=z⁻¹ from rfl,δ.leibniz_inv,smul_eq_mul,
      show δ z=1 from strictRationalDerivation_X,mul_one]
  have hδ : δ (ψ A/ψ B)=ψ A/ψ B*(strictLogSum g s-strictLogSum g t)*δ g := by
    rw [hratio,δ.leibniz_div,strictLogValue_derivative _ _ hg,
      strictLogValue_derivative _ _ hg]
    simp only [smul_eq_mul]
    field_simp [strictLogValue_ne_zero g hg t]
  have hh := hδ
  rw [δ.leibniz_div,show δ (ψ A)=ψ A.derivative from strictRationalDerivation_poly A,
    show δ (ψ B)=ψ B.derivative from strictRationalDerivation_poly B] at hh
  change _=_*(strictLogSum g s-strictLogSum g t)*δ g at hh
  rw [show strictLogSum g s-strictLogSum g t=algebraMap K (RatFunc K) c*z^(n+1)/ψ L from hSum,hδg] at hh
  simp only [smul_eq_mul] at hh
  have hp : z^(n+1)=z^(n-1)*z^2 := by rw [←pow_add]; congr 1; omega
  rw [hp] at hh
  have hpoly : (A.derivative*B-A*B.derivative)*L=C (-c)*X^(n-1)*(A*B) := by
    apply RatFunc.algebraMap_injective K
    simp only [map_mul,map_sub,map_pow,map_neg]
    change (ψ A.derivative*ψ B-ψ A*ψ B.derivative)*ψ L=
      -(algebraMap K (RatFunc K) c)*z^(n-1)*(ψ A*ψ B)
    field_simp [hBn,hLn,hz] at hh
    linear_combination hh
  exact strictLocalLog_order_algebra A B L (strictReverseLogPolynomial_zero s)
    (strictReverseLogPolynomial_zero t) (-c) (neg_ne_zero.mpr hc) n hn hpoly

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictLocalLog_order_algebra
#print axioms Conjectures.Erdos.P931.strictLocalLog_order
