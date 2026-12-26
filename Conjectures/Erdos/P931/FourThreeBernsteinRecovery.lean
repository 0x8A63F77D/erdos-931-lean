module
public import Conjectures.Erdos.P931.FourThreeBernsteinWeight
public import Mathlib.Algebra.Polynomial.Taylor

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree

open Finset Polynomial

/-- Recover a complete monomial from the finite Bernstein basis.
This is an identity of ring elements, not only numerical coefficients. -/
theorem bridgeBernsteinExpansion {R : Type*} [CommRing R] (Y a : R)
    (ha : 4*a=1) (ε V p : ℕ) (hp : p ≤ V) :
    (∑ m ∈ range (V+1), (bridgeBernsteinWeight V p m : R) *
      (Y^ε * (a*Y^2)^m * (1-a*Y^2)^(V-m))) = Y^(ε+2*p) := by
  let U := a*Y^2
  let F (m : ℕ) : R :=
    bridgeBernsteinWeight V p m * (Y^ε * U^m * (1-U)^(V-m))
  have hzero : (∑ m ∈ range p, F m) = 0 := by
    apply sum_eq_zero
    intro m hm
    have hmp : ¬p ≤ m := by
      have := mem_range.mp hm
      omega
    simp [F, bridgeBernsteinWeight, hmp]
  have hshift : (∑ m ∈ range (V+1), F m) =
      ∑ k ∈ range (V-p+1), F (p+k) := by
    rw [show V+1 = p+(V-p+1) by omega, sum_range_add, hzero, zero_add]
  have hsum : (∑ k ∈ range (V-p+1), F (p+k)) =
      ((4:R)^p * Y^ε) *
        ∑ k ∈ range (V-p+1), ((V-p).choose k : R) * U^(p+k) * (1-U)^(V-p-k) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    have hpm : p ≤ p+k := by omega
    have hsub : p+k-p=k := by omega
    have hn : V-(p+k)=V-p-k := by omega
    simp only [F,bridgeBernsteinWeight,ite_eq_left hpm,hsub,hn]
    ring
  change (∑ m ∈ range (V+1), F m) = Y^(ε+2*p)
  rw [hshift,hsum,bridgeBernsteinPartition]
  calc
    _ = (4*a)^p * Y^ε * Y^(2*p) := by
      dsimp [U]
      rw [mul_pow, mul_pow, pow_mul]
      ring
    _ = _ := by rw [ha,one_pow,one_mul,pow_add]

variable {K : Type*} [Field K] [CharZero K]

def bridgeBernsteinBasis (j : K) (ε V m : ℕ) : Polynomial K :=
  let Y := X+C j
  let a : Polynomial K := C ((4:K)⁻¹)
  Y^ε*(a*Y^2)^m*(1-a*Y^2)^(V-m)

theorem bridgePolyScale : (4 : Polynomial K)* C ((4:K)⁻¹) = 1 := by
  have h : (4:K)*(4:K)⁻¹ = 1 := mul_inv_cancel₀ (by norm_num)
  have h4 : C (4:K) = (4:Polynomial K) := by exact map_natCast C 4
  rw [← h4, ← map_mul, h, map_one]

/- Coefficients of all powers, including orders beyond the degree. -/
omit [CharZero K] in
theorem bridgeCoeffShiftedPow (j : K) (v d : ℕ) :
    ((X+C j)^v : Polynomial K).coeff d = (v.choose d : K)*j^(v-d) := by
  rw [← taylor_X_pow, taylor_coeff, X_pow_eq_monomial, hasseDeriv_monomial,
    eval_monomial, mul_one]

theorem bridgeBernsteinPoly (j : K) (ε V p : ℕ) (hp : p ≤ V) :
    (∑ m ∈ range (V+1), C (bridgeBernsteinWeight V p m : K) *
      bridgeBernsteinBasis j ε V m) = (X+C j)^(ε+2*p) := by
  have h := bridgeBernsteinExpansion (X+C j : Polynomial K)
    (C ((4:K)⁻¹)) bridgePolyScale ε V p hp
  calc
    _ = ∑ m ∈ range (V+1), (bridgeBernsteinWeight V p m : Polynomial K) *
      ((X+C j)^ε * (C ((4:K)⁻¹)*(X+C j)^2)^m *
        (1-C ((4:K)⁻¹)*(X+C j)^2)^(V-m)) := by
      apply sum_congr rfl
      intro m _
      simp only [bridgeWeight_map, bridgeBernsteinBasis]
    _ = _ := h

theorem bridgeBernsteinCoeff (j : K) (ε V p d : ℕ) (hp : p ≤ V) :
    ((ε+2*p).choose d : K)*j^(ε+2*p-d) =
      ∑ m ∈ range (V+1), (bridgeBernsteinWeight V p m : K) *
        (bridgeBernsteinBasis j ε V m).coeff d := by
  rw [← bridgeCoeffShiftedPow, ← bridgeBernsteinPoly j ε V p hp]
  simp only [finsetSum_coeff,coeff_C_mul]

omit [CharZero K] in
theorem bridgeBernsteinMidZero (ε V m d : ℕ) (hd : d < ε+2*m) :
    (bridgeBernsteinBasis (0:K) ε V m).coeff d = 0 := by
  unfold bridgeBernsteinBasis
  simp only [map_zero,add_zero]
  rw [bridgeBernsteinMidFactor, coeff_X_pow_mul', ite_eq_right (not_le.mpr hd)]

theorem bridgeBernsteinEndZero (ε V m d : ℕ) (hd : d < V-m) :
    (bridgeBernsteinBasis (2:K) ε V m).coeff d = 0 := by
  unfold bridgeBernsteinBasis
  have h2 : C (2:K) = (2:Polynomial K) := by exact map_natCast C 2
  rw [h2, add_comm (X:Polynomial K) 2]
  rw [bridgeBernsteinEndFactor _ _ bridgePolyScale, coeff_X_pow_mul',
    ite_eq_right (not_le.mpr hd)]

#print axioms bridgeBernsteinExpansion
#print axioms bridgeBernsteinCoeff
#print axioms bridgeBernsteinMidZero
#print axioms bridgeBernsteinEndZero

end Conjectures.Erdos.P931.FourThree
