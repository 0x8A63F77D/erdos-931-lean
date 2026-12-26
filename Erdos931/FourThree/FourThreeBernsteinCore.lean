module
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree

open Finset
/-- The Bernstein change of basis, with the irrelevant zero terms removed.
This identity is valid over every commutative ring and does not involve
the seven numerical matrices. -/
theorem bridgeBernsteinPartition {R : Type*} [CommRing R] (U : R) (p q : ℕ) :
    (∑ k ∈ range (q+1), (q.choose k : R) * U^(p+k) * (1-U)^(q-k)) = U^p := by
  have hsum : (∑ k ∈ range (q+1), (q.choose k : R) *
      U^k * (1-U)^(q-k)) = 1 := calc
    _ = ∑ k ∈ range (q+1), U^k * (1-U)^(q-k) * (q.choose k : R) := by
      apply sum_congr rfl
      intro k _
      ring
    _ = (U+(1-U))^q := (add_pow U (1-U) q).symm
    _ = 1 := by rw [show U+(1-U) = 1 by ring, one_pow]
  calc
    _ = U^p * (∑ k ∈ range (q+1), (q.choose k : R) * U^k * (1-U)^(q-k)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [pow_add]
      ring
    _ = U^p := by rw [hsum, mul_one]

/-- At the middle label the m-th Bernstein basis function vanishes to
order at least epsilon+2*m. This identity retains arbitrary p-adic or
formal local variables. -/
theorem bridgeBernsteinMidFactor {R : Type*} [CommRing R]
    (X a : R) (ε m V : ℕ) :
    X^ε * (a*X^2)^m * (1-a*X^2)^(V-m) =
      X^(ε+2*m) * (a^m * (1-a*X^2)^(V-m)) := by
  rw [mul_pow, ← pow_mul, pow_add]
  ring

/-- At the positive endpoint the basis function vanishes to order at
least V-m, using the true identity 1-(2+X)^2/4. -/
theorem bridgeBernsteinEndFactor {R : Type*} [CommRing R]
    (X a : R) (ha : 4*a=1) (ε m V : ℕ) :
    (2+X)^ε * (a*(2+X)^2)^m * (1-a*(2+X)^2)^(V-m) =
      X^(V-m) * ((2+X)^ε * (a*(2+X)^2)^m * (-4*a-a*X)^(V-m)) := by
  have h : 1-a*(2+X)^2 = X*(-4*a-a*X) := by
    calc
      _ = 1-4*a + X*(-4*a-a*X) := by ring
      _ = _ := by rw [ha, sub_self, zero_add]
  rw [h, mul_pow X (-4*a-a*X) (V-m)]
  ring

/-- Exact weighted coordinate scale. The two rational change-of-coordinates
factors and x-power are explicit, not a modular check. -/
theorem bridgeResidueScale {K : Type*} [Field K] (eta a x y : K)
    (hx : x ≠ 0) {n s t c f : ℕ}
    (hcol : s+3*t ≤ n) (hf : f ≤ t)
    (_hl : t-f ≤ c) (hr : c ≤ s+t-f) :
    x^(n-c) * a^c * (eta*a)^f *
      ((a*y/x)^(s+t-c-f) * (eta/x)^(t-f)) =
    a^s * (eta*a)^t * y^(s+t-c-f) * x^(n-s-2*t+2*f) := by
  let e := s+t-c-f
  let b := t-f
  let k := n-s-2*t+2*f
  have he : c+e = s+b := by dsimp [e,b]; omega
  have hb : f+b = t := by dsimp [b]; omega
  have hce : c+f+e = s+t := by omega
  have hk : n-c = k+e+b := by dsimp [k,e,b]; omega
  have hxe : x^e * (a*y/x)^e = (a*y)^e := by
    rw [← mul_pow, mul_div_cancel₀ _ hx]
  have hxb : x^b * (eta/x)^b = eta^b := by
    rw [← mul_pow, mul_div_cancel₀ _ hx]
  have hexp : a^c * (eta*a)^f * a^e * eta^b = a^s*(eta*a)^t := calc
    _ = a^(c+f+e) * eta^(f+b) := by
      rw [pow_add, pow_add, pow_add, mul_pow]
      ring
    _ = a^(s+t)*eta^t := by rw [hce,hb]
    _ = _ := by rw [pow_add,mul_pow]; ring
  change x^(n-c)*a^c*(eta*a)^f*((a*y/x)^e*(eta/x)^b) =
    a^s*(eta*a)^t*y^e*x^k
  calc
    _ = x^k * (a^c*(eta*a)^f) * (x^e*(a*y/x)^e) *
        (x^b*(eta/x)^b) := by rw [hk,pow_add,pow_add]; ring
    _ = (a^c*(eta*a)^f*a^e*eta^b)*y^e*x^k := by
      rw [hxe,hxb,mul_pow a y e]
      ring
    _ = _ := by rw [hexp]

#print axioms bridgeBernsteinPartition
#print axioms bridgeBernsteinMidFactor
#print axioms bridgeBernsteinEndFactor
#print axioms bridgeResidueScale

end Conjectures.Erdos.P931.FourThree
