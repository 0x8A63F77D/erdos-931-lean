module
public import Erdos931.Geometry.Interior.StrictInteriorRankFiltration
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Genuine polynomial row shifts
The difference of the two translated homogeneous expressions lowers
the growth by one degree; clearing the denominator transports every
grid condition, including at the missing endpoint. The twist identity
is exact before passing to any rational row space.
-/
public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
variable {K : Type*} [Field K]

/-- One layer of the cleared translated difference. -/
@[expose] def strictShiftLayer (e s : ℕ) (h a b : K) (p : K[X]) : K[X] :=
  (X-C b)^(e-s)*(X-C a)^s*taylor h p-(X-C b)^e*p

theorem strictShiftLayer_degree (e s : ℕ) (hs : s≤e) (h a b : K)
    (p : K[X]) (hp : p≠0) :
    (strictShiftLayer e s h a b p).degree<(p.natDegree+e : ℕ) := by
  let A : K[X] := X-C a
  let B : K[X] := X-C b
  have hA : A.Monic := monic_X_sub_C _
  have hB : B.Monic := monic_X_sub_C _
  have ha : A.natDegree=1 := natDegree_X_sub_C _
  have hb : B.natDegree=1 := natDegree_X_sub_C _
  have h1 : (B^(e-s)*A^s*taylor h p).natDegree=p.natDegree+e := by
    rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ hB.ne_zero) (pow_ne_zero _ hA.ne_zero))
        ((taylor_eq_zero h p).not.mpr hp),
      natDegree_mul (pow_ne_zero _ hB.ne_zero) (pow_ne_zero _ hA.ne_zero),
      natDegree_pow,natDegree_pow,ha,hb,natDegree_taylor]
    omega
  have h2 : (B^e*p).natDegree=p.natDegree+e := by
    rw [natDegree_mul (pow_ne_zero _ hB.ne_zero) hp,natDegree_pow,hb]
    omega
  have hl : (B^(e-s)*A^s*taylor h p).leadingCoeff=(B^e*p).leadingCoeff := by
    simp only [leadingCoeff_mul,leadingCoeff_pow,hA,hB,Monic.leadingCoeff,one_pow,one_mul,
      leadingCoeff_taylor]
  have hn1 : B^(e-s)*A^s*taylor h p≠0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hB.ne_zero) (pow_ne_zero _ hA.ne_zero))
      ((taylor_eq_zero h p).not.mpr hp)
  have hn2 : B^e*p≠0 := mul_ne_zero (pow_ne_zero _ hB.ne_zero) hp
  have hdeg : (B^(e-s)*A^s*taylor h p).degree=(B^e*p).degree := by
    rw [degree_eq_natDegree hn1,degree_eq_natDegree hn2,h1,h2]
  have hd := degree_sub_lt_left hdeg hn1 hl
  change (B^(e-s)*A^s*taylor h p-B^e*p).degree<_
  rwa [degree_eq_natDegree hn1,h1] at hd

theorem strictShiftLayer_twist (e s : ℕ) (hs : s≤e) (h a b : K)
    (H p : K[X]) (hH : taylor h H*(X-C b)=H*(X-C a)) :
    H^s*strictShiftLayer e s h a b p=(X-C b)^e*(taylor h (H^s*p)-H^s*p) := by
  let A : K[X] := X-C a
  let B : K[X] := X-C b
  have hpow : (taylor h H)^s*B^s=H^s*A^s := by
    rw [← mul_pow,← mul_pow,hH]
  have hpowB : B^e=B^(e-s)*B^s := by rw [← pow_add,Nat.sub_add_cancel hs]
  change H^s*(B^(e-s)*A^s*taylor h p-B^e*p)=B^e*(taylor h (H^s*p)-H^s*p)
  have ht : taylor h (H^s*p)=(taylor h H)^s*taylor h p := by
    simp only [taylor_apply,mul_comp,pow_comp]
  rw [ht]
  calc
    _ = B^(e-s)*(H^s*A^s)*taylor h p-B^e*H^s*p := by ring
    _ = B^(e-s)*((taylor h H)^s*B^s)*taylor h p-B^e*H^s*p := by rw [hpow]
    _ = B^e*((taylor h H)^s*taylor h p-H^s*p) := by
      rw [hpowB]
      ring

/-- The finite row coordinates store genuine polynomial coefficients
of Y^v Z^s. -/
abbrev StrictShiftIndex (n m : ℕ) := Fin (n+1) × Fin m

@[expose] def strictGridValue {n m : ℕ} (p : StrictShiftIndex n m → K[X]) (x y z : K) : K :=
  ∑ i, (p i).eval x*y^i.2.val*z^i.1.val

@[expose] def strictGridShift {n m : ℕ} (h a b : K) (p : StrictShiftIndex n m → K[X]) :
    StrictShiftIndex n m → K[X] :=
  fun i => strictShiftLayer (n+1) i.1.val h a b (p i)

/-- At the missing endpoint every summand vanishes because its
remaining B exponent is positive (all s ≤ n). -/
theorem strictGridShift_endpoint {n m : ℕ}
    (h a b : K) (p : StrictShiftIndex n m → K[X]) (y z : K) :
    strictGridValue (strictGridShift h a b p) b y z=0 := by
  unfold strictGridValue
  apply Finset.sum_eq_zero
  intro i _
  have he : n+1-i.1.val≠0 := by have := i.1.isLt; omega
  simp [strictGridShift,strictShiftLayer,zero_pow he,zero_pow (Nat.succ_ne_zero n)]

theorem strictGridShift_inside {n m : ℕ} (h a b : K)
    (p : StrictShiftIndex n m → K[X]) (x y z : K) (hb : x-b≠0) :
    strictGridValue (strictGridShift h a b p) x y z =
      (x-b)^(n+1)*(strictGridValue p (x+h) y ((x-a)/(x-b)*z)-strictGridValue p x y z) := by
  unfold strictGridValue
  rw [mul_sub,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hs : i.1.val≤n+1 := by have := i.1.isLt; omega
  simp only [strictGridShift,strictShiftLayer,eval_sub,eval_mul,eval_pow,eval_X,eval_C,
    taylor_apply,eval_comp,eval_add]
  rw [mul_pow,div_pow,show (x-b)^(n+1)=(x-b)^(n+1-i.1.val)*(x-b)^i.1.val by
    rw [← pow_add,Nat.sub_add_cancel hs]]
  field_simp [pow_ne_zero _ hb]

/-- Actual grid compatibility: each early label either is the missing
endpoint or translates to another grid label with the transformed
residue. The complete row shift then belongs to the grid kernel. -/
theorem strictGridShift_preserves {n m : ℕ}
    (I J : Finset K) (ρ : K → K → K) (h a b : K)
    (hrow : ∀ x∈I,∀ y∈J,x=b ∨
      (x+h∈I ∧ ρ (x+h) y=(x-a)/(x-b)*ρ x y))
    (p : StrictShiftIndex n m → K[X])
    (hp : ∀ x∈I,∀ y∈J,strictGridValue p x y (ρ x y)=0) :
    ∀ x∈I,∀ y∈J,strictGridValue (strictGridShift h a b p) x y (ρ x y)=0 := by
  intro x hx y hy
  rcases hrow x hx y hy with rfl|⟨hmem,hρ⟩
  · exact strictGridShift_endpoint h a x p y (ρ x y)
  · by_cases hb : x=b
    · subst x
      exact strictGridShift_endpoint h a b p y (ρ b y)
    · rw [strictGridShift_inside h a b p x y _ (sub_ne_zero.mpr hb),← hρ,
        hp _ hmem y hy,hp _ hx y hy,sub_self,mul_zero]

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictShiftLayer_degree
#print axioms Conjectures.Erdos.P931.strictShiftLayer_twist
#print axioms Conjectures.Erdos.P931.strictGridShift_endpoint
#print axioms Conjectures.Erdos.P931.strictGridShift_inside
#print axioms Conjectures.Erdos.P931.strictGridShift_preserves
