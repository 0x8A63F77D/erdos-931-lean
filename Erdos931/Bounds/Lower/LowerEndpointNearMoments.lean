module
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Exact Vandermonde moments for the near lower-endpoint range

These are the binomial-square moments appearing in the frozen
lower-endpoint proof. They are uniform in the length L, not a finite
enumeration. All natural-number combinatorial identities are first
proved exactly and then cast to Q. The descending Pochhammer expansion
of (L-2j)^2 and (L-2j)^4 gives the two moments needed for R.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators

/-- Weighted Vandermonde, in its binomial form before multiplication by a!. -/
theorem endpointChooseMoment (L a : ℕ) (ha : a≤L) :
    ∑ j∈Finset.range (L+1), (L.choose j)^2*j.choose a =
      L.choose a*(2*L-a).choose L := by
  let f : ℕ→ℕ := fun j=>(L.choose j)^2*j.choose a
  have hzero : ∑ j∈Finset.range a,f j=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hz := Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj)
    simp only [f,hz,mul_zero]
  have hV := Nat.add_choose_eq (L-a) L (L-a)
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hV
  change (L-a+L).choose (L-a)=
    ∑ k∈Finset.range (L-a+1),(L-a).choose k*L.choose (L-a-k) at hV
  have hsum : (∑ k∈Finset.range (L-a+1),(L-a).choose k*L.choose (L-a-k))=
      (2*L-a).choose L := by
    rw [← hV,← Nat.choose_symm (show L-a≤L-a+L by omega)]
    congr 1 <;> omega
  calc
    _ = (∑ j∈Finset.range a,f j)+∑ k∈Finset.range (L-a+1),f (a+k) := by
      change (∑ j∈Finset.range (L+1),f j)=_
      rw [show L+1=a+(L-a+1) by omega,Finset.sum_range_add]
    _ = ∑ k∈Finset.range (L-a+1),f (a+k) := by rw [hzero,zero_add]
    _ = L.choose a*(∑ k∈Finset.range (L-a+1),(L-a).choose k*L.choose (L-a-k)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkL : a+k≤L := by have := Finset.mem_range.mp hk; omega
      have hm := Nat.choose_mul (n:=L) (k:=a+k) (s:=a) (by omega)
      rw [show a+k-a=k by omega] at hm
      have hs : L.choose (a+k)=L.choose (L-a-k) := by
        rw [show L-a-k=L-(a+k) by omega,Nat.choose_symm hkL]
      calc
        _ = (L.choose (a+k)*((a+k).choose a))*L.choose (a+k) := by unfold f; ring
        _ = L.choose a*((L-a).choose k*L.choose (L-a-k)) := by
          rw [hm,hs]
          ring
    _ = _ := by rw [hsum]

/-- The manuscript's descending-factorial Vandermonde identity. -/
theorem endpointDescFactorialMoment (L a : ℕ) (ha : a≤L) :
    ∑ j∈Finset.range (L+1),(L.choose j)^2*j.descFactorial a =
      L.descFactorial a*(2*L-a).choose L := by
  calc
    _ = a.factorial*(∑ j∈Finset.range (L+1),(L.choose j)^2*j.choose a) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      ring
    _ = _ := by
      rw [endpointChooseMoment L a ha,Nat.descFactorial_eq_factorial_mul_choose]
      ring

/-- The exact descending-factorial ratio of the neighbouring central
binomial coefficients, obtained from choose_mul and symmetry. -/
theorem endpointChooseMoment_ratio (L a : ℕ) (ha : a≤L) :
    (2*L).descFactorial a*(2*L-a).choose L =
      L.descFactorial a*(2*L).choose L := by
  have hm := Nat.choose_mul (n:=2*L) (k:=L) (s:=a) ha
  have hs : (2*L-a).choose (L-a)=(2*L-a).choose L := by
    rw [show L-a=(2*L-a)-L by omega,Nat.choose_symm (show L≤2*L-a by omega)]
  rw [hs] at hm
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose]
  calc
    _ = a.factorial*((2*L).choose a*(2*L-a).choose L) := by ring
    _ = a.factorial*((2*L).choose L*L.choose a) := by rw [← hm]
    _ = _ := by ring

noncomputable def endpointDescMoment (L a : ℕ) : ℚ :=
  ∑ j∈Finset.range (L+1),(L.choose j:ℚ)^2*(descPochhammer ℚ a).eval (j:ℚ)

def endpointEarlyZ (L : ℕ) : ℚ := ((2*L).choose L:ℚ)

def endpointEarlyMoment (L n : ℕ) : ℚ :=
  ∑ j∈Finset.range (L+1),(L.choose j:ℚ)^2*((L:ℚ)-2*(j:ℚ))^n

theorem endpointDescMoment_exact (L a : ℕ) (ha : a≤L) :
    endpointDescMoment L a=(L.descFactorial a:ℚ)*((2*L-a).choose L:ℚ) := by
  unfold endpointDescMoment
  simp only [descPochhammer_eval_eq_descFactorial]
  exact_mod_cast endpointDescFactorialMoment L a ha

theorem endpointDescMoment_formula (L a : ℕ) (ha : a≤L) :
    endpointDescMoment L a=
      ((descPochhammer ℚ a).eval (L:ℚ))^2*endpointEarlyZ L/
        (descPochhammer ℚ a).eval ((2*L:ℕ):ℚ) := by
  rw [endpointDescMoment_exact L a ha,descPochhammer_eval_eq_descFactorial,
    descPochhammer_eval_eq_descFactorial,endpointEarlyZ]
  have hd : (((2*L:ℕ).descFactorial a):ℚ)≠0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.descFactorial_pos.mpr (by omega)))
  have hr : (((2*L:ℕ).descFactorial a):ℚ)*((2*L-a).choose L:ℚ)=
      (L.descFactorial a:ℚ)*((2*L).choose L:ℚ) := by
    exact_mod_cast endpointChooseMoment_ratio L a ha
  apply (eq_div_iff hd).mpr
  calc
    _ = (L.descFactorial a:ℚ)*((((2*L:ℕ).descFactorial a):ℚ)*((2*L-a).choose L:ℚ)) := by ring
    _ = _ := by rw [hr]; ring

private theorem endpointMomentExpand2 (l x : ℚ) :
    (l-2*x)^2=l^2*(descPochhammer ℚ 0).eval x+
      (4-4*l)*(descPochhammer ℚ 1).eval x+4*(descPochhammer ℚ 2).eval x := by
  norm_num [descPochhammer_eval_eq_prod_range,Finset.prod_range_succ]
  ring

private theorem endpointMomentExpand4 (l x : ℚ) :
    (l-2*x)^4=l^4*(descPochhammer ℚ 0).eval x+
      (-8*l^3+24*l^2-32*l+16)*(descPochhammer ℚ 1).eval x+
      (24*l^2-96*l+112)*(descPochhammer ℚ 2).eval x+
      (-32*l+96)*(descPochhammer ℚ 3).eval x+
      16*(descPochhammer ℚ 4).eval x := by
  norm_num [descPochhammer_eval_eq_prod_range,Finset.prod_range_succ]
  ring

theorem endpointEarlyMoment_zero (L : ℕ) :
    endpointEarlyMoment L 0=endpointEarlyZ L := by
  unfold endpointEarlyMoment endpointEarlyZ
  simp only [pow_zero,mul_one]
  exact_mod_cast Nat.sum_range_choose_sq L

theorem endpointEarlyMoment_expand_two (L : ℕ) :
    endpointEarlyMoment L 2=(L:ℚ)^2*endpointDescMoment L 0+
      (4-4*(L:ℚ))*endpointDescMoment L 1+4*endpointDescMoment L 2 := by
  unfold endpointEarlyMoment endpointDescMoment
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [endpointMomentExpand2]
  ring

theorem endpointEarlyMoment_expand_four (L : ℕ) :
    endpointEarlyMoment L 4=(L:ℚ)^4*endpointDescMoment L 0+
      (-8*(L:ℚ)^3+24*(L:ℚ)^2-32*(L:ℚ)+16)*endpointDescMoment L 1+
      (24*(L:ℚ)^2-96*(L:ℚ)+112)*endpointDescMoment L 2+
      (-32*(L:ℚ)+96)*endpointDescMoment L 3+16*endpointDescMoment L 4 := by
  unfold endpointEarlyMoment endpointDescMoment
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [endpointMomentExpand4]
  ring

/-- Actual second moment of binomial-square weights. -/
theorem endpointEarlyMoment_two (L : ℕ) (hL : 4≤L) :
    endpointEarlyMoment L 2=(L:ℚ)^2*endpointEarlyZ L/(2*(L:ℚ)-1) := by
  rw [endpointEarlyMoment_expand_two,
    endpointDescMoment_formula L 0 (by omega),
    endpointDescMoment_formula L 1 (by omega),
    endpointDescMoment_formula L 2 (by omega)]
  norm_num [descPochhammer_eval_eq_prod_range,Finset.prod_range_succ]
  have hp : (4:ℚ)≤(L:ℚ) := by exact_mod_cast hL
  have h₀ : (L:ℚ)≠0 := by linarith
  have h₁ : 2*(L:ℚ)-1≠0 := by linarith
  have h₁' : -1+(L:ℚ)*2≠0 := by linarith
  field_simp [h₀,h₁]
  ring_nf
  field_simp [h₁']
  ring

/-- Actual fourth moment; no degree or length bound is used other than
L≥4, to keep the descending-factorial denominators nonzero. -/
theorem endpointEarlyMoment_four (L : ℕ) (hL : 4≤L) :
    endpointEarlyMoment L 4=(L:ℚ)^3*(3*(L:ℚ)-4)*endpointEarlyZ L/
      ((2*(L:ℚ)-1)*(2*(L:ℚ)-3)) := by
  rw [endpointEarlyMoment_expand_four,
    endpointDescMoment_formula L 0 (by omega),
    endpointDescMoment_formula L 1 (by omega),
    endpointDescMoment_formula L 2 (by omega),
    endpointDescMoment_formula L 3 (by omega),
    endpointDescMoment_formula L 4 (by omega)]
  norm_num [descPochhammer_eval_eq_prod_range,Finset.prod_range_succ]
  have hp : (4:ℚ)≤(L:ℚ) := by exact_mod_cast hL
  have h₀ : (L:ℚ)≠0 := by linarith
  have h₁ : 2*(L:ℚ)-1≠0 := by linarith
  have h₂ : 2*(L:ℚ)-2≠0 := by linarith
  have h₃ : 2*(L:ℚ)-3≠0 := by linarith
  have h₁' : -1+(L:ℚ)*2≠0 := by linarith
  have h₃' : -3+(L:ℚ)*2≠0 := by linarith
  have hpoly : (3:ℚ)-(L:ℚ)*8+(L:ℚ)^2*4≠0 := by
    rw [show (3:ℚ)-(L:ℚ)*8+(L:ℚ)^2*4=(-1+(L:ℚ)*2)*(-3+(L:ℚ)*2) by ring]
    exact mul_ne_zero h₁' h₃'
  field_simp [h₀,h₁,h₂,h₃]
  ring_nf
  field_simp [h₁',hpoly]
  ring

def endpointNearR (L : ℕ) : ℚ :=
  (L:ℚ)*(3*(L:ℚ)-4+4*((L%2:ℕ):ℚ))/(2*(L:ℚ)-3)

/-- The literal fourth/second weighted-moment ratio in the manuscript.
The parity term is the minimum of X_j^2 on the integer nodes. -/
theorem endpointNearR_identity (L : ℕ) (hL : 10≤L) :
    endpointEarlyMoment L 4-((L%2:ℕ):ℚ)*endpointEarlyMoment L 2 =
      endpointNearR L*(endpointEarlyMoment L 2-((L%2:ℕ):ℚ)*endpointEarlyMoment L 0) := by
  unfold endpointNearR
  rw [endpointEarlyMoment_four L (by omega),endpointEarlyMoment_two L (by omega),
    endpointEarlyMoment_zero]
  have hLq : (10:ℚ)≤(L:ℚ) := by exact_mod_cast hL
  have h₁ : 2*(L:ℚ)-1≠0 := by linarith
  have h₃ : 2*(L:ℚ)-3≠0 := by linarith
  have hpar : L%2=0 ∨ L%2=1 := by omega
  have h₁' : -1+(L:ℚ)*2≠0 := by linarith
  have h₃' : -3+(L:ℚ)*2≠0 := by linarith
  rcases hpar with h|h
  · rw [h]
    push_cast
    field_simp [h₁,h₃]
    ring_nf
  · rw [h]
    push_cast
    field_simp [h₁,h₃]
    ring_nf
    field_simp [h₁',h₃']
    ring

theorem endpointNearR_denominator_pos (L : ℕ) (hL : 10≤L) :
    0<endpointEarlyMoment L 2-((L%2:ℕ):ℚ)*endpointEarlyMoment L 0 := by
  rw [endpointEarlyMoment_two L (by omega),endpointEarlyMoment_zero]
  have hz : 0<endpointEarlyZ L := by
    unfold endpointEarlyZ
    exact_mod_cast Nat.choose_pos (show L≤2*L by omega)
  have hLq : (10:ℚ)≤(L:ℚ) := by exact_mod_cast hL
  have hd : 0<2*(L:ℚ)-1 := by linarith
  have hh : 1<(L:ℚ)^2/(2*(L:ℚ)-1) := by
    apply (lt_div_iff₀ hd).mpr
    nlinarith only [hLq,sq_nonneg ((L:ℚ)-10)]
  have hpar : ((L%2:ℕ):ℚ)≤1 := by
    exact_mod_cast (show L%2≤1 by omega)
  have hfac : 0<(L:ℚ)^2/(2*(L:ℚ)-1)-((L%2:ℕ):ℚ) := by linarith
  have heq : (L:ℚ)^2*endpointEarlyZ L/(2*(L:ℚ)-1)-((L%2:ℕ):ℚ)*endpointEarlyZ L =
      endpointEarlyZ L*((L:ℚ)^2/(2*(L:ℚ)-1)-((L%2:ℕ):ℚ)) := by ring
  rw [heq]
  exact mul_pos hz hfac

theorem endpointNearR_exact_ratio (L : ℕ) (hL : 10≤L) :
    (endpointEarlyMoment L 4-((L%2:ℕ):ℚ)*endpointEarlyMoment L 2)/
      (endpointEarlyMoment L 2-((L%2:ℕ):ℚ)*endpointEarlyMoment L 0)=endpointNearR L :=
  (div_eq_iff (ne_of_gt (endpointNearR_denominator_pos L hL))).mpr
    (endpointNearR_identity L hL)

end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointChooseMoment
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointDescFactorialMoment
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointChooseMoment_ratio
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointDescMoment_formula
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointEarlyMoment_zero
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointEarlyMoment_two
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointEarlyMoment_four

#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNearR_identity
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNearR_denominator_pos
#print axioms Conjectures.Erdos.P931.LowerEndpoint.endpointNearR_exact_ratio
