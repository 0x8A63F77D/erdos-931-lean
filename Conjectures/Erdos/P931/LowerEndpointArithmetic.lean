module
public import Conjectures.Erdos.P931.LowerEndpointTables
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.BigOperators

/-!
# Semantic lower-endpoint short-row contradiction

The finite table is connected to the actual point sums: the labels,
multiplicity, A/P functions, and binomial weights occur in the
inequalities themselves. This proves the contradiction from the two
trace identities and the marked-fiber budget, rather than simply
asserting that a precomputed surplus is positive.

The geometric derivation of those trace identities is separate.
-/

@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open scoped BigOperators

theorem quadraticBound_nonneg (u v : ℚ) : 0 ≤ quadraticBound u v :=
  (le_max_left (0:ℚ) (u-v)).trans (le_max_left _ _)

/-- Exact candidate bound for u*t-v*t² on the full real interval,
here instantiated over rationals as needed at t=1/e. -/
theorem quadratic_le_bound (u v t : ℚ) (ht0 : 0≤t) (ht1 : t≤1) :
    u*t-v*t^2 ≤ quadraticBound u v := by
  by_cases hc : 0<u ∧ u<2*v
  · have hv : 0<v := by linarith [hc.1,hc.2]
    have h : u*t-v*t^2 ≤ u*u/(4*v) := by
      apply (le_div_iff₀ (by positivity : 0<4*v)).2
      nlinarith [sq_nonneg (u-2*v*t)]
    apply h.trans
    unfold quadraticBound
    rw [ite_eq_left hc]
    exact le_max_right _ _
  · have h : u*t-v*t^2 ≤ max 0 (u-v) := by
      by_cases hv : v≤0
      · have hprod : v*t*(1-t)≤0 :=
          mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hv ht0)
            (sub_nonneg.mpr ht1)
        have hfix : u*t-v*t^2 = t*(u-v)+v*t*(1-t) := by ring
        have hlin : t*(u-v) ≤ max 0 (u-v) := by
          by_cases hsign : 0≤u-v
          · exact (show t*(u-v)≤u-v by
              simpa using mul_le_mul_of_nonneg_right ht1 hsign).trans (le_max_right _ _)
          · exact (mul_nonpos_of_nonneg_of_nonpos ht0 (le_of_not_ge hsign)).trans
              (le_max_left _ _)
        rw [hfix]
        linarith
      · have hvp : 0<v := lt_of_not_ge hv
        by_cases hu : u≤0
        · have hUT : u*t≤0 := mul_nonpos_of_nonpos_of_nonneg hu ht0
          have hVV : 0≤v*t^2 := mul_nonneg hvp.le (sq_nonneg _)
          exact (sub_nonpos_of_le (hUT.trans hVV)).trans (le_max_left _ _)
        · have hu' : 0<u := lt_of_not_ge hu
          have hge : 2*v≤u := le_of_not_gt (fun hh => hc ⟨hu',hh⟩)
          have hfactor : 0≤u-v*(1+t) := by
            have hh := mul_le_mul_of_nonneg_left (show 1+t≤2 by linarith) hvp.le
            linarith
          have hp := mul_nonneg (sub_nonneg.mpr ht1) hfactor
          have he : u-v-(u*t-v*t^2)=(1-t)*(u-v*(1+t)) := by ring
          have h' : u*t-v*t^2 ≤ u-v := by linarith [he]
          exact h'.trans (le_max_right _ _)
    exact h.trans (le_max_left _ _)

/-- An affine function achieves no larger value at an intermediate
point than at one of the two endpoints. -/
theorem affine_interval_bound (a b x lo hi : ℚ) (hl : lo≤x) (hh : x≤hi) :
    a+b*x ≤ max (a+b*lo) (a+b*hi) := by
  by_cases hb : 0≤b
  · have hmul : b*x≤b*hi := mul_le_mul_of_nonneg_left hh hb
    calc
      a+b*x ≤ a+b*hi := by linarith only [hmul]
      _ ≤ _ := le_max_right _ _
  · have hmul : b*x≤b*lo := mul_le_mul_of_nonpos_left hl (le_of_not_ge hb)
    calc
      a+b*x ≤ a+b*lo := by linarith only [hmul]
      _ ≤ _ := le_max_left _ _

def shortExpression (r : ShortRow) (j : ℕ) (z t : ℚ) : ℚ :=
  shortU r j z*t-shortV r j z*t^2

theorem shortExpression_affine (r : ShortRow) (j : ℕ) (z t : ℚ) :
    shortExpression r j z t =
      ((r.scale:ℚ)+shortA r j*lateMean r.q)*t+
      (-(shortA r j*t)-((-1:ℚ)^j*shortP r j/(binom r.L j:ℚ))*t^2)*z := by
  unfold shortExpression shortU shortV
  simp only [div_eq_mul_inv]
  ring

/-- Both endpoint reductions in the Python check are now proved,
including the ceiling. The variable z need not itself be an integer. -/
theorem shortExpression_le_bound (r : ShortRow) (j : ℕ) (z t : ℚ)
    (hz0 : 1≤z) (hz1 : z≤centralWeight r.q)
    (ht0 : 0≤t) (ht1 : t≤1) :
    shortExpression r j z t ≤ (shortBound r j:ℚ) := by
  have haff := affine_interval_bound
    (((r.scale:ℚ)+shortA r j*lateMean r.q)*t)
    (-(shortA r j*t)-((-1:ℚ)^j*shortP r j/(binom r.L j:ℚ))*t^2)
    z 1 (centralWeight r.q) hz0 hz1
  rw [← shortExpression_affine r j z t,
      ← shortExpression_affine r j 1 t,
      ← shortExpression_affine r j (centralWeight r.q) t] at haff
  have h1 := quadratic_le_bound (shortU r j 1) (shortV r j 1) t ht0 ht1
  have h2 := quadratic_le_bound (shortU r j (centralWeight r.q))
      (shortV r j (centralWeight r.q)) t ht0 ht1
  unfold shortExpression at haff
  unfold shortBound
  refine haff.trans ((max_le ?_ ?_).trans (Int.le_ceil _))
  · exact h1.trans (le_max_left _ _)
  · exact h2.trans (le_max_right _ _)

theorem shortBound_nonneg (r : ShortRow) (j : ℕ) : 0≤shortBound r j := by
  unfold shortBound
  rw [← Int.ceil_zero (R:=ℚ)]
  exact Int.ceil_mono ((quadraticBound_nonneg _ _).trans (le_max_left _ _))

/-- Substitute the actual late label and t=1/e, then multiply by the
positive early multiplicity. This is exactly the inequality summed
in the short-row part of the manuscript. -/
theorem shortPoint_bound (r : ShortRow) (j i e : ℕ) (hq : 0<r.q)
    (hi : i<r.q) (he : 0<e) :
    (r.scale:ℚ)-shortA r j*(lateWeight r.q i-lateMean r.q)-
      shortV r j (lateWeight r.q i)/(e:ℚ) ≤ (e:ℚ)*(shortBound r j:ℚ) := by
  have he' : (0:ℚ)<(e:ℚ) := by exact_mod_cast he
  have ht0 : (0:ℚ)≤1/(e:ℚ) := by positivity
  have ht1 : (1:ℚ)/(e:ℚ)≤1 := by
    apply (div_le_iff₀ he').2
    simpa only [one_mul] using (show (1:ℚ)≤(e:ℚ) by exact_mod_cast (Nat.succ_le_of_lt he))
  have hz := lateWeight_bounds hq hi
  have h := mul_le_mul_of_nonneg_left
    (shortExpression_le_bound r j (lateWeight r.q i) (1/(e:ℚ))
      hz.1 hz.2 ht0 ht1) he'.le
  have heq :
      (e:ℚ)*shortExpression r j (lateWeight r.q i) (1/(e:ℚ)) =
      (r.scale:ℚ)-shortA r j*(lateWeight r.q i-lateMean r.q)-
        shortV r j (lateWeight r.q i)/(e:ℚ) := by
    unfold shortExpression shortU
    field_simp [he'.ne']
  rw [heq] at h
  exact h

/-- The pointwise inequalities are summed on the actual set of shared
points. Both correction sums are the precise expressions in the
lower-endpoint trace identities; the fiber multiplicity budget charges
each row by at most M copies of H_j. -/
theorem shortCase_contradiction {ι : Type*} (r : ShortRow) (hr : r ∈ shortRows)
    (s : Finset ι) (j i e : ι → ℕ) (M : ℚ) (hM : 0<M)
    (hj : ∀ p ∈ s, j p≤r.L) (hi : ∀ p ∈ s, i p<r.q)
    (he : ∀ p ∈ s, 0<e p)
    (hcard : (s.card:ℚ)=(r.L:ℚ)*M)
    (hFiber : ∀ k≤r.L,
      (∑ p ∈ s with j p=k, (e p:ℚ))≤M)
    (hTraceA : ∑ p ∈ s, shortA r (j p)*(lateWeight r.q (i p)-lateMean r.q)=0)
    (hTraceP : ∑ p ∈ s, shortV r (j p) (lateWeight r.q (i p))/(e p:ℚ)=0) :
    False := by
  classical
  obtain ⟨hq,_,_,_,hgap,hpos⟩ := shortRow_facts r hr
  have hsum := Finset.sum_le_sum (fun p hp =>
    shortPoint_bound r (j p) (i p) (e p) (by omega : 0<r.q) (hi p hp) (he p hp))
  simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    hTraceA,hTraceP,sub_zero,hcard] at hsum
  have htotal : (r.scale:ℚ)*(r.L:ℚ)*M ≤
      ∑ p ∈ s, (e p:ℚ)*(shortBound r (j p):ℚ) := by
    calc
      _ = (r.L:ℚ)*M*(r.scale:ℚ) := by ring
      _ ≤ _ := hsum
  have hmap : ∀ p ∈ s, j p ∈ Finset.range (r.L+1) :=
    fun p hp => Finset.mem_range.mpr (by have := hj p hp; omega)
  have hsplit :
      (∑ p ∈ s, (e p:ℚ)*(shortBound r (j p):ℚ)) =
      ∑ k ∈ Finset.range (r.L+1),
        (∑ p ∈ s with j p=k, (e p:ℚ))*(shortBound r k:ℚ) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmap
      (fun p => (e p:ℚ)*(shortBound r (j p):ℚ))]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2]
  have hcap :
      (∑ k ∈ Finset.range (r.L+1),
        (∑ p ∈ s with j p=k, (e p:ℚ))*(shortBound r k:ℚ)) ≤
      M*(shortSum r:ℚ) := by
    rw [shortSum, Int.cast_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk
    have hkl : k≤r.L := by have := Finset.mem_range.mp hk; omega
    exact mul_le_mul_of_nonneg_right (hFiber k hkl)
      (by exact_mod_cast shortBound_nonneg r k)
  rw [hsplit] at htotal
  have hle := htotal.trans hcap
  have hgap' : shortSum r<r.scale*(r.L:ℤ) := by omega
  have hgapq : (shortSum r:ℚ)<(r.scale:ℚ)*(r.L:ℚ) := by exact_mod_cast hgap'
  have hlt : M*(shortSum r:ℚ)<(r.scale:ℚ)*(r.L:ℚ)*M := by
    calc
      _ = (shortSum r:ℚ)*M := mul_comm _ _
      _ < _ := mul_lt_mul_of_pos_right hgapq hM
  exact (not_le_of_gt hlt) hle

end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.quadratic_le_bound
#print axioms Conjectures.Erdos.P931.LowerEndpoint.affine_interval_bound
#print axioms Conjectures.Erdos.P931.LowerEndpoint.shortExpression_le_bound
#print axioms Conjectures.Erdos.P931.LowerEndpoint.shortBound_nonneg
#print axioms Conjectures.Erdos.P931.LowerEndpoint.shortPoint_bound
#print axioms Conjectures.Erdos.P931.LowerEndpoint.shortCase_contradiction
