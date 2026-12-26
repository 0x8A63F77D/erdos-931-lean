module
public import Conjectures.Erdos.P931.SeriesJetPolynomialOrder

@[expose] public section

/-!
# Full shared-point regularity of the triple differential

All inputs are actual Laurent series at one shared mark. The
order of the finite Taylor polynomial is first derived from its
low coefficients by SeriesJetPolynomialOrder, then combined with
the explicit finite root products and the two logarithmic
differentials. This module does not concern ordinary or exclusive
points, or the common poles at infinity.
-/
namespace Conjectures.Erdos.P931
open Polynomial
open scoped LaurentSeries PowerSeries
noncomputable section
variable {K : Type*} [Field K]

/-- A signed finite order of a genuine nonzero rational function
gives the corresponding translated Laurent-series lower bound. -/
theorem jetOrder_ratLocalSeries_of_finiteOrder (t₀ : K) (f : RatFunc K)
    (hf : f ≠ 0) {n : ℤ} (hn : n ≤ finiteOrder f t₀) :
    jetOrder n (ratLocalSeries t₀ f) := by
  apply jetOrder_of_order
  rw [ratLocalSeries_order t₀ f hf]
  exact hn

/-- At a shared triple label c, c²=i ∈ {0,1}, the finite factor
F^(N+1)(F²−1)^N has order at least ((N+1)−i)x.
The estimate uses the actual root F−c, not a formal mark count. -/
theorem jetOrder_labelRootProduct (F : LS K) (c : K) (i N : ℕ) {x : ℤ}
    (hi : i ≤ 1) (hc : c ^ 2 = (i : K)) (hx : 0 ≤ x)
    (hF : jetOrder x (F - seriesConstant c)) :
    jetOrder (((N : ℤ) + 1 - (i : ℤ)) * x)
      (F ^ (N + 1) * (F ^ 2 - 1) ^ N) := by
  have hF₀ : jetOrder 0 F := by
    rw [← sub_add_cancel F (seriesConstant c)]
    exact tripleJetOrder_add (tripleJetOrder_mono hx hF) (seriesConstant_order c)
  have hs₀ : jetOrder 0 (F ^ 2 - 1) := by
    apply jetOrder_sub _ tripleJetOrder_one
    simpa using jetOrder_pow_mul hF₀ 2
  have hi' : i = 0 ∨ i = 1 := by omega
  rcases hi' with rfl | rfl
  · have hcz : c = 0 := by
      have hh : c * c = 0 := by simpa [pow_two] using hc
      exact (mul_eq_zero.mp hh).elim id id
    subst c
    have hzero : seriesConstant (0 : K) = 0 := HahnSeries.single_eq_zero
    have hFx : jetOrder x F := by simpa only [hzero, sub_zero] using hF
    have hp := jetOrder_mul (jetOrder_pow_mul hFx (N + 1)) (jetOrder_pow_mul hs₀ N)
    have he : x * ((N + 1 : ℕ) : ℤ) + 0 * (N : ℤ) =
        ((N : ℤ) + 1 - ((0 : ℕ) : ℤ)) * x := by
      push_cast
      ring
    rw [he] at hp
    exact hp
  · have hOne : seriesConstant (1 : K) = 1 := HahnSeries.single_zero_one
    have hs : jetOrder x (F ^ 2 - 1) := by
      have hh := jetOrder_squareLabel F c 1 (by decide) hc hx hF
      simpa [hOne] using hh
    have hp := jetOrder_mul (jetOrder_pow_mul hF₀ (N + 1)) (jetOrder_pow_mul hs N)
    have he : 0 * ((N + 1 : ℕ) : ℤ) + x * (N : ℤ) =
        ((N : ℤ) + 1 - ((1 : ℕ) : ℤ)) * x := by
      push_cast
      ring
    rw [he] at hp
    exact hp

/-- The shared simple-pole difference gains one order when the
residues coincide. -/
def sharedDifferenceBound (r : K) : ℤ := by
  classical
  exact if r = 1 then 0 else -1

theorem jetOrder_sharedDiff (f g : LS K) (a b : K) (ha : a ≠ 0)
    (hf : jetOrder (-1) f) (hg : jetOrder (-1) g)
    (hfa : f.coeff (-1) = a) (hgb : g.coeff (-1) = b) :
    jetOrder (sharedDifferenceBound (b / a)) (g - f) := by
  classical
  have hbase := jetOrder_sub hg hf
  by_cases hr : b / a = 1
  · have hab : b = a := by simpa using (div_eq_iff ha).mp hr
    have hz : (g - f).coeff (-1) = 0 := by
      rw [HahnSeries.coeff_sub, hgb, hfa, hab, sub_self]
    have hbetter := jetOrder_succ hbase hz
    simpa [sharedDifferenceBound, hr] using hbetter
  · simpa [sharedDifferenceBound, hr] using hbase

/-- The actual coefficient of the 21-differential after Laurent
expansion. The factor (dτ)^21 is not included in this coefficient. -/
def tripleSharedPsi (F G f g Pval : LS K) : LS K :=
  f ^ 19 * (g - f) ^ 2 * F ^ 6 * (F ^ 2 - 1) ^ 5 *
    G ^ 4 * (G ^ 2 - 1) ^ 3 * Pval

/-- Combine the independently verified Taylor evaluation bound
with the explicit finite label powers to obtain regularity of the
entire shared-point differential coefficient. -/
theorem tripleSharedPsiOrder_of_eval (F G f g Pval : LS K) (c d a b : K)
    (i j : ℕ) (x y : ℤ)
    (hi : i ≤ 1) (hj : j ≤ 1) (hc : c ^ 2 = (i : K)) (hd : d ^ 2 = (j : K))
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hF : jetOrder x (F - seriesConstant c)) (hG : jetOrder y (G - seriesConstant d))
    (ha : a ≠ 0)
    (hf : jetOrder (-1) f) (hg : jetOrder (-1) g)
    (hfa : f.coeff (-1) = a) (hgb : g.coeff (-1) = b)
    (hP : jetOrder (tripleTaylorThreshold i j x y (b / a)) Pval) :
    jetOrder 0 (tripleSharedPsi F G f g Pval) := by
  classical
  have hf₁₉ : jetOrder (-19) (f ^ 19) := by simpa using jetOrder_pow_mul hf 19
  have hdiff := jetOrder_pow_mul (jetOrder_sharedDiff f g a b ha hf hg hfa hgb) 2
  have hFfactor : jetOrder ((6 - (i : ℤ)) * x) (F ^ 6 * (F ^ 2 - 1) ^ 5) := by
    simpa using jetOrder_labelRootProduct F c i 5 hi hc hx hF
  have hGfactor : jetOrder ((4 - (j : ℤ)) * y) (G ^ 4 * (G ^ 2 - 1) ^ 3) := by
    simpa using jetOrder_labelRootProduct G d j 3 hj hd hy hG
  have hprod := jetOrder_mul
    (jetOrder_mul (jetOrder_mul (jetOrder_mul hf₁₉ hdiff) hFfactor) hGfactor) hP
  have hbalance : (-19 : ℤ) + sharedDifferenceBound (b / a) * (2 : ℤ) +
      (6 - (i : ℤ)) * x + (4 - (j : ℤ)) * y +
      tripleTaylorThreshold i j x y (b / a) = 0 := by
    unfold sharedDifferenceBound tripleTaylorThreshold
    by_cases hr : b / a = 1 <;> simp [hr]
  change jetOrder ((-19 : ℤ) + sharedDifferenceBound (b / a) * (2 : ℤ) +
      (6 - (i : ℤ)) * x + (4 - (j : ℤ)) * y +
      tripleTaylorThreshold i j x y (b / a)) _ at hprod
  rw [hbalance] at hprod
  simpa [tripleSharedPsi, mul_assoc] using hprod

/-- Full shared-point regularity starting with the actual low-weight
rational Taylor coefficients, not an assumption of regularity of
the substituted polynomial or of the final differential.
The nested polynomial is evaluated at the actual squared shifts
and the three actual local Euler jets. -/
theorem tripleSharedPsiOrder [CharZero K]
    (P : NestedTaylor5 ℚ) (F G f g : LS K) (c d a b : K)
    (i j : ℕ) (x y : ℤ)
    (hi : i ≤ 1) (hj : j ≤ 1) (hc : c ^ 2 = (i : K)) (hd : d ^ 2 = (j : K))
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hF : jetOrder x (F - seriesConstant c)) (hG : jetOrder y (G - seriesConstant d))
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hf : jetOrder (-1) f) (hg : jetOrder (-1) g)
    (hfa : f.coeff (-1) = a) (hgb : g.coeff (-1) = b)
    (hlow : ∀ u v α β γ : ℕ,
      ((2 - (i : ℤ)) * x) * (u : ℤ) + ((2 - (j : ℤ)) * y) * (v : ℤ) +
        (α : ℤ) + 2 * (β : ℤ) + 3 * (γ : ℤ) <
        tripleTaylorThreshold i j x y (b / a) →
        taylorCoeff5 P u v α β γ = 0) :
    let v := seriesConstant a / f
    let r := b / a
    let A := (g / f) / seriesConstant r - 1
    let B := eulerStep v 1 A
    let C := eulerStep v 2 B
    jetOrder 0 (tripleSharedPsi F G f g
      (evaluateTaylor5 (rationalTaylorCoeffHom K)
        (F ^ 2 - seriesConstant (i : K))
        (G ^ 2 - seriesConstant (j : K)) A B C P)) := by
  dsimp only
  have hp := tripleTaylorEval_order P F G f g c d a b i j x y
    hi hj hc hd hx hy hF hG ha hb hf hg hfa hgb hlow
  dsimp only at hp
  exact tripleSharedPsiOrder_of_eval F G f g _ c d a b i j x y hi hj hc hd hx hy
    hF hG ha hf hg hfa hgb hp

end
end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.jetOrder_ratLocalSeries_of_finiteOrder
#print axioms Conjectures.Erdos.P931.jetOrder_labelRootProduct
#print axioms Conjectures.Erdos.P931.jetOrder_sharedDiff
#print axioms Conjectures.Erdos.P931.tripleSharedPsiOrder_of_eval
#print axioms Conjectures.Erdos.P931.tripleSharedPsiOrder
