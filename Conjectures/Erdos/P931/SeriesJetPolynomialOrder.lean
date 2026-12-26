module
public import Conjectures.Erdos.P931.SeriesJetOrders

@[expose] public section

/-!
# Weighted Taylor coefficients and actual Laurent orders

An iterated polynomial is evaluated by the iterated polynomial ring
homomorphisms, in the order C, B, A, eta, xi. This is the very same
nested polynomial type as JetThirdCore.P5 at coefficient field ℚ.
Vanishing of every coefficient whose positive weight is below h
implies order at least h after actual Laurent evaluation. The result
also covers h ≤ 0 and the identically zero polynomial or jet.
No assumptions of nonzero intermediate Taylor factors are used.
-/

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators LaurentSeries PowerSeries
noncomputable section
variable {K : Type*} [Field K]

theorem tripleJetOrder_mono {f : LS K} {m n : ℤ}
    (hmn : m ≤ n) (hf : jetOrder n f) : jetOrder m f :=
  fun j hj => hf j (hj.trans_le hmn)

theorem tripleJetOrder_add {f g : LS K} {n : ℤ}
    (hf : jetOrder n f) (hg : jetOrder n g) :
    jetOrder n (f + g) := by
  intro j hj
  simp [HahnSeries.coeff_add', Pi.add_apply, hf j hj, hg j hj]

theorem tripleJetOrder_one : jetOrder 0 (1 : LS K) := by
  intro j hj
  simp [HahnSeries.coeff_one, ne_of_lt hj]

theorem tripleJetOrder_sum {ι : Type*} (s : Finset ι) (f : ι → LS K) {n : ℤ}
    (hs : ∀ i ∈ s, jetOrder n (f i)) :
    jetOrder n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (jetOrder_zero (K := K) n)
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact tripleJetOrder_add (hs a (Finset.mem_insert_self _ _))
        (ih (fun i hi => hs i (Finset.mem_insert_of_mem hi)))

theorem jetOrder_pow_mul {f : LS K} {w : ℤ} (hf : jetOrder w f) (n : ℕ) :
    jetOrder (w * (n : ℤ)) (f ^ n) := by
  induction n with
  | zero => simpa using (tripleJetOrder_one (K := K))
  | succ n ih =>
      rw [pow_succ, Nat.cast_succ, mul_add, mul_one]
      exact jetOrder_mul ih hf

/-- The one-level lifting lemma. The bound is required only on the
coefficients of the actual polynomial; eval₂_eq_sum unfolds the actual
evaluation to its finite support, not a separate enumerated expression. -/
theorem jetOrder_eval₂_of_coeff {R : Type*} [Semiring R]
    (φ : R →+* LS K) (P : Polynomial R) (x : LS K) {w h : ℤ}
    (hx : jetOrder w x)
    (hcoeff : ∀ n : ℕ, jetOrder (h - w * (n : ℤ)) (φ (P.coeff n))) :
    jetOrder h (P.eval₂ φ x) := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  apply tripleJetOrder_sum
  intro n _
  simpa only [sub_add_cancel] using jetOrder_mul (hcoeff n) (jetOrder_pow_mul hx n)

/-- The polynomial type used by the rational Taylor coefficient generator:
inner variable C, then B, A, eta, xi. -/
abbrev NestedTaylor5 (R : Type*) [Semiring R] :=
  Polynomial (Polynomial (Polynomial (Polynomial (Polynomial R))))

def taylorCoeff5 {R : Type*} [Semiring R] (P : NestedTaylor5 R)
    (u v a b c : ℕ) : R :=
  ((((P.coeff u).coeff v).coeff a).coeff b).coeff c

/-- Honest evaluation of the nested polynomial at five actual series.
Its outermost variable is xi. -/
def evaluateTaylor5 {R : Type*} [Semiring R]
    (φ : R →+* LS K) (xi eta A B C : LS K) : NestedTaylor5 R →+* LS K :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom
      (Polynomial.eval₂RingHom
        (Polynomial.eval₂RingHom
          (Polynomial.eval₂RingHom φ C) B) A) eta) xi

/-- All Taylor coefficients of weight below h vanish in the coefficient
ring itself, not merely after Laurent substitution. Each nonzero
coefficient is regular under φ. The finite polynomial evaluation
then has order at least h. -/
theorem jetOrder_evalFive {R : Type*} [Semiring R]
    (φ : R →+* LS K) (P : NestedTaylor5 R)
    (xi eta A B C : LS K) (wx wy h : ℤ)
    (hφ : ∀ r : R, jetOrder 0 (φ r))
    (hxi : jetOrder wx xi) (heta : jetOrder wy eta)
    (hA : jetOrder 1 A) (hB : jetOrder 2 B) (hC : jetOrder 3 C)
    (hlow : ∀ u v a b c : ℕ,
        wx * (u : ℤ) + wy * (v : ℤ) + (a : ℤ) + 2 * (b : ℤ) + 3 * (c : ℤ) < h →
          taylorCoeff5 P u v a b c = 0) :
    jetOrder h (evaluateTaylor5 φ xi eta A B C P) := by
  unfold evaluateTaylor5
  apply jetOrder_eval₂_of_coeff _ _ _ hxi
  intro u
  apply jetOrder_eval₂_of_coeff _ _ _ heta
  intro v
  apply jetOrder_eval₂_of_coeff _ _ _ hA
  intro a
  apply jetOrder_eval₂_of_coeff _ _ _ hB
  intro b
  apply jetOrder_eval₂_of_coeff _ _ _ hC
  intro c
  by_cases hsmall : wx * (u : ℤ) + wy * (v : ℤ) + (a : ℤ) + 2 * (b : ℤ) + 3 * (c : ℤ) < h
  · change jetOrder _ (φ (taylorCoeff5 P u v a b c))
    rw [hlow u v a b c hsmall, map_zero]
    exact jetOrder_zero _
  · change jetOrder _ (φ (taylorCoeff5 P u v a b c))
    exact tripleJetOrder_mono (by omega) (hφ _)

/-- Embedding of the exact rational matrix coefficients as constant
Laurent series over the actual coefficient field. -/
def rationalTaylorCoeffHom (K : Type*) [Field K] [CharZero K] : ℚ →+* LS K :=
  (HahnSeries.C : K →+* LS K).comp (algebraMap ℚ K)

theorem rationalTaylorCoeff_order [CharZero K] (q : ℚ) :
    jetOrder 0 (rationalTaylorCoeffHom K q) := by
  change jetOrder 0 (seriesConstant (algebraMap ℚ K q))
  exact seriesConstant_order _

theorem seriesConstant_pow_eq (a : K) (n : ℕ) :
    seriesConstant (a ^ n) = (seriesConstant a) ^ n := by
  change (HahnSeries.C : K →+* LS K) (a ^ n) = (HahnSeries.C a) ^ n
  exact map_pow _ _ _

/-- For a regular constant series a and a genuine root f-a of
positive (or zero) order, f²-a² has at least the root order. -/
theorem jetOrder_sq_sub_sq (f a : LS K) {n : ℤ} (ha : jetOrder 0 a)
    (hn : 0 ≤ n) (hf : jetOrder n (f - a)) :
    jetOrder n (f ^ 2 - a ^ 2) := by
  have hf₀ : jetOrder 0 f := by
    rw [← sub_add_cancel f a]
    exact tripleJetOrder_add (tripleJetOrder_mono hn hf) ha
  have hp := jetOrder_mul hf (tripleJetOrder_add hf₀ ha)
  rw [add_zero] at hp
  rw [show f ^ 2 - a ^ 2 = (f - a) * (f + a) by ring]
  exact hp

/-- Central labels gain a factor of two by squaring; at the outer
labels the lower bound remains the actual root multiplicity. The
square label i is 0 or 1, not the sign of the original label c. -/
theorem jetOrder_squareLabel (f : LS K) (c : K) (i : ℕ) {n : ℤ}
    (hi : i ≤ 1) (hc : c ^ 2 = (i : K)) (hn : 0 ≤ n)
    (hf : jetOrder n (f - seriesConstant c)) :
    jetOrder ((2 - (i : ℤ)) * n) (f ^ 2 - seriesConstant (i : K)) := by
  rw [← hc, seriesConstant_pow_eq]
  have hi' : i = 0 ∨ i = 1 := by omega
  rcases hi' with rfl | rfl
  · have hc₀ : c = 0 := by
      simpa using hc
    subst c
    have hzero : seriesConstant (0 : K) = 0 := HahnSeries.single_eq_zero
    have hf' : jetOrder n f := by simpa only [hzero, sub_zero] using hf
    rw [hzero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero]
    simpa [pow_two, two_mul] using jetOrder_mul hf' hf'
  · simpa using jetOrder_sq_sub_sq f (seriesConstant c) (seriesConstant_order c) hn hf

/-- The threshold of the actual triple-case Taylor test, with unreduced
root multiplicities x,y. -/
def tripleTaylorThreshold (i j : ℕ) (x y : ℤ) (r : K) : ℤ := by
  classical
  exact 21 - (if r = 1 then 2 else 0) - (6 - (i : ℤ)) * x - (4 - (j : ℤ)) * y

/-- The actual finite-label application. A,B,C are constructed by
sharedJetOrders from the actual Laurent coefficients f,g of the two
logarithmic differentials. The two squared shifts come from F,G
at their actual marked labels c,d. All low-weight coefficients of
the supplied rational polynomial must vanish. The conclusion is an
order bound for its actual evaluation, not an order hypothesis on it.
The fullExpansion in JetThirdCore has precisely this nested type and
its coeff3 (coeff2 ...) is definitionally taylorCoeff5. -/
theorem tripleTaylorEval_order [CharZero K]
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
    jetOrder (tripleTaylorThreshold i j x y r)
      (evaluateTaylor5 (rationalTaylorCoeffHom K)
        (F ^ 2 - seriesConstant (i : K))
        (G ^ 2 - seriesConstant (j : K)) A B C P) := by
  dsimp only
  have hjet := sharedJetOrders f g a b ha hb hf hg hfa hgb
  dsimp only at hjet
  exact jetOrder_evalFive (rationalTaylorCoeffHom K) P _ _ _ _ _ _ _ _
    rationalTaylorCoeff_order
    (jetOrder_squareLabel F c i hi hc hx hF)
    (jetOrder_squareLabel G d j hj hd hy hG)
    hjet.1 hjet.2.1 hjet.2.2 hlow

end
end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.jetOrder_eval₂_of_coeff
#print axioms Conjectures.Erdos.P931.jetOrder_evalFive
#print axioms Conjectures.Erdos.P931.jetOrder_squareLabel
#print axioms Conjectures.Erdos.P931.tripleTaylorEval_order
