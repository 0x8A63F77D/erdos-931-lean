module
public import Conjectures.Erdos.P931.SeriesSharedPsiOrder
public import Conjectures.Erdos.P931.JetThirdCore

@[expose] public section

/-!
# Semantic bridge from the exact matrix Taylor polynomial to the real shared jet

Use the frozen JetThirdCore definitions, not a second matrix generator.
We evaluate the nested P5 polynomial by the Laurent ring homomorphism
of SeriesJetPolynomialOrder, and identify it with the original
grouped monomials in the actual target series and actual R,S,T,U.
The contracted-row equality then feeds the entire shared-Ψ bound.
-/

namespace Conjectures.Erdos.P931.SeriesTaylorSemanticBridge
open Polynomial
open scoped LaurentSeries PowerSeries
open JetThirdCore
noncomputable section
variable {K : Type*} [Field K]

/-- Evaluation of the three inner polynomial variables, C,B,A. -/
def evalInner (φ : ℚ →+* LS K) (A B C : LS K) : P3 →+* LS K :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom φ C) B) A

@[simp] theorem evalInner_C3 (φ : ℚ →+* LS K) (A B C : LS K) (q : ℚ) :
    evalInner φ A B C (C3 q) = φ q := by
  simp only [evalInner, C3, RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]

@[simp] theorem evalInner_jetA (φ : ℚ →+* LS K) (A B C : LS K) :
    evalInner φ A B C jetA = A := by
  simp only [evalInner, jetA, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]

@[simp] theorem evalInner_jetB (φ : ℚ →+* LS K) (A B C : LS K) :
    evalInner φ A B C jetB = B := by
  simp only [evalInner, jetB, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]

@[simp] theorem evalInner_jetC (φ : ℚ →+* LS K) (A B C : LS K) :
    evalInner φ A B C jetC = C := by
  simp only [evalInner, jetC, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X]

/-- The original (unnormalized) jet monomial, now on actual Laurent
series. The grouping is the one in the frozen normalizedJetProduct_scale
identity. -/
def actualJetMonomial {L : Type*} [Semiring L] (e : JetExp) (R S T U : L) : L :=
  R ^ e.k * (S ^ e.ell * (T ^ e.m * U ^ e.u))

/-- Map the already-proved frozen normalized-jet identity into the
actual coefficient field. In particular no arithmetic approximation
of p or r has been introduced. -/
theorem evalInner_scaledJetProduct (φ : ℚ →+* LS K) (A B C : LS K)
    (e : JetExp) (p r : ℚ) :
    evalInner φ A B C (C3 (jetScale e p r) * jetPoly e) =
      actualJetMonomial e
        (φ r * (1 + A)) (φ (p * r) * (A + B))
        (φ (p ^ 2 * r) * (A + 3 * B + C))
        (φ (p ^ 2 * r ^ 2) * ((1 + A) * (A + 3 * B + C) - 3 * (A + B) ^ 2)) := by
  rw [← normalizedJetProduct_scale]
  simp only [actualJetMonomial, jetR, jetS, jetT, jetU, map_mul, map_pow, map_add,
    map_one, map_ofNat, evalInner_C3, evalInner_jetA, evalInner_jetB, evalInner_jetC]
  have hs := map_sub (evalInner φ A B C)
    ((1 + jetA) * (jetA + 3 * jetB + jetC)) (3 * (jetA + jetB)^2)
  rw [hs]
  simp only [map_mul, map_pow, map_add, map_one, map_ofNat, evalInner_jetA,
    evalInner_jetB, evalInner_jetC]

/-- Actual evaluation of the two outer shifted powers in the
frozen Taylor term constructor. -/
theorem evaluateTaylor5_shiftTerm2 (φ : ℚ →+* LS K) (xi eta A B C : LS K)
    (i j q : P3) (a b : ℕ) :
    evaluateTaylor5 φ xi eta A B C (shiftTerm2 i j q a b) =
      evalInner φ A B C q * (eta + evalInner φ A B C j) ^ b *
        (xi + evalInner φ A B C i) ^ a := by
  simp only [shiftTerm2, evaluateTaylor5, evalInner, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow, Polynomial.eval₂_add,
    Polynomial.eval₂_X]

/-- A term before the Taylor substitution. X₂ and Y₂ are the
actual squares of the two target functions; the exponents a,b
in the matrix representation are the exponents of these squares. -/
def actualTerm {L : Type*} [Semiring L] (φ : ℚ →+* L) (e : JetExp) (t : XYTerm)
    (X₂ Y₂ R S T U : L) : L :=
  φ t.coefficient * X₂ ^ t.a * Y₂ ^ t.b * actualJetMonomial e R S T U

/-- Each term in the actual matrix Taylor construction evaluates
to the original term provided the local coordinates satisfy
the normalized jet identities and the two actual squared shifts. -/
theorem evaluateTaylor5_substitutedTerm (φ : ℚ →+* LS K) (xi eta A B C : LS K)
    (X₂ Y₂ R S T U : LS K) (e : JetExp) (t : XYTerm) (i j p r : ℚ)
    (hxi : xi + φ i = X₂) (heta : eta + φ j = Y₂)
    (hR : R = φ r * (1 + A)) (hS : S = φ (p * r) * (A + B))
    (hT : T = φ (p ^ 2 * r) * (A + 3 * B + C))
    (hU : U = φ (p ^ 2 * r ^ 2) * ((1 + A) * (A + 3 * B + C) - 3 * (A + B) ^ 2)) :
    evaluateTaylor5 φ xi eta A B C (substitutedTerm e t i j p r) =
      actualTerm φ e t X₂ Y₂ R S T U := by
  unfold substitutedTerm
  rw [evaluateTaylor5_shiftTerm2, evalInner_C3, evalInner_C3, hxi, heta]
  have hq :
      evalInner φ A B C (C3 (t.coefficient * jetScale e p r) * jetPoly e) =
        φ t.coefficient * actualJetMonomial e R S T U := by
    calc
      _ = φ t.coefficient * evalInner φ A B C (C3 (jetScale e p r) * jetPoly e) := by
        simp only [map_mul, evalInner_C3]
        ring
      _ = _ := by
        rw [evalInner_scaledJetProduct, hR, hS, hT, hU]
  rw [hq]
  unfold actualTerm
  ring

def actualGroup {L : Type*} [Semiring L] (φ : ℚ →+* L) (e : JetExp) (ts : List XYTerm)
    (X₂ Y₂ R S T U : L) : L :=
  (ts.map (fun t => actualTerm φ e t X₂ Y₂ R S T U)).sum

def actualGroupedEvaluation {L : Type*} [Semiring L] (φ : ℚ →+* L) (gs : List JetGroup)
    (X₂ Y₂ R S T U : L) : L :=
  (gs.map (fun g => actualGroup φ g.exponent g.terms X₂ Y₂ R S T U)).sum

/-- A single formal original term commutes with every coefficient/target
ring homomorphism; it does not depend on the chosen local parameter. -/
theorem map_actualTerm {L L' : Type*} [Semiring L] [Semiring L']
    (ψ : L →+* L') (φ : ℚ →+* L) (e : JetExp) (t : XYTerm)
    (X₂ Y₂ R S T U : L) :
    ψ (actualTerm φ e t X₂ Y₂ R S T U) =
      actualTerm (ψ.comp φ) e t (ψ X₂) (ψ Y₂) (ψ R) (ψ S) (ψ T) (ψ U) := by
  simp [actualTerm, actualJetMonomial]

theorem map_actualGroup {L L' : Type*} [Semiring L] [Semiring L']
    (ψ : L →+* L') (φ : ℚ →+* L) (e : JetExp) (ts : List XYTerm)
    (X₂ Y₂ R S T U : L) :
    ψ (actualGroup φ e ts X₂ Y₂ R S T U) =
      actualGroup (ψ.comp φ) e ts (ψ X₂) (ψ Y₂) (ψ R) (ψ S) (ψ T) (ψ U) := by
  induction ts with
  | nil => simp [actualGroup]
  | cons t ts ih =>
      change ψ (actualTerm φ e t X₂ Y₂ R S T U + actualGroup φ e ts X₂ Y₂ R S T U) =
        actualTerm (ψ.comp φ) e t (ψ X₂) (ψ Y₂) (ψ R) (ψ S) (ψ T) (ψ U) +
        actualGroup (ψ.comp φ) e ts (ψ X₂) (ψ Y₂) (ψ R) (ψ S) (ψ T) (ψ U)
      rw [map_add, map_actualTerm, ih]

/-- This is the same global grouped expression under every local
algebra map. In particular one can evaluate once in RatFunc and
then map into LaurentSeries, instead of choosing new coefficients
independently at each mark or pole. -/
theorem map_actualGroupedEvaluation {L L' : Type*} [Semiring L] [Semiring L']
    (ψ : L →+* L') (φ : ℚ →+* L) (gs : List JetGroup) (X₂ Y₂ R S T U : L) :
    ψ (actualGroupedEvaluation φ gs X₂ Y₂ R S T U) =
      actualGroupedEvaluation (ψ.comp φ) gs (ψ X₂) (ψ Y₂) (ψ R) (ψ S) (ψ T) (ψ U) := by
  induction gs with
  | nil => simp [actualGroupedEvaluation]
  | cons g gs ih =>
      change ψ (actualGroup φ g.exponent g.terms X₂ Y₂ R S T U +
          actualGroupedEvaluation φ gs X₂ Y₂ R S T U) =
        actualGroup (ψ.comp φ) g.exponent g.terms (ψ X₂) (ψ Y₂) (ψ R) (ψ S) (ψ T) (ψ U) +
          actualGroupedEvaluation (ψ.comp φ) gs (ψ X₂) (ψ Y₂) (ψ R) (ψ S) (ψ T) (ψ U)
      rw [map_add, map_actualGroup, ih]

theorem evaluateTaylor5_groupExpansion (φ : ℚ →+* LS K) (xi eta A B C : LS K)
    (X₂ Y₂ R S T U : LS K) (e : JetExp) (ts : List XYTerm) (i j p r : ℚ)
    (hxi : xi + φ i = X₂) (heta : eta + φ j = Y₂)
    (hR : R = φ r * (1 + A)) (hS : S = φ (p * r) * (A + B))
    (hT : T = φ (p ^ 2 * r) * (A + 3 * B + C))
    (hU : U = φ (p ^ 2 * r ^ 2) * ((1 + A) * (A + 3 * B + C) - 3 * (A + B) ^ 2)) :
    evaluateTaylor5 φ xi eta A B C (groupExpansion e ts i j p r) =
      actualGroup φ e ts X₂ Y₂ R S T U := by
  induction ts with
  | nil => simp [groupExpansion, actualGroup]
  | cons t ts ih =>
      change evaluateTaylor5 φ xi eta A B C
          (substitutedTerm e t i j p r + groupExpansion e ts i j p r) =
        actualTerm φ e t X₂ Y₂ R S T U + actualGroup φ e ts X₂ Y₂ R S T U
      rw [map_add, evaluateTaylor5_substitutedTerm φ xi eta A B C X₂ Y₂ R S T U
        e t i j p r hxi heta hR hS hT hU, ih]

/-- Exact semantic correspondence: the frozen fullExpansion is
evaluated as the original grouped polynomial of the actual variables.
Together with fullTaylor_factor this joins exact matrix coefficient
arithmetic to the same polynomial rather than an unrelated evaluator. -/
theorem evaluateTaylor5_fullExpansion (φ : ℚ →+* LS K) (xi eta A B C : LS K)
    (X₂ Y₂ R S T U : LS K) (gs : List JetGroup) (i j p r : ℚ)
    (hxi : xi + φ i = X₂) (heta : eta + φ j = Y₂)
    (hR : R = φ r * (1 + A)) (hS : S = φ (p * r) * (A + B))
    (hT : T = φ (p ^ 2 * r) * (A + 3 * B + C))
    (hU : U = φ (p ^ 2 * r ^ 2) * ((1 + A) * (A + 3 * B + C) - 3 * (A + B) ^ 2)) :
    evaluateTaylor5 φ xi eta A B C (fullExpansion gs i j p r) =
      actualGroupedEvaluation φ gs X₂ Y₂ R S T U := by
  induction gs with
  | nil => simp [fullExpansion, actualGroupedEvaluation]
  | cons g gs ih =>
      change evaluateTaylor5 φ xi eta A B C
          (groupExpansion g.exponent g.terms i j p r + fullExpansion gs i j p r) =
        actualGroup φ g.exponent g.terms X₂ Y₂ R S T U +
          actualGroupedEvaluation φ gs X₂ Y₂ R S T U
      rw [map_add, evaluateTaylor5_groupExpansion φ xi eta A B C X₂ Y₂ R S T U
        g.exponent g.terms i j p r hxi heta hR hS hT hU, ih]

/-- No translation of coordinate indices or coefficient convention
is needed: the two frozen nested coefficient functions agree by
definition, and fullTaylor_factor gives their exact contraction. -/
theorem taylorCoeff5_fullExpansion (gs : List JetGroup) (i j p r : ℚ)
    (u v a b c : ℕ) :
    taylorCoeff5 (fullExpansion gs i j p r) u v a b c =
      contractedRow gs i j p r u v a b c :=
  fullTaylor_factor gs i j p r u v a b c

theorem rationalTaylorCoeffHom_nat [CharZero K] (n : ℕ) :
    rationalTaylorCoeffHom K (n : ℚ) = seriesConstant (n : K) := by
  change (HahnSeries.C : K →+* LS K) (algebraMap ℚ K (n : ℚ)) =
    HahnSeries.C (n : K)
  rw [map_natCast]

/-- Joined shared-point result with the actual matrix coefficients.
The four normalized jet identities are supplied by the actual shared
jets layer. Here the matrix-row zeros are converted to the Taylor
coefficients of the frozen fullExpansion, substituted into the actual
five-variable Laurent polynomial, and used to bound the complete
shared differential with the original grouped polynomial evaluated
at the actual F²,G²,R,S,T,U. No polynomial-order hypothesis is assumed. -/
theorem tripleSharedPsiOrder_of_contractedRows [CharZero K]
    (gs : List JetGroup) (p r : ℚ) (F G f g R S T U : LS K) (c d a b : K)
    (i j : ℕ) (x y : ℤ)
    (hi : i ≤ 1) (hj : j ≤ 1) (hc : c ^ 2 = (i : K)) (hd : d ^ 2 = (j : K))
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hF : jetOrder x (F - seriesConstant c)) (hG : jetOrder y (G - seriesConstant d))
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hf : jetOrder (-1) f) (hg : jetOrder (-1) g)
    (hfa : f.coeff (-1) = a) (hgb : g.coeff (-1) = b)
    (hrows : ∀ u v α β γ : ℕ,
      ((2 - (i : ℤ)) * x) * (u : ℤ) + ((2 - (j : ℤ)) * y) * (v : ℤ) +
        (α : ℤ) + 2 * (β : ℤ) + 3 * (γ : ℤ) <
        tripleTaylorThreshold i j x y (b / a) →
        contractedRow gs (i : ℚ) (j : ℚ) p r u v α β γ = 0) :
    let φ := rationalTaylorCoeffHom K
    let v := seriesConstant a / f
    let A := (g / f) / seriesConstant (b / a) - 1
    let B := eulerStep v 1 A
    let C := eulerStep v 2 B
    R = φ r * (1 + A) →
    S = φ (p * r) * (A + B) →
    T = φ (p ^ 2 * r) * (A + 3 * B + C) →
    U = φ (p ^ 2 * r ^ 2) * ((1 + A) * (A + 3 * B + C) - 3 * (A + B) ^ 2) →
    jetOrder 0 (tripleSharedPsi F G f g (actualGroupedEvaluation φ gs (F ^ 2) (G ^ 2) R S T U)) := by
  dsimp only
  intro hR hS hT hU
  have hlow : ∀ u v α β γ : ℕ,
      ((2 - (i : ℤ)) * x) * (u : ℤ) + ((2 - (j : ℤ)) * y) * (v : ℤ) +
        (α : ℤ) + 2 * (β : ℤ) + 3 * (γ : ℤ) <
        tripleTaylorThreshold i j x y (b / a) →
        taylorCoeff5 (fullExpansion gs (i : ℚ) (j : ℚ) p r) u v α β γ = 0 := by
    intro u v α β γ hh
    rw [taylorCoeff5_fullExpansion]
    exact hrows u v α β γ hh
  have hPsi := tripleSharedPsiOrder (fullExpansion gs (i : ℚ) (j : ℚ) p r)
    F G f g c d a b i j x y hi hj hc hd hx hy hF hG ha hb hf hg hfa hgb hlow
  dsimp only at hPsi
  have hxi : F ^ 2 - seriesConstant (i : K) + rationalTaylorCoeffHom K (i : ℚ) =
      F ^ 2 := by rw [rationalTaylorCoeffHom_nat, sub_add_cancel]
  have heta : G ^ 2 - seriesConstant (j : K) + rationalTaylorCoeffHom K (j : ℚ) =
      G ^ 2 := by rw [rationalTaylorCoeffHom_nat, sub_add_cancel]
  have heval := evaluateTaylor5_fullExpansion (rationalTaylorCoeffHom K)
    (F ^ 2 - seriesConstant (i : K)) (G ^ 2 - seriesConstant (j : K))
    _ _ _ (F ^ 2) (G ^ 2) R S T U gs (i : ℚ) (j : ℚ) p r
    hxi heta hR hS hT hU
  rw [heval] at hPsi
  exact hPsi

end
end Conjectures.Erdos.P931.SeriesTaylorSemanticBridge

#print axioms Conjectures.Erdos.P931.SeriesTaylorSemanticBridge.map_actualGroupedEvaluation
#print axioms Conjectures.Erdos.P931.SeriesTaylorSemanticBridge.evaluateTaylor5_fullExpansion
#print axioms Conjectures.Erdos.P931.SeriesTaylorSemanticBridge.taylorCoeff5_fullExpansion
#print axioms Conjectures.Erdos.P931.SeriesTaylorSemanticBridge.tripleSharedPsiOrder_of_contractedRows
