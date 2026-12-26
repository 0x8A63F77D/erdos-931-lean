module
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Polynomial.Taylor

/-!
# Three-jet Taylor rows: exact separated polynomial coefficient extraction.

The inner three univariate polynomial rings are formal C, B, A;
the two outer rings are eta, xi. Consequently coefficient extraction
is literal successive extraction in the five local Taylor variables.
The group factorization is a theorem about the substituted polynomial,
not comparison of two independently supplied numerical matrices.
-/

@[expose] public section
noncomputable section
namespace Conjectures.Erdos.P931.JetThirdCore

open Polynomial

/-- Coefficient of a shifted power, including the zero cases
when the requested Taylor exponent is larger than its degree. -/
theorem coeffShiftedPow {R : Type*} [CommRing R] (i : R) (a r : ℕ) :
    ((X + C i)^a : Polynomial R).coeff r = (a.choose r : R) * i^(a-r) := by
  rw [← taylor_X_pow, taylor_coeff, X_pow_eq_monomial, hasseDeriv_monomial,
    eval_monomial, mul_one]

/-- Two-axis Taylor extraction. -/
def coeff2 {R : Type*} [Semiring R] (P : Polynomial (Polynomial R))
    (a b : ℕ) : R := (P.coeff a).coeff b

def shiftTerm2 {R : Type*} [CommRing R] (i j q : R) (a b : ℕ) :
    Polynomial (Polynomial R) :=
  C (C q * (X + C j)^b) * (X + C (C i))^a

theorem coeff2_add {R : Type*} [Semiring R] (P Q : Polynomial (Polynomial R))
    (a b : ℕ) :
    coeff2 (P+Q) a b = coeff2 P a b + coeff2 Q a b := by
  simp [coeff2]

/-- Both binomial label factors come from the same Taylor term. -/
theorem coeff2_shiftTerm2 {R : Type*} [CommRing R] (i j q : R)
    (a b a₀ b₀ : ℕ) :
    coeff2 (shiftTerm2 i j q a b) a₀ b₀ =
      q * ((a.choose a₀ : R)*i^(a-a₀)) * ((b.choose b₀ : R)*j^(b-b₀)) := by
  unfold coeff2 shiftTerm2
  rw [coeff_C_mul, coeffShiftedPow]
  have hc : ((a.choose a₀ : Polynomial R) * (C i)^(a-a₀)) =
      C ((a.choose a₀ : R) * i^(a-a₀)) := by
    rw [map_mul, map_natCast, map_pow]
  rw [hc, coeff_mul_C, coeff_C_mul, coeffShiftedPow]
  ring

abbrev P3 := Polynomial (Polynomial (Polynomial ℚ))
abbrev P5 := Polynomial (Polynomial P3)

def C3 : ℚ →+* P3 :=
  (C : Polynomial (Polynomial ℚ) →+* P3).comp
    ((C : Polynomial ℚ →+* Polynomial (Polynomial ℚ)).comp
      (C : ℚ →+* Polynomial ℚ))

def jetA : P3 := X
def jetB : P3 := C (X : Polynomial (Polynomial ℚ))
def jetC : P3 := C (C (X : Polynomial ℚ))

def coeff3 (P : P3) (a b c : ℕ) : ℚ :=
  ((P.coeff a).coeff b).coeff c

theorem coeff3_add (P Q : P3) (a b c : ℕ) :
    coeff3 (P + Q) a b c = coeff3 P a b c + coeff3 Q a b c := by
  simp [coeff3]

theorem coeff3_C3_mul (q : ℚ) (P : P3) (a b c : ℕ) :
    coeff3 (C3 q * P) a b c = q * coeff3 P a b c := by
  simp only [coeff3, C3, RingHom.comp_apply, coeff_C_mul]

structure JetExp where
  k : ℕ
  ell : ℕ
  m : ℕ
  u : ℕ
  deriving DecidableEq, Repr

def JetExp.leadingExponent (e : JetExp) : ℕ := e.k + e.ell + e.m + 2*e.u
def JetExp.residueExponent (e : JetExp) : ℕ := e.ell + 2*e.m + 2*e.u

/-- These are the actual normalized local factors of R,S,T,U. -/
def jetR : P3 := 1 + jetA
def jetS : P3 := jetA + jetB
def jetT : P3 := jetA + 3*jetB + jetC
def jetU : P3 := jetR*jetT - 3*jetS^2

def jetPoly (e : JetExp) : P3 :=
  jetR^e.k * (jetS^e.ell * (jetT^e.m * jetU^e.u))

def jetScale (e : JetExp) (p r : ℚ) : ℚ :=
  r^e.leadingExponent * p^e.residueExponent

/-- This explicitly links the group factor to the product of the
normalized local R,S,T,U expressions. -/
theorem normalizedU_scale (p r : ℚ) :
    (C3 r*jetR) * (C3 (p^2*r)*jetT) -
      3*(C3 (p*r)*jetS)^2 = C3 (p^2*r^2)*jetU := by
  unfold jetU
  simp only [map_mul, map_pow]
  ring

theorem normalizedJetProduct_scale (e : JetExp) (p r : ℚ) :
    (C3 r*jetR)^e.k * ((C3 (p*r)*jetS)^e.ell *
      ((C3 (p^2*r)*jetT)^e.m * (C3 (p^2*r^2)*jetU)^e.u)) =
    C3 (jetScale e p r)*jetPoly e := by
  unfold jetScale jetPoly JetExp.leadingExponent JetExp.residueExponent
  simp only [map_mul, map_pow, pow_add, pow_mul]
  ring

structure XYTerm where
  a : ℕ
  b : ℕ
  coefficient : ℚ
  deriving Repr

structure JetGroup where
  exponent : JetExp
  terms : List XYTerm
  deriving Repr

def labelCoeff (t : XYTerm) (i j : ℚ) (a₀ b₀ : ℕ) : ℚ :=
  t.coefficient * (t.a.choose a₀ : ℚ)*i^(t.a-a₀) *
    (t.b.choose b₀ : ℚ)*j^(t.b-b₀)

def labelBlock (ts : List XYTerm) (i j : ℚ) (a₀ b₀ : ℕ) : ℚ :=
  (ts.map (fun t => labelCoeff t i j a₀ b₀)).sum

/-- The actual substituted summand in the five Taylor variables:
 (i+xi)^a (j+eta)^b times the normalized jet factors. -/
def substitutedTerm (e : JetExp) (t : XYTerm) (i j p r : ℚ) : P5 :=
  shiftTerm2 (C3 i) (C3 j)
    (C3 (t.coefficient * jetScale e p r) * jetPoly e) t.a t.b

theorem substitutedTerm_coeff2 (e : JetExp) (t : XYTerm) (i j p r : ℚ)
    (a₀ b₀ : ℕ) :
    coeff2 (substitutedTerm e t i j p r) a₀ b₀ =
      C3 (labelCoeff t i j a₀ b₀ * jetScale e p r) * jetPoly e := by
  unfold substitutedTerm
  rw [coeff2_shiftTerm2]
  unfold labelCoeff
  simp only [map_mul, map_pow, map_natCast]
  ring

def groupExpansion (e : JetExp) (ts : List XYTerm) (i j p r : ℚ) : P5 :=
  (ts.map (fun t => substitutedTerm e t i j p r)).sum

/-- First contraction: all X/Y powers of a fixed one of the 170 jet
types contribute only the single scalar labelBlock. -/
theorem groupCoefficient_factor (e : JetExp) (ts : List XYTerm)
    (i j p r : ℚ) (a₀ b₀ : ℕ) :
    coeff2 (groupExpansion e ts i j p r) a₀ b₀ =
      C3 (labelBlock ts i j a₀ b₀ * jetScale e p r) * jetPoly e := by
  induction ts with
  | nil => simp [groupExpansion, labelBlock, coeff2]
  | cons t rest ih =>
      simp only [groupExpansion, List.map_cons, List.sum_cons]
      rw [coeff2_add, substitutedTerm_coeff2]
      change C3 (labelCoeff t i j a₀ b₀ * jetScale e p r) * jetPoly e +
        coeff2 (groupExpansion e rest i j p r) a₀ b₀ = _
      rw [ih]
      simp only [labelBlock, List.map_cons, List.sum_cons, map_mul, map_add]
      ring

def fullExpansion (gs : List JetGroup) (i j p r : ℚ) : P5 :=
  (gs.map (fun g => groupExpansion g.exponent g.terms i j p r)).sum

def contractedRow (gs : List JetGroup) (i j p r : ℚ)
    (a₀ b₀ a b c : ℕ) : ℚ :=
  (gs.map (fun g => labelBlock g.terms i j a₀ b₀ *
    jetScale g.exponent p r * coeff3 (jetPoly g.exponent) a b c)).sum

/-- Second contraction: the full five-variable Taylor coefficient is
the sum over jet types of one label scalar times the jet coefficient
times the exact residue scale. This is the polynomial identity needed
for a shared coefficient table and for per-block verification. -/
theorem fullTaylor_factor (gs : List JetGroup) (i j p r : ℚ)
    (a₀ b₀ a b c : ℕ) :
    coeff3 (coeff2 (fullExpansion gs i j p r) a₀ b₀) a b c =
      contractedRow gs i j p r a₀ b₀ a b c := by
  induction gs with
  | nil => simp [fullExpansion, contractedRow, coeff2, coeff3]
  | cons g rest ih =>
      simp only [fullExpansion, List.map_cons, List.sum_cons]
      rw [coeff2_add, coeff3_add, groupCoefficient_factor, coeff3_C3_mul]
      change labelBlock g.terms i j a₀ b₀ * jetScale g.exponent p r *
          coeff3 (jetPoly g.exponent) a b c +
        coeff3 (coeff2 (fullExpansion rest i j p r) a₀ b₀) a b c = _
      rw [ih]
      simp only [contractedRow, List.map_cons, List.sum_cons]

end Conjectures.Erdos.P931.JetThirdCore

#print axioms Conjectures.Erdos.P931.JetThirdCore.coeffShiftedPow
#print axioms Conjectures.Erdos.P931.JetThirdCore.coeff2_shiftTerm2
#print axioms Conjectures.Erdos.P931.JetThirdCore.groupCoefficient_factor
#print axioms Conjectures.Erdos.P931.JetThirdCore.fullTaylor_factor

#print axioms Conjectures.Erdos.P931.JetThirdCore.normalizedU_scale
#print axioms Conjectures.Erdos.P931.JetThirdCore.normalizedJetProduct_scale
