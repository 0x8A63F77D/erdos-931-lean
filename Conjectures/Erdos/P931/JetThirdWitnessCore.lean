module
public import Conjectures.Erdos.P931.JetThirdCache
public import Conjectures.Erdos.P931.JetRadix

/-!
The integer coefficient list is the actual auxiliary polynomial.
All projection weights are determined from it. No separate list of
unrelated per-row witnesses can satisfy these interfaces.
-/

@[expose] public section
noncomputable section
namespace Conjectures.Erdos.P931.JetThirdCore

structure ZXYTerm where
  a : ℕ
  b : ℕ
  coefficient : ℤ
  deriving Repr

structure ZJetGroup where
  exponent : JetExp
  terms : List ZXYTerm
  deriving Repr

def ZXYTerm.toQ (t : ZXYTerm) : XYTerm := ⟨t.a,t.b,(t.coefficient : ℚ)⟩
def ZJetGroup.toQ (g : ZJetGroup) : JetGroup := ⟨g.exponent,g.terms.map ZXYTerm.toQ⟩

def labelCoeffZ (t : ZXYTerm) (i j : ℤ) (a₀ b₀ : ℕ) : ℤ :=
  t.coefficient * (t.a.choose a₀ : ℤ)*i^(t.a-a₀) *
    (t.b.choose b₀ : ℤ)*j^(t.b-b₀)

def labelBlockZ (ts : List ZXYTerm) (i j : ℤ) (a₀ b₀ : ℕ) : ℤ :=
  (ts.map (fun t => labelCoeffZ t i j a₀ b₀)).sum

theorem labelCoeffZ_sound (t : ZXYTerm) (i j : ℤ) (a₀ b₀ : ℕ) :
    (labelCoeffZ t i j a₀ b₀ : ℚ) =
      labelCoeff t.toQ (i : ℚ) (j : ℚ) a₀ b₀ := by
  unfold labelCoeffZ labelCoeff ZXYTerm.toQ
  push_cast; rfl

theorem labelBlockZ_sound (ts : List ZXYTerm) (i j : ℤ) (a₀ b₀ : ℕ) :
    (labelBlockZ ts i j a₀ b₀ : ℚ) =
      labelBlock (ts.map ZXYTerm.toQ) (i : ℚ) (j : ℚ) a₀ b₀ := by
  induction ts with
  | nil => simp [labelBlockZ, labelBlock]
  | cons t ts ih =>
    change ((labelCoeffZ t i j a₀ b₀ + labelBlockZ ts i j a₀ b₀ : ℤ) : ℚ) =
      labelCoeff t.toQ (i : ℚ) (j : ℚ) a₀ b₀ +
        labelBlock (ts.map ZXYTerm.toQ) (i : ℚ) (j : ℚ) a₀ b₀
    rw [Int.cast_add, labelCoeffZ_sound, ih]

def exactRowZ (gs : List ZJetGroup) (i j p12 r12 : ℤ)
    (a₀ b₀ : ℕ) (z : Coord) : ℤ :=
  (gs.map (fun g => labelBlockZ g.terms i j a₀ b₀ *
    cachedEntry g.exponent (compactTail g.exponent) p12 r12 z)).sum

theorem exactRowZ_contract (gs : List ZJetGroup) (i j p12 r12 : ℤ)
    (p r : ℚ) (hp : (p12 : ℚ) = 12*p) (hr : (r12 : ℚ) = 12*r)
    (hgs : ∀ g ∈ gs, g.exponent.leadingExponent+g.exponent.residueExponent ≤ 19)
    (a₀ b₀ : ℕ) (z : Coord) :
    (exactRowZ gs i j p12 r12 a₀ b₀ z : ℚ) =
        12^19 * contractedRow (gs.map ZJetGroup.toQ) (i : ℚ) (j : ℚ) p r
          a₀ b₀ z.a z.b z.c := by
  induction gs with
  | nil => simp [exactRowZ, contractedRow]
  | cons g gs ih =>
    have hg := hgs g (by simp)
    have ht := ih (fun f hf => hgs f (by simp [hf]))
    change (((labelBlockZ g.terms i j a₀ b₀ *
      cachedEntry g.exponent (compactTail g.exponent) p12 r12 z) +
        exactRowZ gs i j p12 r12 a₀ b₀ z : ℤ) : ℚ) =
      12^19 * (labelBlock (g.terms.map ZXYTerm.toQ) (i : ℚ) (j : ℚ) a₀ b₀ *
        jetScale g.exponent p r * coeff3 (jetPoly g.exponent) z.a z.b z.c +
        contractedRow (gs.map ZJetGroup.toQ) (i : ℚ) (j : ℚ) p r a₀ b₀ z.a z.b z.c)
    rw [Int.cast_add, Int.cast_mul, labelBlockZ_sound,
      cachedEntry_sound g.exponent (compactTail g.exponent) rfl p12 r12 p r hp hr hg, ht]
    ring

/-- Exact zero for the computed integer row gives zero for the
genuine coefficient in the five Taylor variables. -/
theorem exactRowZ_sound (gs : List ZJetGroup) (i j p12 r12 : ℤ)
    (p r : ℚ) (hp : (p12 : ℚ) = 12*p) (hr : (r12 : ℚ) = 12*r)
    (hgs : ∀ g ∈ gs, g.exponent.leadingExponent+g.exponent.residueExponent ≤ 19)
    (a₀ b₀ : ℕ) (z : Coord) (hz : exactRowZ gs i j p12 r12 a₀ b₀ z = 0) :
    coeff3 (coeff2 (fullExpansion (gs.map ZJetGroup.toQ) (i : ℚ) (j : ℚ) p r) a₀ b₀)
      z.a z.b z.c = 0 := by
  have he := exactRowZ_contract gs i j p12 r12 p r hp hr hgs a₀ b₀ z
  rw [hz, Int.cast_zero] at he
  rw [fullTaylor_factor]
  exact (mul_eq_zero.mp he.symm).resolve_left (by norm_num)

/-- Low-level polynomials in the degree slope, stored by ascending
integer coefficients. -/
def evalCoeffs (cs : List ℤ) (z : ℚ) : ℚ :=
  cs.foldr (fun a p => (a : ℚ)+z*p) 0

def addCoeffs : List ℤ → List ℤ → List ℤ
  | [], bs => bs
  | a::as, [] => a::as
  | a::as, b::bs => (a+b)::addCoeffs as bs

def scaleCoeffs (w : ℤ) (cs : List ℤ) : List ℤ := cs.map (fun a => w*a)

theorem evalCoeffs_cons (a : ℤ) (as : List ℤ) (z : ℚ) :
    evalCoeffs (a::as) z = (a : ℚ)+z*evalCoeffs as z := rfl

theorem evalCoeffs_add (as bs : List ℤ) (z : ℚ) :
    evalCoeffs (addCoeffs as bs) z = evalCoeffs as z+evalCoeffs bs z := by
  induction as generalizing bs with
  | nil => simp [addCoeffs, evalCoeffs]
  | cons a as ih =>
    cases bs with
    | nil => simp [addCoeffs, evalCoeffs]
    | cons b bs =>
      simp only [addCoeffs, evalCoeffs_cons, Int.cast_add, ih]
      ring

theorem evalCoeffs_scale (w : ℤ) (cs : List ℤ) (z : ℚ) :
    evalCoeffs (scaleCoeffs w cs) z = (w : ℚ)*evalCoeffs cs z := by
  induction cs with
  | nil => simp [scaleCoeffs, evalCoeffs]
  | cons a cs ih =>
    change evalCoeffs (w*a::scaleCoeffs w cs) z = _
    rw [evalCoeffs_cons, Int.cast_mul, ih, evalCoeffs_cons]
    ring

def mulLinear (a b : ℤ) (cs : List ℤ) : List ℤ :=
  addCoeffs (scaleCoeffs a cs) (0::scaleCoeffs b cs)

theorem evalCoeffs_mulLinear (a b : ℤ) (cs : List ℤ) (z : ℚ) :
    evalCoeffs (mulLinear a b cs) z = ((a : ℚ)+(b : ℚ)*z)*evalCoeffs cs z := by
  rw [mulLinear, evalCoeffs_add, evalCoeffs_cons, evalCoeffs_scale, evalCoeffs_scale]
  ring

def powLinear (a b : ℤ) : ℕ → List ℤ → List ℤ
  | 0, cs => cs
  | n+1, cs => mulLinear a b (powLinear a b n cs)

theorem evalCoeffs_powLinear (a b : ℤ) (n : ℕ) (cs : List ℤ) (z : ℚ) :
    evalCoeffs (powLinear a b n cs) z =
      ((a : ℚ)+(b : ℚ)*z)^n*evalCoeffs cs z := by
  induction n with
  | zero => simp [powLinear]
  | succ n ih => rw [powLinear, evalCoeffs_mulLinear, ih, pow_succ]; ring

def leadingCoeffs (e : JetExp) : List ℤ :=
  powLinear 0 1 e.leadingExponent
    (powLinear 2 (-2) (e.ell+e.m+e.u)
      (powLinear 4 (-2) e.m (powLinear (-2) 4 e.u [1])))

def leadingValue (e : JetExp) (z : ℚ) : ℚ :=
  z^e.leadingExponent*(2-2*z)^(e.ell+e.m+e.u)*(4-2*z)^e.m*(4*z-2)^e.u

theorem leadingCoeffs_sound (e : JetExp) (z : ℚ) :
    evalCoeffs (leadingCoeffs e) z = leadingValue e z := by
  unfold leadingCoeffs leadingValue
  simp only [evalCoeffs_powLinear]
  norm_num [evalCoeffs]
  ring

def columnE (e : JetExp) (t : ZXYTerm) : ℤ :=
  2*((t.a : ℤ)+e.leadingExponent+e.residueExponent)

def columnF (e : JetExp) (t : ZXYTerm) : ℤ :=
  2*((t.b : ℤ)-e.leadingExponent)

def groupWeight (g : ZJetGroup) (E F : ℤ) : ℤ :=
  ((g.terms.filter (fun t => decide (columnE g.exponent t = E ∧
      columnF g.exponent t = F))).map (fun t => t.coefficient)).sum

def headCoeffs (gs : List ZJetGroup) (E F : ℤ) : List ℤ :=
  gs.foldr (fun g acc =>
    addCoeffs (scaleCoeffs (groupWeight g E F) (leadingCoeffs g.exponent)) acc) []

/-- All columns with the same pair of leading powers are first
contracted, so cancellation is genuine at both poles. -/
theorem headCoeffs_sound (gs : List ZJetGroup) (E F : ℤ) (z : ℚ) :
    evalCoeffs (headCoeffs gs E F) z =
      (gs.map (fun g => (groupWeight g E F : ℚ)*leadingValue g.exponent z)).sum := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change evalCoeffs (addCoeffs (scaleCoeffs (groupWeight g E F) (leadingCoeffs g.exponent))
      (headCoeffs gs E F)) z =
      (groupWeight g E F : ℚ)*leadingValue g.exponent z +
        (gs.map (fun g => (groupWeight g E F : ℚ)*leadingValue g.exponent z)).sum
    rw [evalCoeffs_add, evalCoeffs_scale, leadingCoeffs_sound, ih]

def supportOpenTest (gs : List ZJetGroup) : Bool :=
  gs.all (fun g =>
    decide (g.exponent.k+3*g.exponent.ell+5*g.exponent.m+5*g.exponent.u ≤ 19 ∧
      g.exponent.ell ≤ 1) &&
    g.terms.all (fun t => decide
      (columnE g.exponent t+columnF g.exponent t ≤ 16 ∧
       6*columnE g.exponent t+7*columnF g.exponent t ≤ 86)))

theorem supportOpen_sound (gs : List ZJetGroup) (h : supportOpenTest gs = true) :
    ∀ g ∈ gs, (g.exponent.k+3*g.exponent.ell+5*g.exponent.m+5*g.exponent.u ≤ 19 ∧
      g.exponent.ell ≤ 1) ∧
      (∀ t ∈ g.terms, columnE g.exponent t+columnF g.exponent t ≤ 16 ∧
        6*columnE g.exponent t+7*columnF g.exponent t ≤ 86) := by
  intro g hg
  unfold supportOpenTest at h
  have hh := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h g hg)
  refine ⟨of_decide_eq_true hh.1, ?_⟩
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp hh.2 t ht)

theorem supportOpen_interval (E F : ℤ) (h₁ : E+F ≤ 16) (h₂ : 6*E+7*F ≤ 86)
    (z : ℚ) (ha : 1 ≤ z) (hb : z ≤ 7/6) :
    (E : ℚ)+z*F ≤ 26-10*z := by
  have h1 : (E : ℚ)+(F : ℚ) ≤ 16 := by exact_mod_cast h₁
  have h2 : 6*(E : ℚ)+7*(F : ℚ) ≤ 86 := by exact_mod_cast h₂
  have hu := mul_le_mul_of_nonneg_left h1 (show (0 : ℚ) ≤ 7-6*z by linarith)
  have hv := mul_le_mul_of_nonneg_left h2 (show (0 : ℚ) ≤ z-1 by linarith)
  nlinarith

end Conjectures.Erdos.P931.JetThirdCore

#print axioms Conjectures.Erdos.P931.JetThirdCore.exactRowZ_sound
#print axioms Conjectures.Erdos.P931.JetThirdCore.leadingCoeffs_sound
#print axioms Conjectures.Erdos.P931.JetThirdCore.headCoeffs_sound
