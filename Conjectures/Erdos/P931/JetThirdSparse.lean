module
public import Conjectures.Erdos.P931.JetThirdCore

/-!
# Sparse integer coefficient engine for the normalized three jets.

Only the small S,T,U tails are multiplied as lists of monomials.
The potentially long R^k factor is extracted using a binomial
coefficient rather than a 2^k-term expansion. All numerical
coefficients are integers; their meaning is the actual polynomial
coefficient in JetThirdCore.
-/

@[expose] public section
noncomputable section
namespace Conjectures.Erdos.P931.JetThirdCore

open Polynomial

structure JetMonomial where
  a : ℕ
  b : ℕ
  c : ℕ
  coefficient : ℤ
  deriving DecidableEq, Repr

def monomialOf (t : JetMonomial) : P3 :=
  C3 (t.coefficient : ℚ) * jetA^t.a * jetB^t.b * jetC^t.c

/-- The five-ring representation really uses the three indicated
monomial exponents, not evaluation at numerical points. -/
theorem monomialOf_nested (t : JetMonomial) :
    monomialOf t =
      monomial t.a (monomial t.b (monomial t.c (t.coefficient : ℚ))) := by
  calc
    _ = C (C (C (t.coefficient : ℚ) * X^t.c) * X^t.b) * X^t.a := by
      unfold monomialOf C3 jetA jetB jetC
      simp only [RingHom.comp_apply, map_mul, map_pow]
      ring
    _ = _ := by
      rw [C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial, C_mul_X_pow_eq_monomial]

def monomialTimes (a b : JetMonomial) : JetMonomial :=
  ⟨a.a+b.a, a.b+b.b, a.c+b.c, a.coefficient*b.coefficient⟩

theorem monomialTimes_sound (a b : JetMonomial) :
    monomialOf (monomialTimes a b) = monomialOf a * monomialOf b := by
  unfold monomialOf monomialTimes
  push_cast
  simp only [map_mul, pow_add]
  ring

def sparsePoly (ms : List JetMonomial) : P3 := (ms.map monomialOf).sum

def sparseTimes : List JetMonomial → List JetMonomial → List JetMonomial
  | [], _ => []
  | a :: rest, bs => bs.map (monomialTimes a) ++ sparseTimes rest bs

theorem sparsePoly_cons (a : JetMonomial) (bs : List JetMonomial) :
    sparsePoly (a::bs) = monomialOf a + sparsePoly bs := rfl

theorem sparsePoly_append (as bs : List JetMonomial) :
    sparsePoly (as ++ bs) = sparsePoly as + sparsePoly bs := by
  simp [sparsePoly]

theorem sparsePoly_map_times (a : JetMonomial) (bs : List JetMonomial) :
    sparsePoly (bs.map (monomialTimes a)) = monomialOf a * sparsePoly bs := by
  induction bs with
  | nil => simp [sparsePoly]
  | cons b rest ih =>
      rw [List.map_cons, sparsePoly_cons, monomialTimes_sound, ih, sparsePoly_cons, mul_add]

theorem sparseTimes_sound (as bs : List JetMonomial) :
    sparsePoly (sparseTimes as bs) = sparsePoly as * sparsePoly bs := by
  induction as with
  | nil => simp [sparseTimes, sparsePoly]
  | cons a rest ih =>
      rw [sparseTimes, sparsePoly_append, sparsePoly_map_times, ih, sparsePoly_cons, add_mul]

def sparsePow (ms : List JetMonomial) : ℕ → List JetMonomial
  | 0 => [⟨0,0,0,1⟩]
  | n+1 => sparseTimes (sparsePow ms n) ms

theorem sparsePow_sound (ms : List JetMonomial) (n : ℕ) :
    sparsePoly (sparsePow ms n) = (sparsePoly ms)^n := by
  induction n with
  | zero => simp [sparsePow, sparsePoly, monomialOf]
  | succ n ih => rw [sparsePow, sparseTimes_sound, ih, pow_succ]

def sparseS : List JetMonomial := [⟨1,0,0,1⟩,⟨0,1,0,1⟩]
def sparseT : List JetMonomial := [⟨1,0,0,1⟩,⟨0,1,0,3⟩,⟨0,0,1,1⟩]
def sparseU : List JetMonomial := [
  ⟨1,0,0,1⟩,⟨0,1,0,3⟩,⟨0,0,1,1⟩,⟨2,0,0,-2⟩,
  ⟨1,1,0,-3⟩,⟨1,0,1,1⟩,⟨0,2,0,-3⟩]

theorem sparseS_sound : sparsePoly sparseS = jetS := by
  simp [sparsePoly, sparseS, monomialOf, jetS]

theorem sparseT_sound : sparsePoly sparseT = jetT := by
  norm_num [sparsePoly, sparseT, monomialOf, jetT]
  rw [map_ofNat C3 3]
  ring

theorem sparseU_sound : sparsePoly sparseU = jetU := by
  norm_num [sparsePoly, sparseU, monomialOf, jetU, jetR, jetS, jetT]
  rw [map_ofNat C3 3, map_ofNat C3 2]
  ring

def sparseTail (e : JetExp) : List JetMonomial :=
  sparseTimes (sparsePow sparseS e.ell)
    (sparseTimes (sparsePow sparseT e.m) (sparsePow sparseU e.u))

theorem sparseTail_sound (e : JetExp) :
    sparsePoly (sparseTail e) = jetS^e.ell * (jetT^e.m * jetU^e.u) := by
  simp only [sparseTail, sparseTimes_sound, sparsePow_sound, sparseS_sound,
    sparseT_sound, sparseU_sound]

/-- Coefficient of R^k times an individual tail monomial. -/
def shiftedMonomialCoeff (k a b c : ℕ) (t : JetMonomial) : ℤ :=
  if t.a ≤ a ∧ t.b = b ∧ t.c = c then
    t.coefficient * ((k.choose (a-t.a)) : ℤ)
  else 0

theorem coeffOneAddPow {R : Type*} [CommRing R] (k a : ℕ) :
    ((1+X)^k : Polynomial R).coeff a = (k.choose a : R) := by
  simpa [add_comm] using (coeffShiftedPow (1 : R) k a)

theorem shiftedMonomialCoeff_sound (k a b c : ℕ) (t : JetMonomial) :
    (shiftedMonomialCoeff k a b c t : ℚ) = coeff3 (jetR^k * monomialOf t) a b c := by
  rw [monomialOf_nested]
  unfold coeff3 jetR jetA
  rw [← C_mul_X_pow_eq_monomial]
  have heq : ((1+X)^k *
      (C (monomial t.b (monomial t.c (t.coefficient : ℚ))) * X^t.a) : P3) =
      (C (monomial t.b (monomial t.c (t.coefficient : ℚ))) * (1+X)^k) * X^t.a := by
    ring
  rw [heq, coeff_mul_X_pow']
  by_cases ha : t.a ≤ a
  · rw [ite_eq_left ha, coeff_C_mul, coeffOneAddPow]
    by_cases hb : t.b = b
    · by_cases hc : t.c = c
      · simp [shiftedMonomialCoeff, ha, hb, hc, coeff_mul_natCast]
      · simp [shiftedMonomialCoeff, ha, hb, hc, coeff_mul_natCast]
    · simp [shiftedMonomialCoeff, ha, hb, coeff_mul_natCast]
  · rw [ite_eq_right ha]
    simp [shiftedMonomialCoeff, ha]

def shiftedSparseCoeff (k a b c : ℕ) (ms : List JetMonomial) : ℤ :=
  (ms.map (shiftedMonomialCoeff k a b c)).sum

theorem shiftedSparseCoeff_sound (k a b c : ℕ) (ms : List JetMonomial) :
    (shiftedSparseCoeff k a b c ms : ℚ) = coeff3 (jetR^k * sparsePoly ms) a b c := by
  induction ms with
  | nil => simp [shiftedSparseCoeff, sparsePoly, coeff3]
  | cons t rest ih =>
      simp only [shiftedSparseCoeff, List.map_cons, List.sum_cons, Int.cast_add]
      rw [shiftedMonomialCoeff_sound]
      change coeff3 (jetR^k * monomialOf t) a b c +
        (shiftedSparseCoeff k a b c rest : ℚ) = _
      rw [ih, sparsePoly_cons, mul_add, coeff3_add]

/-- Combine equal exponent triples, retaining integer arithmetic. -/
def samePowers (t u : JetMonomial) : Prop := t.a = u.a ∧ t.b = u.b ∧ t.c = u.c
instance (t u : JetMonomial) : Decidable (samePowers t u) :=
  inferInstanceAs (Decidable (t.a = u.a ∧ t.b = u.b ∧ t.c = u.c))

def mergeMonomial (t : JetMonomial) : List JetMonomial → List JetMonomial
  | [] => [t]
  | u :: rest => if samePowers t u then
      ⟨u.a,u.b,u.c,u.coefficient+t.coefficient⟩ :: rest
    else u :: mergeMonomial t rest

theorem mergeMonomial_sound (t : JetMonomial) (ms : List JetMonomial) :
    sparsePoly (mergeMonomial t ms) = monomialOf t + sparsePoly ms := by
  induction ms with
  | nil => simp [mergeMonomial, sparsePoly]
  | cons u rest ih =>
      rw [mergeMonomial]
      split_ifs with heq
      · have hp : t.a = u.a ∧ t.b = u.b ∧ t.c = u.c := heq
        rw [sparsePoly_cons, sparsePoly_cons]
        unfold monomialOf
        simp only [hp.1, hp.2.1, hp.2.2, Int.cast_add, map_add]
        ring
      · rw [sparsePoly_cons, ih, sparsePoly_cons]
        ring

def compressSparse : List JetMonomial → List JetMonomial
  | [] => []
  | t :: rest => mergeMonomial t (compressSparse rest)

theorem compressSparse_sound (ms : List JetMonomial) :
    sparsePoly (compressSparse ms) = sparsePoly ms := by
  induction ms with
  | nil => rfl
  | cons t rest ih =>
      rw [compressSparse, mergeMonomial_sound, ih, sparsePoly_cons]

def compactTail (e : JetExp) : List JetMonomial := compressSparse (sparseTail e)

/-- A separately checked compact tail may be shared by many rows.
Correctness uses exact list equality, not a hash or an unverified cache. -/
theorem cachedTail_coeff_sound (e : JetExp) (ms : List JetMonomial)
    (h : ms = compactTail e) (a b c : ℕ) :
    (shiftedSparseCoeff e.k a b c ms : ℚ) = coeff3 (jetPoly e) a b c := by
  simp only [h, shiftedSparseCoeff_sound, compactTail, compressSparse_sound,
    sparseTail_sound, jetPoly]

/-- Computable integer coefficient of the exact normalized jet polynomial. -/
def jetCoeffInt (e : JetExp) (a b c : ℕ) : ℤ :=
  shiftedSparseCoeff e.k a b c (compactTail e)

theorem jetCoeffInt_sound (e : JetExp) (a b c : ℕ) :
    (jetCoeffInt e a b c : ℚ) = coeff3 (jetPoly e) a b c := by
  exact cachedTail_coeff_sound e (compactTail e) rfl a b c

def contractedRowIntegerJets (gs : List JetGroup) (i j p r : ℚ)
    (a₀ b₀ a b c : ℕ) : ℚ :=
  (gs.map (fun g => labelBlock g.terms i j a₀ b₀ *
    jetScale g.exponent p r * (jetCoeffInt g.exponent a b c : ℚ))).sum

/-- The computable sparse coefficients can be substituted in the
actual five-variable coefficient identity without any extra hypotheses. -/
theorem fullTaylor_integerJets (gs : List JetGroup) (i j p r : ℚ)
    (a₀ b₀ a b c : ℕ) :
    coeff3 (coeff2 (fullExpansion gs i j p r) a₀ b₀) a b c =
      contractedRowIntegerJets gs i j p r a₀ b₀ a b c := by
  rw [fullTaylor_factor]
  unfold contractedRow contractedRowIntegerJets
  simp only [jetCoeffInt_sound]

/-- Integer version of the exact residue scale; p12 and r12 are the
actual local rationals multiplied by 12. -/
def clearedJetScale (e : JetExp) (p12 r12 : ℤ) : ℤ :=
  r12^e.leadingExponent * p12^e.residueExponent *
    12^(19-(e.leadingExponent+e.residueExponent))

theorem clearedJetScale_sound (e : JetExp) (p12 r12 : ℤ) (p r : ℚ)
    (hp : (p12 : ℚ) = 12*p) (hr : (r12 : ℚ) = 12*r)
    (h : e.leadingExponent + e.residueExponent ≤ 19) :
    (clearedJetScale e p12 r12 : ℚ) = 12^19 * jetScale e p r := by
  unfold clearedJetScale jetScale
  push_cast
  rw [hp, hr, mul_pow, mul_pow]
  calc
    _ = (12 : ℚ)^(19-(e.leadingExponent+e.residueExponent)) *
        ((12 : ℚ)^e.leadingExponent * (12 : ℚ)^e.residueExponent) *
        (r^e.leadingExponent * p^e.residueExponent) := by ring
    _ = _ := by rw [← pow_add, ← pow_add, Nat.sub_add_cancel h]

end Conjectures.Erdos.P931.JetThirdCore

#print axioms Conjectures.Erdos.P931.JetThirdCore.sparseTail_sound
#print axioms Conjectures.Erdos.P931.JetThirdCore.jetCoeffInt_sound
#print axioms Conjectures.Erdos.P931.JetThirdCore.fullTaylor_integerJets
#print axioms Conjectures.Erdos.P931.JetThirdCore.clearedJetScale_sound
