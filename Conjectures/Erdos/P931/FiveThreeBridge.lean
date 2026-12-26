module
public import Conjectures.Erdos.P931.FiveThreeFirstOrder

@[expose] public section

/-!
# Bridge from the 5+3 Bernstein/reflection linear system to `FiveThreeWitness`

Stage C (part 1): proves that any rational solution `P : AuxPoly ℚ` to the
reduced finite linear system in `jet-first.tex` §subsec:bernstein and
`evidence/grid_interpolation.py` automatically satisfies `FiveThreeWitness K c`
for every field `K` of characteristic zero.

Specifically, for `k = 5, l = 3`, `I = {-4, -2, 0, 2, 4}`, `J = {-2, 0, 2}`:
1. Monomial parity `u ≡ E (mod 2)` and `v ≡ C (mod 2)` (with `v ≤ 2V + ε`,
   `ε = C mod 2`) implies:
   - Reflection symmetry in `X` and `Y` leaves `H'(i)` and `L'(j)` invariant
     and multiplies the Taylor polynomials `P_{r,d}^{i,j}(Z)` by `±1`, so
     vanishing at nonnegative `(i, j) ∈ {0, 2, 4} × {0, 2}` implies vanishing
     at all `(i, j) ∈ I × J`.
   - At `i = 0`, `P_{r,d}^{0,j}(Z) = 0` for `r ≢ E (mod 2)`.
   - At `j = 0`, `P_{r,d}^{i,0}(Z) = 0` for `d ≢ C (mod 2)`.
2. The Bernstein basis `U^a (1 - U)^{V - a}` with `U = Y^2 / 4` satisfies:
   `Y^ε * ∑_{a=0}^V U^a (1 - U)^{V - a} * B_{i,r,a}(Z) = ∑_{v} Y^v P_{i,r,v}(Z)`,
   where the `a`-th term vanishes to order `2a + ε` at `Y = 0` and to order
   `V - a` at `Y = 2`. Hence vanishing of `B_{i,r,a}(Z)` at both `(0, 2a + ε)`
   and `(2, V - a)` implies vanishing of `P_{r,d}^{i,j}(Z)` for ALL `d : ℕ`
   and both `j = 0, 2`.
3. For each block `(i, r, a)` and each rational centre `p / q` (`q > 0`),
   vanishing of the scaled derivative row `c` is equivalent to
   `(X - C (p / q)) ^ m ∣ B_{i,r,a}(Z)` in `ℚ[X]`.
-/

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section

section BernsteinAndReflection

variable {K : Type*} [Field K]

/-- Single-variable Taylor slice `P_{i,r,v}(Z)` before expanding `Y`. -/
def AuxPoly.sliceX (P : AuxPoly K) (i : K) (r v : ℕ) : K[X] :=
  ∑ m ∈ P.supp,
    if r ≤ m.u ∧ m.v = v then
      C (P.coeff m * (m.u.choose r : K) * i ^ (m.u - r)) * X ^ m.s
    else 0

/-- Bernstein coefficient polynomial `B_{i,r,a}(Z)` matching `eq:firstmatrixBern`. -/
def AuxPoly.bernsteinZ (P : AuxPoly K) (V : ℕ) (i : K) (r a : ℕ) : K[X] :=
  ∑ m ∈ P.supp,
    if r ≤ m.u ∧ m.v / 2 ≤ a then
      C (P.coeff m * (m.u.choose r : K) * i ^ (m.u - r) *
        (4 : K) ^ (m.v / 2) * ((V - m.v / 2).choose (a - m.v / 2) : K)) * X ^ m.s
    else 0

/-- Base-change a `ℚ`-coefficient auxiliary polynomial to any characteristic-zero field `K`. -/
def AuxPoly.mapRat (P : AuxPoly ℚ) (K : Type*) [Field K] : AuxPoly K where
  supp := P.supp
  coeff m := (P.coeff m : K)

theorem AuxPoly.taylorZ_mapRat [CharZero K] (P : AuxPoly ℚ) (i j : ℚ) (r d : ℕ) :
    (P.mapRat K).taylorZ (i : K) (j : K) r d =
      (P.taylorZ i j r d).map (Rat.castHom K) := by
  unfold taylorZ mapRat
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro m _
  by_cases h : r ≤ m.u ∧ d ≤ m.v
  · simp only [h, and_self, ↓reduceIte, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, eq_ratCast]
    push_cast; rfl
  · simp [h]

theorem AuxPoly.bernsteinZ_mapRat [CharZero K] (P : AuxPoly ℚ) (V : ℕ) (i : ℚ) (r a : ℕ) :
    (P.mapRat K).bernsteinZ V (i : K) r a =
      (P.bernsteinZ V i r a).map (Rat.castHom K) := by
  unfold bernsteinZ mapRat
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro m _
  by_cases h : r ≤ m.u ∧ m.v / 2 ≤ a
  · simp only [h, and_self, ↓reduceIte, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, eq_ratCast]
    push_cast; rfl
  · simp [h]

/-- Exact relation between `taylorZ` and the `Y`-expansion of `sliceX`. -/
theorem AuxPoly.taylorZ_eq_sum_sliceX (P : AuxPoly K) (Vmax : ℕ)
    (i j : K) (r d : ℕ) (hV : ∀ m ∈ P.supp, m.v ≤ Vmax) :
    P.taylorZ i j r d =
      ∑ v ∈ Finset.range (Vmax + 1),
        if d ≤ v then
          C ((v.choose d : K) * j ^ (v - d)) * P.sliceX i r v
        else 0 := by
  unfold taylorZ sliceX
  calc
    ∑ m ∈ P.supp,
        (if r ≤ m.u ∧ d ≤ m.v then
          C (P.coeff m * (m.u.choose r : K) * i ^ (m.u - r) *
            (m.v.choose d : K) * j ^ (m.v - d)) * X ^ m.s
        else 0)
      = ∑ m ∈ P.supp, ∑ v ∈ Finset.range (Vmax + 1),
          (if d ≤ v then
            C ((v.choose d : K) * j ^ (v - d)) *
              (if r ≤ m.u ∧ m.v = v then
                C (P.coeff m * (m.u.choose r : K) * i ^ (m.u - r)) * X ^ m.s
              else 0)
          else 0) := by
        apply Finset.sum_congr rfl
        intro m hm
        have hmem : m.v ∈ Finset.range (Vmax + 1) := Finset.mem_range.mpr (by have := hV m hm; omega)
        rw [Finset.sum_eq_single m.v]
        · by_cases hru : r ≤ m.u <;> by_cases hdv : d ≤ m.v
          · simp only [hru, hdv, and_self, ↓reduceIte, ← mul_assoc, ← C_mul]
            congr 2; ring
          · simp [hru, hdv]
          · simp [hru, hdv]
          · simp [hru, hdv]
        · intro v _ hv
          by_cases hdv : d ≤ v
          · simp [hdv, hv.symm]
          · simp [hdv]
        · intro hnm; exact absurd hnm (by simpa using hmem)
    _ = ∑ v ∈ Finset.range (Vmax + 1), ∑ m ∈ P.supp,
          (if d ≤ v then
            C ((v.choose d : K) * j ^ (v - d)) *
              (if r ≤ m.u ∧ m.v = v then
                C (P.coeff m * (m.u.choose r : K) * i ^ (m.u - r)) * X ^ m.s
              else 0)
          else 0) := Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases hdv : d ≤ v
        · simp [hdv, Finset.mul_sum]
        · simp [hdv]

/-- Exact binomial expansion of `U^q = U^q * (U + (1 - U))^{V - q}` for `q ≤ V`. -/
private theorem bernstein_basis_expand {R : Type*} [CommRing R] (U : R) (q V : ℕ) (hq : q ≤ V) :
    U ^ q = ∑ a ∈ Finset.range (V + 1),
      if q ≤ a then ((V - q).choose (a - q) : R) * U ^ a * (1 - U) ^ (V - a) else 0 := by
  have h1 : U ^ q = U ^ q * (U + (1 - U)) ^ (V - q) := by
    rw [show U + (1 - U) = 1 by ring, one_pow, mul_one]
  rw [h1, add_pow, Finset.mul_sum]
  symm
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun a _ => a - q) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
    omega
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
    omega
  · intro b hb
    simp only [Finset.mem_range] at hb
    refine ⟨b + q, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_range] at ha
    have hq_sub : q + (a - q) = a := by omega
    have hV_sub : V - q - (a - q) = V - a := by omega
    rw [hV_sub]
    rw [show U ^ a = U ^ q * U ^ (a - q) by rw [← pow_add, hq_sub]]
    ring

/-- Key Bernstein divisibility lemma: for any `c : SlopeCase`, if `P` has `Y`-parity `ε`
and `v ≤ 2V + ε`, then `(X - C r₀)^k ∣ B_{i,r,a}(Z)` for every `a ≤ V` whose starting order
at `j ∈ {0, 2}` is at most `d` implies `(X - C r₀)^k ∣ P.taylorZ i j r d`. -/
theorem taylorZ_dvd_of_bernstein [CharZero K] [DecidableEq K] (P : AuxPoly K) (V ε : ℕ)
    (_hε : ε = 0 ∨ ε = 1) (hpar : ∀ m ∈ P.supp, m.v % 2 = ε)
    (hV : ∀ m ∈ P.supp, m.v / 2 ≤ V)
    (i : K) (r d : ℕ) (j : K) (hj : j = 0 ∨ j = 2)
    (r₀ : K) (k : ℕ)
    (hB : ∀ a ∈ Finset.range (V + 1),
      (if j = 0 then 2 * a + ε else V - a) ≤ d →
      (X - C r₀) ^ k ∣ P.bernsteinZ V i r a) :
    (X - C r₀) ^ k ∣ P.taylorZ i j r d := by
  let polyY : K[X][X] :=
    ∑ m ∈ P.supp,
      if r ≤ m.u then
        C (C (P.coeff m * (m.u.choose r : K) * i ^ (m.u - r)) * X ^ m.s) * (X : K[X][X]) ^ m.v
      else 0
  have hcoeff_polyY : (polyY.comp (X + C (C j))).coeff d = P.taylorZ i j r d := by
    unfold AuxPoly.taylorZ
    rw [show (polyY.comp (X + C (C j))) =
      ∑ m ∈ P.supp,
        if r ≤ m.u then
          C (C (P.coeff m * (m.u.choose r : K) * i ^ (m.u - r)) * X ^ m.s) * (X + C (C j)) ^ m.v
        else 0 from by
      dsimp only [polyY]
      rw [Polynomial.sum_comp]
      apply Finset.sum_congr rfl
      intro m _
      by_cases hru : r ≤ m.u <;> simp [hru]]
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    apply Finset.sum_congr rfl
    intro m _
    by_cases hru : r ≤ m.u
    · simp only [hru, true_and, ↓reduceIte, Polynomial.coeff_C_mul]
      rw [add_pow, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      have hterm_eq : ∀ t : ℕ,
          (X ^ t * C (C j) ^ (m.v - t) * ((m.v.choose t : ℕ) : K[X][X])).coeff d =
            if t = d then C (j ^ (m.v - t) * (m.v.choose t : K)) else 0 := by
        intro t
        have hconst : C (C j) ^ (m.v - t) * ((m.v.choose t : ℕ) : K[X][X]) =
            C (C (j ^ (m.v - t) * (m.v.choose t : K))) := by
          simp only [← map_pow, map_mul, map_natCast]
        rw [mul_assoc, hconst, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
        by_cases htd : t = d
        · subst htd; simp
        · simp [htd, Ne.symm htd]
      simp_rw [hterm_eq]
      by_cases hdv : d ≤ m.v
      · rw [Finset.sum_eq_single d]
        · simp only [hdv, ↓reduceIte, map_mul, map_pow, map_natCast]
          ring
        · intro t _ htd; simp [htd]
        · intro hnm; exact absurd (Finset.mem_range.mpr (by omega)) hnm
      · simp only [hdv, ↓reduceIte]
        rw [Finset.sum_eq_zero (fun t ht => by
          simp only [Finset.mem_range] at ht
          simp [show t ≠ d by omega]), mul_zero]
    · simp [hru]
  -- Express `polyY` in the Bernstein basis `Y^ε * U^a * (1 - U)^{V - a}`
  let U : K[X][X] := C (C (4⁻¹ : K)) * (X : K[X][X]) ^ 2
  have hpolyY_bern :
      polyY = (X : K[X][X]) ^ ε *
        ∑ a ∈ Finset.range (V + 1), U ^ a * (1 - U) ^ (V - a) * C (P.bernsteinZ V i r a) := by
    have h4 : (4 : K) ≠ 0 := by norm_num
    have hterm : ∀ m ∈ P.supp,
        (if r ≤ m.u then
          C (C (P.coeff m * (m.u.choose r : K) * i ^ (m.u - r)) * X ^ m.s) * (X : K[X][X]) ^ m.v
        else 0) =
        (X : K[X][X]) ^ ε *
          ∑ a ∈ Finset.range (V + 1),
            U ^ a * (1 - U) ^ (V - a) *
              C (if r ≤ m.u ∧ m.v / 2 ≤ a then
                C (P.coeff m * (m.u.choose r : K) * i ^ (m.u - r) *
                  (4 : K) ^ (m.v / 2) * ((V - m.v / 2).choose (a - m.v / 2) : K)) * X ^ m.s
              else 0) := by
      intro m hm
      by_cases hru : r ≤ m.u
      · have hmv : m.v = 2 * (m.v / 2) + ε := by have := hpar m hm; omega
        have hqV : m.v / 2 ≤ V := hV m hm
        have hXq : (X : K[X][X]) ^ m.v =
            (X : K[X][X]) ^ ε * C (C ((4 : K) ^ (m.v / 2))) * U ^ (m.v / 2) := by
          have h4inv : (C (C ((4 : K) ^ (m.v / 2))) : K[X][X]) * U ^ (m.v / 2) =
              ((X : K[X][X]) ^ 2) ^ (m.v / 2) := by
            dsimp only [U]
            rw [mul_pow, ← mul_assoc, ← map_pow, ← map_pow, ← map_mul, ← map_mul, ← mul_pow,
              mul_inv_cancel₀ h4, one_pow, map_one, map_one, one_mul]
          calc
            (X : K[X][X]) ^ m.v = (X : K[X][X]) ^ (2 * (m.v / 2) + ε) := by rw [← hmv]
            _ = ((X : K[X][X]) ^ 2) ^ (m.v / 2) * (X : K[X][X]) ^ ε := by rw [pow_add, pow_mul]
            _ = (C (C ((4 : K) ^ (m.v / 2))) * U ^ (m.v / 2)) * (X : K[X][X]) ^ ε := by rw [h4inv]
            _ = (X : K[X][X]) ^ ε * C (C ((4 : K) ^ (m.v / 2))) * U ^ (m.v / 2) := by ring
        simp only [hru, true_and, ↓reduceIte]
        rw [hXq, bernstein_basis_expand U (m.v / 2) V hqV]
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        by_cases hqa : m.v / 2 ≤ a
        · simp only [hqa, ↓reduceIte, map_mul, map_natCast]
          ring
        · simp [hqa]
      · simp [hru]
    calc
      polyY = ∑ m ∈ P.supp, (X : K[X][X]) ^ ε *
          ∑ a ∈ Finset.range (V + 1),
            U ^ a * (1 - U) ^ (V - a) *
              C (if r ≤ m.u ∧ m.v / 2 ≤ a then
                C (P.coeff m * (m.u.choose r : K) * i ^ (m.u - r) *
                  (4 : K) ^ (m.v / 2) * ((V - m.v / 2).choose (a - m.v / 2) : K)) * X ^ m.s
              else 0) := Finset.sum_congr rfl hterm
      _ = (X : K[X][X]) ^ ε * ∑ m ∈ P.supp,
          ∑ a ∈ Finset.range (V + 1),
            U ^ a * (1 - U) ^ (V - a) *
              C (if r ≤ m.u ∧ m.v / 2 ≤ a then
                C (P.coeff m * (m.u.choose r : K) * i ^ (m.u - r) *
                  (4 : K) ^ (m.v / 2) * ((V - m.v / 2).choose (a - m.v / 2) : K)) * X ^ m.s
              else 0) := (Finset.mul_sum _ _ _).symm
      _ = (X : K[X][X]) ^ ε * ∑ a ∈ Finset.range (V + 1),
          ∑ m ∈ P.supp,
            U ^ a * (1 - U) ^ (V - a) *
              C (if r ≤ m.u ∧ m.v / 2 ≤ a then
                C (P.coeff m * (m.u.choose r : K) * i ^ (m.u - r) *
                  (4 : K) ^ (m.v / 2) * ((V - m.v / 2).choose (a - m.v / 2) : K)) * X ^ m.s
              else 0) := by rw [Finset.sum_comm]
      _ = _ := by
        congr 1
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.mul_sum, ← map_sum]
        rfl
  rw [← hcoeff_polyY, hpolyY_bern]
  rw [Polynomial.mul_comp, Polynomial.sum_comp,
    Finset.mul_sum, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  apply Finset.dvd_sum
  intro a ha
  have hcomp_eq :
      (X : K[X][X]).comp (X + C (C j)) ^ ε *
        (U.comp (X + C (C j)) ^ a * (1 - U).comp (X + C (C j)) ^ (V - a) * C (P.bernsteinZ V i r a)) =
      (X + C (C j)) ^ ε * (U.comp (X + C (C j)) ^ a * (1 - U).comp (X + C (C j)) ^ (V - a)) *
        C (P.bernsteinZ V i r a) := by
    simp [Polynomial.X_comp]; ring
  have hrew : ((X : K[X][X]) ^ ε * (U ^ a * (1 - U) ^ (V - a) * C (P.bernsteinZ V i r a))).comp (X + C (C j)) =
      (X + C (C j)) ^ ε * (U.comp (X + C (C j)) ^ a * (1 - U).comp (X + C (C j)) ^ (V - a)) *
        C (P.bernsteinZ V i r a) := by
    rw [Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.mul_comp,
      Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.C_comp]
    exact hcomp_eq
  rw [← Polynomial.mul_comp, hrew, Polynomial.coeff_mul_C]
  set fac : K[X][X] := (X + C (C j)) ^ ε * (U.comp (X + C (C j)) ^ a * (1 - U).comp (X + C (C j)) ^ (V - a))
  by_cases hstart : (if j = 0 then 2 * a + ε else V - a) ≤ d
  · exact dvd_mul_of_dvd_right (hB a ha hstart) _
  · have hzero : fac.coeff d = 0 := by
      rcases hj with rfl | rfl
      · simp only [↓reduceIte] at hstart
        have hd_lt : d < 2 * a + ε := by omega
        have hX_pow : (X : K[X][X]) ^ (2 * a + ε) ∣ fac := by
          refine ⟨(C (C (4⁻¹ : K)) : K[X][X]) ^ a * (1 - U) ^ (V - a), ?_⟩
          simp only [fac, map_zero, add_zero, Polynomial.comp_X, U, mul_pow, pow_add, pow_mul]
          ring
        obtain ⟨q, hq⟩ := hX_pow
        rw [hq, Polynomial.coeff_X_pow_mul']
        simp [show ¬ 2 * a + ε ≤ d by omega]
      · simp only [show (2 : K) ≠ 0 by norm_num, ↓reduceIte] at hstart
        have hd_lt : d < V - a := by omega
        have h1U : (X : K[X][X]) ∣ (1 - U).comp (X + C (C (2 : K))) := by
          refine ⟨-(C (C (4⁻¹ : K)) : K[X][X]) * (X + C (C (4 : K))), ?_⟩
          simp only [U, Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
            Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp]
          have h4 : (4 : K) ≠ 0 := by norm_num
          have h4_1 : (C (C (4⁻¹ : K)) : K[X][X]) * (C (C (4 : K)) : K[X][X]) = 1 := by
            rw [← map_mul, ← map_mul, inv_mul_cancel₀ h4, map_one, map_one]
          have h4_2 : (C (C (4 : K)) : K[X][X]) = (C (C (2 : K)) : K[X][X]) * 2 := by
            rw [show (2 : K[X][X]) = C (C (2 : K)) by rw [map_ofNat, map_ofNat],
              ← map_mul, ← map_mul]; norm_num
          have h4_3 : (C (C (4 : K)) : K[X][X]) = (C (C (2 : K)) : K[X][X]) ^ 2 := by
            rw [← map_pow, ← map_pow]; norm_num
          calc
            (1 - C (C (4⁻¹ : K)) * (X + C (C (2 : K))) ^ 2 : K[X][X])
              = C (C (4⁻¹ : K)) * (C (C (4 : K)) - (X + C (C (2 : K))) ^ 2) := by
                rw [mul_sub, h4_1]
            _ = C (C (4⁻¹ : K)) * (C (C (2 : K)) ^ 2 - (X + C (C (2 : K))) ^ 2) := by
                rw [h4_3]
            _ = X * (-C (C (4⁻¹ : K)) * (X + C (C (2 : K)) * 2)) := by ring
            _ = X * (-C (C (4⁻¹ : K)) * (X + C (C (4 : K)))) := by rw [← h4_2]
        have hX_pow : (X : K[X][X]) ^ (V - a) ∣ fac := by
          have hdvd1 := pow_dvd_pow_of_dvd h1U (V - a)
          exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdvd1 _) _
        obtain ⟨q, hq⟩ := hX_pow
        rw [hq, Polynomial.coeff_X_pow_mul']
        simp [show ¬ V - a ≤ d by omega]
    rw [hzero, zero_mul]
    exact dvd_zero _

/-- Reflection symmetry in `X` and `Y` for `k = 5, l = 3`: negating either label
only multiplies `P.taylorZ` by `±1`. -/
theorem taylorZ_neg_left (P : AuxPoly K) (E : ℤ)
    (hu : ∀ m ∈ P.supp, (m.u : ℤ) % 2 = E % 2)
    (i j : K) (r d : ℕ) :
    P.taylorZ (-i) j r d = ((-1 : K) ^ (E.emod 2).toNat * (-1 : K) ^ r) • P.taylorZ i j r d := by
  unfold AuxPoly.taylorZ
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases h : r ≤ m.u ∧ d ≤ m.v
  · simp only [h, and_self, ↓reduceIte, Polynomial.smul_eq_C_mul, ← mul_assoc, ← C_mul]
    have hpow : (-i) ^ (m.u - r) = (-1 : K) ^ (m.u - r) * i ^ (m.u - r) := by
      rw [neg_eq_neg_one_mul, mul_pow]
    have hsign : (-1 : K) ^ (m.u - r) = (-1 : K) ^ (E.emod 2).toNat * (-1 : K) ^ r := by
      have h1 : m.u % 2 = (E.emod 2).toNat := by
        have := hu m hm; change m.u % 2 = (E % 2).toNat; omega
      have h2 : (-1 : K) ^ (m.u - r) * (-1 : K) ^ r = (-1 : K) ^ m.u := by
        rw [← pow_add, Nat.sub_add_cancel h.1]
      have h3 : (-1 : K) ^ m.u = (-1 : K) ^ (E.emod 2).toNat := by
        rw [show m.u = 2 * (m.u / 2) + m.u % 2 by omega, pow_add, pow_mul, h1]
        norm_num
      have h4 : (-1 : K) ^ r * (-1 : K) ^ r = 1 := by
        rw [← pow_add, show r + r = 2 * r by omega, pow_mul]; norm_num
      calc
        (-1 : K) ^ (m.u - r) = (-1 : K) ^ (m.u - r) * ((-1 : K) ^ r * (-1 : K) ^ r) := by
          rw [h4, mul_one]
        _ = ((-1 : K) ^ (m.u - r) * (-1 : K) ^ r) * (-1 : K) ^ r := by ring
        _ = (-1 : K) ^ (E.emod 2).toNat * (-1 : K) ^ r := by rw [h2, h3]
    rw [hpow, hsign]
    congr 2; ring
  · simp [h]

theorem taylorZ_neg_right (P : AuxPoly K) (C₀ : ℤ)
    (hv : ∀ m ∈ P.supp, (m.v : ℤ) % 2 = C₀ % 2)
    (i j : K) (r d : ℕ) :
    P.taylorZ i (-j) r d = ((-1 : K) ^ (C₀.emod 2).toNat * (-1 : K) ^ d) • P.taylorZ i j r d := by
  unfold AuxPoly.taylorZ
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  by_cases h : r ≤ m.u ∧ d ≤ m.v
  · simp only [h, and_self, ↓reduceIte, Polynomial.smul_eq_C_mul, ← mul_assoc, ← C_mul]
    have hpow : (-j) ^ (m.v - d) = (-1 : K) ^ (m.v - d) * j ^ (m.v - d) := by
      rw [neg_eq_neg_one_mul, mul_pow]
    have hsign : (-1 : K) ^ (m.v - d) = (-1 : K) ^ (C₀.emod 2).toNat * (-1 : K) ^ d := by
      have h1 : m.v % 2 = (C₀.emod 2).toNat := by
        have := hv m hm; change m.v % 2 = (C₀ % 2).toNat; omega
      have h2 : (-1 : K) ^ (m.v - d) * (-1 : K) ^ d = (-1 : K) ^ m.v := by
        rw [← pow_add, Nat.sub_add_cancel h.2]
      have h3 : (-1 : K) ^ m.v = (-1 : K) ^ (C₀.emod 2).toNat := by
        rw [show m.v = 2 * (m.v / 2) + m.v % 2 by omega, pow_add, pow_mul, h1]
        norm_num
      have h4 : (-1 : K) ^ d * (-1 : K) ^ d = 1 := by
        rw [← pow_add, show d + d = 2 * d by omega, pow_mul]; norm_num
      calc
        (-1 : K) ^ (m.v - d) = (-1 : K) ^ (m.v - d) * ((-1 : K) ^ d * (-1 : K) ^ d) := by
          rw [h4, mul_one]
        _ = ((-1 : K) ^ (m.v - d) * (-1 : K) ^ d) * (-1 : K) ^ d := by ring
        _ = (-1 : K) ^ (C₀.emod 2).toNat * (-1 : K) ^ d := by rw [h2, h3]
    rw [hpow, hsign]
    congr 2; ring
  · simp [h]

/-- Parity-forced zero at `i = 0` whenever `r ≢ E (mod 2)`. -/
theorem taylorZ_zero_left_of_parity (P : AuxPoly K) (E : ℤ)
    (hu : ∀ m ∈ P.supp, (m.u : ℤ) % 2 = E % 2)
    (j : K) (r d : ℕ) (hr : (r : ℤ) % 2 ≠ E % 2) :
    P.taylorZ 0 j r d = 0 := by
  unfold AuxPoly.taylorZ
  apply Finset.sum_eq_zero
  intro m hm
  by_cases h : r ≤ m.u ∧ d ≤ m.v
  · have hne : m.u - r ≠ 0 := by have := hu m hm; omega
    simp [h, zero_pow hne]
  · simp [h]

/-- Full bridge: rational Bernstein vanishing at nonnegative `(i, a)` implies
`FiveThreeWitness K c` for EVERY characteristic-zero field `K`. -/
theorem fiveThreeWitness_of_bernstein [CharZero K] [DecidableEq K]
    {c : SlopeCase} (hv : c.valid53) (P : AuxPoly ℚ)
    (hm₀ : topMono53 c ∈ P.supp) (hc₀ : P.coeff (topMono53 c) = 1)
    (hlow : ∀ m ∈ P.supp, m ≠ topMono53 c → IsLowerMono c m)
    (hBern : ∀ i ∈ ({0, 2, 4} : Finset ℚ),
      ∀ r ∈ Finset.range (c.n - c.A - c.B),
      (i = 0 → (r : ℤ) % 2 = c.E % 2) →
      ∀ a ∈ Finset.range (c.V + 1),
      ∀ j ∈ ({0, 2} : Finset ℚ),
      let d : ℕ := if j = 0 then 2 * a + (c.C.emod 2).toNat else c.V - a
      ∀ x' y' : ℕ, 0 < x' → 0 < y' → Nat.Coprime x' y' →
      c.A * x' + c.B * y' < c.n →
      let r₀ : ℚ := ((y' : ℚ) * (if i = 0 then 64 else if i = 2 then -96 else 384)) /
        ((x' : ℚ) * (if j = 0 then -4 else 8))
      (X - C r₀) ^ ((c.n : ℤ) - ((c.A + r : ℕ) : ℤ) * x' - ((c.B + d : ℕ) : ℤ) * y').toNat ∣
        P.bernsteinZ c.V i r a) :
    FiveThreeWitness K c := by
  have hk : c.k = 5 := hv.1
  have hl : c.l = 3 := hv.2.1
  have hsupp_allowed : ∀ m ∈ P.supp, AllowedSupport c m := by
    intro m hm
    by_cases he : m = topMono53 c
    · rw [he]; exact topMono53_allowed hv
    · exact (hlow m hm he).1
  have hs : ∀ m ∈ P.supp, m.s ≤ c.n := fun m hm => (hsupp_allowed m hm).1
  have hu_par : ∀ m ∈ P.supp, (m.u : ℤ) % 2 = c.E % 2 := by
    intro m hm
    have := (hsupp_allowed m hm).2.2.1
    unfold Mono3.weightE at this; rw [hk] at this; omega
  have hv_par_Z : ∀ m ∈ P.supp, (m.v : ℤ) % 2 = c.C % 2 := by
    intro m hm
    have := (hsupp_allowed m hm).2.2.2
    unfold Mono3.weightH at this; rw [hl] at this; omega
  have hv_par : ∀ m ∈ P.supp, m.v % 2 = (c.C.emod 2).toNat := by
    intro m hm; have := hv_par_Z m hm; change m.v % 2 = (c.C % 2).toNat; omega
  have hv_le_V : ∀ m ∈ P.supp, m.v / 2 ≤ c.V := by
    intro m hm
    have h1 := (hsupp_allowed m hm).2.1
    have h2 := hv_par m hm
    omega
  have hpos_rat : ∀ i ∈ ({0, 2, 4} : Finset ℚ), ∀ j ∈ ({0, 2} : Finset ℚ),
      ∀ r d x' y' : ℕ, 0 < x' → 0 < y' → Nat.Coprime x' y' →
      let r₀ : ℚ := ((y' : ℚ) * (if i = 0 then 64 else if i = 2 then -96 else 384)) /
        ((x' : ℚ) * (if j = 0 then -4 else 8))
      (X - C r₀) ^ ((c.n : ℤ) - ((c.A + r : ℕ) : ℤ) * x' - ((c.B + d : ℕ) : ℤ) * y').toNat ∣
        P.taylorZ i j r d := by
    intro i hi j hj r d x' y' hx' hy' hcop r₀
    by_cases hzero_exp : ((c.n : ℤ) - ((c.A + r : ℕ) : ℤ) * x' - ((c.B + d : ℕ) : ℤ) * y').toNat = 0
    · rw [hzero_exp, pow_zero]; exact one_dvd _
    · have hexp_pos : 0 < (c.n : ℤ) - ((c.A + r : ℕ) : ℤ) * x' - ((c.B + d : ℕ) : ℤ) * y' := by
        omega
      have hr_lt : r < c.n - c.A - c.B := by
        have hx1 : (1 : ℤ) ≤ x' := by omega
        have hy1 : (1 : ℤ) ≤ y' := by omega
        have hpos_r : (r : ℤ) < (c.n : ℤ) - c.A - c.B := by
          push_cast at hexp_pos
          nlinarith
        omega
      have hAB_lt : c.A * x' + c.B * y' < c.n := by
        have hx1 : (0 : ℤ) ≤ x' := by omega
        have hy1 : (0 : ℤ) ≤ y' := by omega
        have : ((c.A * x' + c.B * y' : ℕ) : ℤ) < (c.n : ℤ) := by
          push_cast at hexp_pos ⊢; nlinarith
        exact_mod_cast this
      by_cases hpar_skip : i = 0 ∧ (r : ℤ) % 2 ≠ c.E % 2
      · rw [hpar_skip.1, taylorZ_zero_left_of_parity P c.E hu_par j r d hpar_skip.2]
        exact dvd_zero _
      · have hpi : i = 0 → (r : ℤ) % 2 = c.E % 2 := fun h0 => by
          by_contra hne; exact hpar_skip ⟨h0, hne⟩
        apply taylorZ_dvd_of_bernstein P c.V (c.C.emod 2).toNat
          (by change (c.C % 2).toNat = 0 ∨ (c.C % 2).toNat = 1; omega)
          hv_par hv_le_V i r d j
          (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hj)
          r₀ _
        intro a ha hstart
        have hstep := hBern i hi r (Finset.mem_range.mpr hr_lt) hpi a ha j hj x' y' hx' hy' hcop hAB_lt
        have hdvd_mono :
            ((c.n : ℤ) - ((c.A + r : ℕ) : ℤ) * x' - ((c.B + d : ℕ) : ℤ) * y').toNat ≤
            ((c.n : ℤ) - ((c.A + r : ℕ) : ℤ) * x' -
              ((c.B + (if j = 0 then 2 * a + (c.C.emod 2).toNat else c.V - a) : ℕ) : ℤ) * y').toNat := by
          have hy_nn : (0 : ℤ) ≤ y' := by omega
          have hmul : ((c.B + (if j = 0 then 2 * a + (c.C.emod 2).toNat else c.V - a) : ℕ) : ℤ) * y' ≤
              ((c.B + d : ℕ) : ℤ) * y' :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.add_le_add_left hstart c.B)) hy_nn
          omega
        exact (pow_dvd_pow _ hdvd_mono).trans hstep
  have hcast_dvd : ∀ (i j : ℚ) (r d : ℕ) (r₀ : ℚ) (m : ℕ),
      (X - C r₀) ^ m ∣ P.taylorZ i j r d →
      (X - C (r₀ : K)) ^ m ∣ (P.mapRat K).taylorZ (i : K) (j : K) r d := by
    intro i j r d r₀ m hdvd
    rw [AuxPoly.taylorZ_mapRat]
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨q.map (Rat.castHom K), ?_⟩
    have hm := congrArg (Polynomial.map (Rat.castHom K)) hq
    simpa only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, eq_ratCast] using hm
  refine ⟨P.mapRat K, hm₀, by simp [AuxPoly.mapRat, hc₀], hs, hlow, ?_⟩
  intro i hi j hj r d x' y' hx' hy' hcop
  have hHi_abs : ∀ (iq : ℚ), iq ∈ ({0, 2, 4} : Finset ℚ) →
      (∏ t ∈ (labelsFive K).erase (iq : K), ((iq : K) - t)) =
        ((if iq = 0 then (64 : ℚ) else if iq = 2 then -96 else 384) : K) ∧
      (∏ t ∈ (labelsFive K).erase (-(iq : K)), (-(iq : K) - t)) =
        ((if iq = 0 then (64 : ℚ) else if iq = 2 then -96 else 384) : K) := by
    intro iq hiq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiq
    rcases hiq with rfl | rfl | rfl
    · simp only [↓reduceIte, Rat.cast_zero, neg_zero]
      exact ⟨by simpa using labelsFive_deriv_zero (K := K), by simpa using labelsFive_deriv_zero (K := K)⟩
    · norm_num
      exact ⟨labelsFive_deriv_two (K := K), labelsFive_deriv_neg_two (K := K)⟩
    · norm_num
      exact ⟨labelsFive_deriv_four (K := K), labelsFive_deriv_neg_four (K := K)⟩
  have hLj_abs : ∀ (jq : ℚ), jq ∈ ({0, 2} : Finset ℚ) →
      (∏ t ∈ (labelsThree K).erase (jq : K), ((jq : K) - t)) =
        ((if jq = 0 then (-4 : ℚ) else 8) : K) ∧
      (∏ t ∈ (labelsThree K).erase (-(jq : K)), (-(jq : K) - t)) =
        ((if jq = 0 then (-4 : ℚ) else 8) : K) := by
    intro jq hjq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hjq
    rcases hjq with rfl | rfl
    · simp only [↓reduceIte, Rat.cast_zero, neg_zero]
      exact ⟨by simpa using labelsThree_deriv_zero (K := K), by simpa using labelsThree_deriv_zero (K := K)⟩
    · norm_num
      exact ⟨labelsThree_deriv_two (K := K), labelsThree_deriv_neg_two (K := K)⟩
  have hneg_dvd_left : ∀ (i0 j0 : K) (r0 d0 : ℕ) (a0 : K) (m0 : ℕ),
      (X - C a0) ^ m0 ∣ (P.mapRat K).taylorZ i0 j0 r0 d0 →
      (X - C a0) ^ m0 ∣ (P.mapRat K).taylorZ (-i0) j0 r0 d0 := by
    intro i0 j0 r0 d0 a0 m0 hd
    rw [taylorZ_neg_left (P.mapRat K) c.E (fun m hm => hu_par m hm)]
    rw [Polynomial.smul_eq_C_mul]
    exact dvd_mul_of_dvd_right hd _
  have hneg_dvd_right : ∀ (i0 j0 : K) (r0 d0 : ℕ) (a0 : K) (m0 : ℕ),
      (X - C a0) ^ m0 ∣ (P.mapRat K).taylorZ i0 j0 r0 d0 →
      (X - C a0) ^ m0 ∣ (P.mapRat K).taylorZ i0 (-j0) r0 d0 := by
    intro i0 j0 r0 d0 a0 m0 hd
    rw [taylorZ_neg_right (P.mapRat K) c.C (fun m hm => hv_par_Z m hm)]
    rw [Polynomial.smul_eq_C_mul]
    exact dvd_mul_of_dvd_right hd _
  -- Split `i ∈ {-4,-2,0,2,4}` and `j ∈ {-2,0,2}` into nonnegative representatives + reflection
  have h_exists_i : ∃ iq ∈ ({0, 2, 4} : Finset ℚ), i = (iq : K) ∨ i = -(iq : K) := by
    unfold labelsFive at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · exact ⟨4, by simp, Or.inr (by norm_num)⟩
    · exact ⟨2, by simp, Or.inr (by norm_num)⟩
    · exact ⟨0, by simp, Or.inl (by norm_num)⟩
    · exact ⟨2, by simp, Or.inl (by norm_num)⟩
    · exact ⟨4, by simp, Or.inl (by norm_num)⟩
  have h_exists_j : ∃ jq ∈ ({0, 2} : Finset ℚ), j = (jq : K) ∨ j = -(jq : K) := by
    unfold labelsThree at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl
    · exact ⟨2, by simp, Or.inr (by norm_num)⟩
    · exact ⟨0, by simp, Or.inl (by norm_num)⟩
    · exact ⟨2, by simp, Or.inl (by norm_num)⟩
  obtain ⟨iq, hiq, hi_eq⟩ := h_exists_i
  obtain ⟨jq, hjq, hj_eq⟩ := h_exists_j
  have hbase := hcast_dvd iq jq r d _ _ (hpos_rat iq hiq jq hjq r d x' y' hx' hy' hcop)
  have hbase' :
      (X - C (((y' : K) * ((if iq = 0 then (64 : ℚ) else if iq = 2 then -96 else 384) : K)) /
        ((x' : K) * ((if jq = 0 then (-4 : ℚ) else 8) : K)))) ^
      ((c.n : ℤ) - ((c.A + r : ℕ) : ℤ) * x' - ((c.B + d : ℕ) : ℤ) * y').toNat ∣
      (P.mapRat K).taylorZ (iq : K) (jq : K) r d := by
    convert hbase using 3
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiq hjq
    rcases hiq with rfl | rfl | rfl <;> rcases hjq with rfl | rfl <;> simp
  have hder_i := hHi_abs iq hiq
  have hder_j := hLj_abs jq hjq
  rcases hi_eq with rfl | rfl <;> rcases hj_eq with rfl | rfl
  · dsimp only; rw [hder_i.1, hder_j.1]; exact hbase'
  · dsimp only; rw [hder_i.1, hder_j.2]; exact hneg_dvd_right _ _ _ _ _ _ hbase'
  · dsimp only; rw [hder_i.2, hder_j.1]; exact hneg_dvd_left _ _ _ _ _ _ hbase'
  · dsimp only; rw [hder_i.2, hder_j.2]; exact hneg_dvd_left _ _ _ _ _ _ (hneg_dvd_right _ _ _ _ _ _ hbase')

end BernsteinAndReflection

end
end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.taylorZ_dvd_of_bernstein
#print axioms Conjectures.Erdos.P931.taylorZ_neg_left
#print axioms Conjectures.Erdos.P931.taylorZ_neg_right
#print axioms Conjectures.Erdos.P931.taylorZ_zero_left_of_parity
#print axioms Conjectures.Erdos.P931.fiveThreeWitness_of_bernstein

