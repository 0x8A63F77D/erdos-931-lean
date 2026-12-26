module
public import Conjectures.Erdos.P931.FiveThreeBridge
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Exact rational solvability from a modular matrix inverse and scaled Taylor rows

Stage C (part 2): provides the minimal, `JetCore`-free linear-algebra bridge
needed for the full-row-rank `(5, 3)` systems (`l = 3`, `λ = 0`):
1. `exists_rat_sol_of_mod_inv`: if a square `R × R` submatrix `M` of `U ∈ ℤ^{R×N}`
   admits an inverse `M_inv` over `ZMod p` (`p > 1`), then `det M ≠ 0` over `ℤ`
   and hence over `ℚ`, yielding an exact rational solution `U x + v = 0`.
2. `dvd_of_scaled_taylor_rows`: vanishing of the `q^{n-c}`-scaled Taylor rows of
   `B ∈ ℚ[X]` (`∀ s, B.coeff s ≠ 0 → s ≤ n`) at `p / q` (`q > 0`) for all `c < m`
   implies `(X - C (p / q)) ^ m ∣ B`.
3. `packRow` / `packedDot_mod_eq` / `checkPackedInv_sound`: certifies
   `N_mat * M_mat = 1` in `Matrix (Fin R) (Fin R) (ZMod p)` using 30-bit-packed
   `Nat` arithmetic in pure kernel reduction (`decide +kernel`), with no
   `native_decide` and no extra axioms.
-/

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators

section ModInvToRat

/-- A modular inverse of an `R × R` submatrix of `U` certifies `det ≠ 0` over `ℤ`
and hence yields an exact rational solution to `U x + v = 0`. -/
theorem exists_rat_sol_of_mod_inv {R N p : ℕ} (hp : 1 < p)
    (U : Matrix (Fin R) (Fin N) ℤ) (v : Fin R → ℤ)
    (cols : Fin R → Fin N) (hcols : Function.Injective cols)
    (M_inv : Matrix (Fin R) (Fin R) (ZMod p))
    (hinv : M_inv * (U.submatrix id cols).map (Int.castRingHom (ZMod p)) = 1) :
    ∃ x : Fin N → ℚ, ∀ i : Fin R, (∑ j : Fin N, (U i j : ℚ) * x j) + (v i : ℚ) = 0 := by
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
  let M : Matrix (Fin R) (Fin R) ℤ := U.submatrix id cols
  have hdet_mul : M_inv.det * (M.map (Int.castRingHom (ZMod p))).det = 1 := by
    have h := congrArg Matrix.det hinv
    rwa [Matrix.det_mul, Matrix.det_one] at h
  have hdet_mod_ne : (M.map (Int.castRingHom (ZMod p))).det ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hdet_mul
    exact zero_ne_one hdet_mul
  have hdet_int_ne : M.det ≠ 0 := by
    intro hz
    apply hdet_mod_ne
    have hmap : ((Int.castRingHom (ZMod p)).mapMatrix M).det =
        (Int.castRingHom (ZMod p)) M.det := (RingHom.map_det _ M).symm
    change ((Int.castRingHom (ZMod p)).mapMatrix M).det = 0
    rw [hmap, hz, map_zero]
  let Mq : Matrix (Fin R) (Fin R) ℚ := M.map (Int.castRingHom ℚ)
  have hdet_q_ne : Mq.det ≠ 0 := by
    have hmap : ((Int.castRingHom ℚ).mapMatrix M).det =
        (Int.castRingHom ℚ) M.det := (RingHom.map_det _ M).symm
    change ((Int.castRingHom ℚ).mapMatrix M).det ≠ 0
    rw [hmap]
    change (M.det : ℚ) ≠ 0
    exact_mod_cast hdet_int_ne
  have hunit : IsUnit Mq.det := isUnit_iff_ne_zero.mpr hdet_q_ne
  let y : Fin R → ℚ := Mq⁻¹.mulVec (fun i => -(v i : ℚ))
  have hMy : ∀ i : Fin R, ∑ k : Fin R, Mq i k * y k = -(v i : ℚ) := by
    intro i
    have hmul : Mq.mulVec y = fun i => -(v i : ℚ) := by
      change Mq.mulVec (Mq⁻¹.mulVec _) = _
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Mq hunit, Matrix.one_mulVec]
    simpa [Matrix.mulVec, dotProduct] using congrFun hmul i
  let x : Fin N → ℚ := fun j =>
    if h : ∃ k : Fin R, cols k = j then y h.choose else 0
  refine ⟨x, fun i => ?_⟩
  have hsum : ∑ j : Fin N, (U i j : ℚ) * x j = ∑ k : Fin R, Mq i k * y k := by
    have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin N => ¬ ∃ k : Fin R, cols k = j),
        (U i j : ℚ) * x j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hn : ¬ ∃ k : Fin R, cols k = j := (Finset.mem_filter.mp hj).2
      simp [x, hn]
    have hsplit : ∑ j : Fin N, (U i j : ℚ) * x j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin N => ∃ k : Fin R, cols k = j),
          (U i j : ℚ) * x j := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin N => ∃ k : Fin R, cols k = j), hzero, add_zero]
    rw [hsplit]
    symm
    refine Finset.sum_bij (fun k _ => cols k) ?_ ?_ ?_ ?_
    · intro k _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨k, rfl⟩
    · intro a _ b _ hab; exact hcols hab
    · intro j hj
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hj).2
      exact ⟨k, Finset.mem_univ _, hk⟩
    · intro k _
      have hex : ∃ k' : Fin R, cols k' = cols k := ⟨k, rfl⟩
      have hch : hex.choose = k := hcols hex.choose_spec
      simp only [x, dite_eq_left hex, hch, Mq, M, Matrix.map_apply, Matrix.submatrix_apply,
        id_eq, Int.coe_castRingHom]
  rw [hsum, hMy i, neg_add_cancel]

end ModInvToRat

section ScaledTaylorRows

/-- Taylor coefficient of `B(X + C r₀)` at degree `c`. -/
theorem coeff_comp_add_C {K : Type*} [Field K] (B : K[X]) (n : ℕ)
    (hdeg : ∀ s : ℕ, B.coeff s ≠ 0 → s ≤ n) (r₀ : K) (c : ℕ) :
    (B.comp (X + C r₀)).coeff c =
      ∑ s ∈ Finset.range (n + 1),
        if c ≤ s then B.coeff s * (s.choose c : K) * r₀ ^ (s - c) else 0 := by
  have hB : B = ∑ s ∈ Finset.range (n + 1), C (B.coeff s) * X ^ s := by
    ext k
    change B.coeff k = (lcoeff K k) (∑ s ∈ Finset.range (n + 1), C (B.coeff s) * X ^ s)
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hk : k ≤ n
    · rw [Finset.sum_eq_single k]
      · simp
      · intro s _ hs; simp [hs.symm]
      · intro hnm; exact absurd (Finset.mem_range.mpr (by omega)) hnm
    · rw [show B.coeff k = 0 from by by_contra hne; exact hk (hdeg k hne)]
      symm
      apply Finset.sum_eq_zero
      intro s hs
      simp only [Finset.mem_range] at hs
      simp [show k ≠ s by omega]
  conv_lhs => rw [hB]
  rw [Polynomial.sum_comp, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]
  apply Finset.sum_congr rfl
  intro s _
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
    Polynomial.coeff_C_mul]
  have hterm_eq : ∀ t : ℕ,
      (X ^ t * C r₀ ^ (s - t) * (s.choose t : K[X])).coeff c =
        if t = c then (s.choose t : K) * r₀ ^ (s - t) else 0 := by
    intro t
    have hconst : C r₀ ^ (s - t) * (s.choose t : K[X]) =
        C (r₀ ^ (s - t) * (s.choose t : K)) := by
      simp only [← map_pow, map_mul, map_natCast]
    rw [mul_assoc, hconst, Polynomial.coeff_mul_C, Polynomial.coeff_X_pow]
    by_cases htc : t = c
    · subst htc; simp [mul_comm]
    · simp [htc, Ne.symm htc]
  by_cases hcs : c ≤ s
  · simp only [hcs, ↓reduceIte]
    rw [add_pow]
    change B.coeff s * (lcoeff K c) (∑ t ∈ Finset.range (s + 1), X ^ t * C r₀ ^ (s - t) * (s.choose t : K[X])) = _
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply]
    simp_rw [hterm_eq]
    rw [Finset.sum_eq_single c]
    · simp; ring
    · intro t _ htc; simp [htc]
    · intro hnm; exact absurd (Finset.mem_range.mpr (by omega)) hnm
  · simp only [hcs, ↓reduceIte]
    rw [add_pow]
    change B.coeff s * (lcoeff K c) (∑ t ∈ Finset.range (s + 1), X ^ t * C r₀ ^ (s - t) * (s.choose t : K[X])) = 0
    rw [map_sum]
    simp only [Polynomial.lcoeff_apply]
    simp_rw [hterm_eq]
    rw [Finset.sum_eq_zero (fun t ht => by
      simp only [Finset.mem_range] at ht
      simp [show t ≠ c by omega]), mul_zero]

/-- Vanishing of the `q^{n-c}`-scaled Taylor rows of `B ∈ ℚ[X]` at `p / q` (`q > 0`)
for all `c < m` implies `(X - C (p / q)) ^ m ∣ B`. -/
theorem dvd_of_scaled_taylor_rows (B : ℚ[X]) (n : ℕ)
    (hdeg : ∀ s : ℕ, B.coeff s ≠ 0 → s ≤ n)
    (p : ℤ) (q : ℕ) (hq : 0 < q) (m : ℕ)
    (hrows : ∀ c < m,
      ∑ s ∈ Finset.range (n + 1),
        (if c ≤ s then B.coeff s * (s.choose c : ℚ) * (p : ℚ) ^ (s - c) * (q : ℚ) ^ (n - s) else 0) = 0) :
    (X - C ((p : ℚ) / (q : ℚ))) ^ m ∣ B := by
  have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hq)
  set r₀ : ℚ := (p : ℚ) / (q : ℚ)
  have hcoeff0 : ∀ c < m, (B.comp (X + C r₀)).coeff c = 0 := by
    intro c hc
    rw [coeff_comp_add_C B n hdeg r₀ c]
    by_cases hcn : c ≤ n
    · have hscaled :
          (q : ℚ) ^ (n - c) *
            ∑ s ∈ Finset.range (n + 1),
              (if c ≤ s then B.coeff s * (s.choose c : ℚ) * r₀ ^ (s - c) else 0) = 0 := by
        rw [Finset.mul_sum]
        calc
          ∑ s ∈ Finset.range (n + 1),
              (q : ℚ) ^ (n - c) *
                (if c ≤ s then B.coeff s * (s.choose c : ℚ) * r₀ ^ (s - c) else 0)
            = ∑ s ∈ Finset.range (n + 1),
                (if c ≤ s then B.coeff s * (s.choose c : ℚ) * (p : ℚ) ^ (s - c) * (q : ℚ) ^ (n - s) else 0) := by
              apply Finset.sum_congr rfl
              intro s hs
              simp only [Finset.mem_range] at hs
              by_cases hcs : c ≤ s
              · simp only [hcs, ↓reduceIte]
                have hqsplit : (q : ℚ) ^ (n - c) = (q : ℚ) ^ (s - c) * (q : ℚ) ^ (n - s) := by
                  rw [← pow_add, show (s - c) + (n - s) = n - c by omega]
                rw [hqsplit]
                change ((q : ℚ) ^ (s - c) * (q : ℚ) ^ (n - s)) *
                  (B.coeff s * (s.choose c : ℚ) * ((p : ℚ) / (q : ℚ)) ^ (s - c)) = _
                rw [div_pow]
                have hqs : (q : ℚ) ^ (s - c) ≠ 0 := pow_ne_zero _ hq_ne
                field_simp [hqs]
              · simp [hcs]
          _ = 0 := hrows c hc
      exact (mul_eq_zero.mp hscaled).resolve_left (pow_ne_zero _ hq_ne)
    · apply Finset.sum_eq_zero
      intro s hs
      simp only [Finset.mem_range] at hs
      simp [show ¬ c ≤ s by omega]
  have hdvdX : (X : ℚ[X]) ^ m ∣ B.comp (X + C r₀) :=
    Polynomial.X_pow_dvd_iff.mpr hcoeff0
  obtain ⟨Q, hQ⟩ := hdvdX
  refine ⟨Q.comp (X - C r₀), ?_⟩
  have hcomp := congrArg (fun f : ℚ[X] => f.comp (X - C r₀)) hQ
  have hlhs : (B.comp (X + C r₀)).comp (X - C r₀) = B := by
    rw [Polynomial.comp_assoc]
    simp
  rw [hlhs, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp] at hcomp
  exact hcomp

end ScaledTaylorRows

section PackedModMul

/-- Pack a list of natural numbers using fixed base `2 ^ B`. -/
def packLimbs (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: as => a + (packLimbs B as <<< B)

/-- Unpack slot `j` from a base-`2^B` packed natural number. -/
def getLimb (B x j : ℕ) : ℕ :=
  (x >>> (j * B)) % (1 <<< B)

theorem getLimb_packLimbs_eq (B : ℕ) :
    ∀ (xs : List ℕ), (∀ a ∈ xs, a < 1 <<< B) → ∀ j : ℕ,
      getLimb B (packLimbs B xs) j = xs.getD j 0
  | [], _, j => by simp [packLimbs, getLimb, Nat.zero_shiftRight]
  | a :: as, hlt, 0 => by
    have ha : a < 1 <<< B := hlt a (List.mem_cons_self ..)
    unfold getLimb packLimbs
    simp only [Nat.zero_mul, Nat.shiftRight_zero, Nat.shiftLeft_eq, one_mul]
    have ha' : a < 2 ^ B := by simpa [Nat.shiftLeft_eq] using ha
    rw [Nat.add_comm, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ha']
    simp
  | a :: as, hlt, j + 1 => by
    have ha : a < 1 <<< B := hlt a (List.mem_cons_self ..)
    have has : ∀ b ∈ as, b < 1 <<< B := fun b hb => hlt b (List.mem_cons_of_mem _ hb)
    unfold getLimb packLimbs
    rw [show (j + 1) * B = B + j * B by ring, Nat.shiftRight_add]
    have hshift : (a + (packLimbs B as <<< B)) >>> B = packLimbs B as := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.add_comm, Nat.mul_comm,
        Nat.mul_add_div (Nat.two_pow_pos B)]
      have hdiv0 : a / 2 ^ B = 0 := Nat.div_eq_of_lt (by simpa [Nat.shiftLeft_eq] using ha)
      rw [hdiv0, add_zero]
    rw [hshift]
    simpa [getLimb] using getLimb_packLimbs_eq B as has j

theorem packLimbs_scale (B a : ℕ) :
    ∀ xs : List ℕ, a * packLimbs B xs = packLimbs B (xs.map (a * ·))
  | [] => by simp [packLimbs]
  | x :: xs => by
    simp only [packLimbs, List.map_cons, Nat.mul_add, Nat.shiftLeft_eq]
    rw [← packLimbs_scale B a xs]
    ring

/-- Elementwise sum of equal-length natural vectors (padded with zeros on the shorter side). -/
def vecAdd : List ℕ → List ℕ → List ℕ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: vecAdd xs ys

theorem packLimbs_vecAdd (B : ℕ) :
    ∀ xs ys : List ℕ, packLimbs B xs + packLimbs B ys = packLimbs B (vecAdd xs ys)
  | [], ys => by simp [packLimbs, vecAdd]
  | x :: xs, [] => by simp [packLimbs, vecAdd]
  | x :: xs, y :: ys => by
    simp only [packLimbs, vecAdd, Nat.shiftLeft_eq]
    rw [← packLimbs_vecAdd B xs ys]
    ring

theorem vecAdd_getD :
    ∀ (xs ys : List ℕ) (j : ℕ), (vecAdd xs ys).getD j 0 = xs.getD j 0 + ys.getD j 0
  | [], ys, j => by simp [vecAdd]
  | x :: xs, [], j => by simp [vecAdd]
  | x :: xs, y :: ys, 0 => by simp [vecAdd]
  | x :: xs, y :: ys, j + 1 => by
    change (vecAdd xs ys).getD j 0 = xs.getD j 0 + ys.getD j 0
    exact vecAdd_getD xs ys j

/-- Exact linear combination of natural row vectors. -/
def listLinComb : List ℕ → List (List ℕ) → List ℕ
  | a :: as, r :: rows => vecAdd (r.map (a * ·)) (listLinComb as rows)
  | _, _ => []

/-- Packed linear combination of row integers `∑_k a_k * row_k`. -/
def packedLinComb : List ℕ → List ℕ → ℕ
  | a :: as, b :: bs => a * b + packedLinComb as bs
  | _, _ => 0

theorem packedLinComb_eq_packLimbs (B : ℕ) :
    ∀ (as : List ℕ) (rows : List (List ℕ)),
      packedLinComb as (rows.map (packLimbs B)) = packLimbs B (listLinComb as rows)
  | [], _ => by simp [packedLinComb, listLinComb, packLimbs]
  | _ :: _, [] => by simp [packedLinComb, listLinComb, packLimbs]
  | a :: as, r :: rows => by
    simp only [List.map_cons, packedLinComb, listLinComb]
    rw [packLimbs_scale, packedLinComb_eq_packLimbs B as rows, packLimbs_vecAdd]

theorem listLinComb_getD :
    ∀ (as : List ℕ) (rows : List (List ℕ)) (j : ℕ),
      (listLinComb as rows).getD j 0 =
        (as.zipWith (fun a r => a * r.getD j 0) rows).sum
  | [], _, _ => by simp [listLinComb]
  | _ :: _, [], _ => by simp [listLinComb]
  | a :: as, r :: rows, j => by
    simp only [listLinComb, List.zipWith_cons_cons, List.sum_cons]
    rw [vecAdd_getD, listLinComb_getD as rows j]
    congr 1
    by_cases hj : j < r.length
    · simp [List.getD_eq_getElem?_getD, hj]
    · have hj' : r.length ≤ j := Nat.le_of_not_lt hj
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simpa using hj')]

/-- Unpacking a packed linear combination recovers exact dot products modulo no overflow. -/
theorem getLimb_packedLinComb (B : ℕ) (as : List ℕ) (rows : List (List ℕ))
    (hlt : ∀ v ∈ listLinComb as rows, v < 1 <<< B) (j : ℕ) :
    getLimb B (packedLinComb as (rows.map (packLimbs B))) j =
      (as.zipWith (fun a r => a * r.getD j 0) rows).sum := by
  rw [packedLinComb_eq_packLimbs, getLimb_packLimbs_eq B _ hlt j, listLinComb_getD]

/-- Kernel-checkable check that every limb `0 ≤ j < width` of a packed natural number
agrees modulo `p` with the `i`-th standard basis vector `δ_{i,j}`. -/
def checkIdentityRow (B p width i x : ℕ) : Bool :=
  (List.range width).all fun j =>
    decide (((x >>> (j * B)) % (1 <<< B)) % p = if i = j then 1 else 0)

theorem checkIdentityRow_sound {B p width i x : ℕ}
    (h : checkIdentityRow B p width i x = true) {j : ℕ} (hj : j < width) :
    getLimb B x j % p = if i = j then 1 else 0 := by
  unfold checkIdentityRow at h
  exact of_decide_eq_true (List.all_eq_true.mp h j (List.mem_range.mpr hj))

/-- Soundness of checking `N * M = 1` over `ZMod p` via packed rows. -/
theorem mod_inv_of_packed_check {R p B : ℕ} (hp : 1 < p)
    (N_rows M_rows : List (List ℕ))
    (hNlen : N_rows.length = R) (hMlen : M_rows.length = R)
    (hNrows_len : ∀ r ∈ N_rows, r.length ≤ R)
    (hNbound : ∀ r ∈ N_rows, ∀ a ∈ r, a < p)
    (hMbound : ∀ r ∈ M_rows, ∀ b ∈ r, b < p)
    (hno_overflow : R * (p - 1) * (p - 1) < 1 <<< B)
    (hcheck :
      let mPacked := M_rows.map (packLimbs B)
      (List.range R).all (fun i =>
        checkIdentityRow B p R i (packedLinComb (N_rows.getD i []) mPacked)) = true) :
    let N_mat : Matrix (Fin R) (Fin R) (ZMod p) :=
      fun i j => ((N_rows.getD i.val []).getD j.val 0 : ZMod p)
    let M_mat : Matrix (Fin R) (Fin R) (ZMod p) :=
      fun i j => ((M_rows.getD i.val []).getD j.val 0 : ZMod p)
    N_mat * M_mat = 1 := by
  intro N_mat M_mat
  have : NeZero p := ⟨by omega⟩
  have hmem_lin : ∀ (as : List ℕ) (rows : List (List ℕ)),
      as.length ≤ R →
      (∀ a ∈ as, a < p) →
      (∀ r ∈ rows, ∀ b ∈ r, b < p) →
      ∀ v ∈ listLinComb as rows, v ≤ as.length * (p - 1) * (p - 1) := by
    intro as
    induction as with
    | nil =>
      intro rows _ _ _ v hv
      simp [listLinComb] at hv
    | cons a as ih =>
      intro rows hlen ha hr v hv
      cases rows with
      | nil => simp [listLinComb] at hv
      | cons r rows =>
        simp only [listLinComb] at hv
        have ha0 : a ≤ p - 1 := by have := ha a (List.mem_cons_self ..); omega
        have hvec : ∀ (xs ys : List ℕ) (w : ℕ), w ∈ vecAdd xs ys →
            (∃ x ∈ xs, ∃ y ∈ ys, w = x + y) ∨ w ∈ xs ∨ w ∈ ys := by
          intro xs
          induction xs with
          | nil => intro ys w hw; exact Or.inr (Or.inr hw)
          | cons x xs ihx =>
            intro ys w hw
            cases ys with
            | nil => exact Or.inr (Or.inl hw)
            | cons y ys =>
              simp only [vecAdd, List.mem_cons] at hw
              rcases hw with rfl | hrest
              · exact Or.inl ⟨x, List.mem_cons_self .., y, List.mem_cons_self .., rfl⟩
              · rcases ihx ys w hrest with ⟨x', hx', y', hy', rfl⟩ | h1 | h2
                · exact Or.inl ⟨x', List.mem_cons_of_mem _ hx', y', List.mem_cons_of_mem _ hy', rfl⟩
                · exact Or.inr (Or.inl (List.mem_cons_of_mem _ h1))
                · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h2))
        have hhead : ∀ x ∈ r.map (a * ·), x ≤ (p - 1) * (p - 1) := by
          intro x hx
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
          have hb0 : b ≤ p - 1 := by have := hr r (List.mem_cons_self ..) b hb; omega
          exact Nat.mul_le_mul ha0 hb0
        have htail : ∀ y ∈ listLinComb as rows, y ≤ as.length * (p - 1) * (p - 1) :=
          ih rows (by simp only [List.length_cons] at hlen; omega)
            (fun a' ha' => ha a' (List.mem_cons_of_mem _ ha'))
            (fun r' hr' b hb => hr r' (List.mem_cons_of_mem _ hr') b hb)
        have hstep : (p - 1) * (p - 1) + as.length * (p - 1) * (p - 1) =
            (as.length + 1) * (p - 1) * (p - 1) := by ring
        simp only [List.length_cons]
        rcases hvec _ _ v hv with ⟨x, hx, y, hy, rfl⟩ | h1 | h2
        · have hx' := hhead x hx; have hy' := htail y hy; omega
        · have hx' := hhead v h1; omega
        · have hy' := htail v h2; omega
  ext i j
  have hi_mem : i.val ∈ List.range R := List.mem_range.mpr i.isLt
  have hrow_ok := List.all_eq_true.mp hcheck i.val hi_mem
  have hlimb := checkIdentityRow_sound hrow_ok j.isLt
  have hrow_mem : N_rows.getD i.val [] ∈ N_rows := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have hlen_i : (N_rows.getD i.val []).length ≤ R := hNrows_len _ hrow_mem
  have hlt_lim : ∀ v ∈ listLinComb (N_rows.getD i.val []) M_rows, v < 1 <<< B := by
    intro v hv
    have hv_le := hmem_lin (N_rows.getD i.val []) M_rows hlen_i
      (hNbound _ hrow_mem) hMbound v hv
    have hmul : (N_rows.getD i.val []).length * (p - 1) * (p - 1) ≤ R * (p - 1) * (p - 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hlen_i)
    omega
  rw [getLimb_packedLinComb B _ _ hlt_lim j.val] at hlimb
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum_eq :
      (∑ k : Fin R, N_mat i k * M_mat k j) =
        (((N_rows.getD i.val []).zipWith (fun a r => (a * r.getD j.val 0 : ℕ)) M_rows).sum : ZMod p) := by
    have hfin : ∀ (xs : List ℕ) (ys : List (List ℕ)),
        (((xs.zipWith (fun a r => (a * r.getD j.val 0 : ℕ)) ys).sum : ℕ) : ZMod p) =
          ∑ k ∈ Finset.range (min xs.length ys.length),
            (((xs.getD k 0 : ℕ) : ZMod p) * (((ys.getD k []).getD j.val 0 : ℕ) : ZMod p)) := by
      intro xs
      induction xs with
      | nil => intro ys; simp
      | cons a xs ih =>
        intro ys
        cases ys with
        | nil => simp
        | cons r ys =>
          simp only [List.zipWith_cons_cons, List.sum_cons, List.length_cons,
            Nat.cast_add, Nat.cast_mul]
          rw [show min (xs.length + 1) (ys.length + 1) = min xs.length ys.length + 1 by omega,
            Finset.sum_range_succ', ih ys, add_comm]
          simp
    rw [hfin]
    have hmin_le : min (N_rows.getD i.val []).length M_rows.length ≤ R := by
      rw [hMlen]; exact Nat.min_le_right _ _
    have hzero_tail : ∑ k ∈ (Finset.range R).filter
        (fun k => ¬ k < min (N_rows.getD i.val []).length M_rows.length),
        (((N_rows.getD i.val []).getD k 0 : ℕ) : ZMod p) *
          (((M_rows.getD k []).getD j.val 0 : ℕ) : ZMod p) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hge := (Finset.mem_filter.mp hk).2
      have hdisj : (N_rows.getD i.val []).length ≤ k ∨ M_rows.length ≤ k := by omega
      rcases hdisj with h1 | h2
      · have hnone : (N_rows.getD i.val [])[k]? = none := List.getElem?_eq_none h1
        rw [List.getD_eq_getElem?_getD, hnone]; simp
      · have hnone : M_rows[k]? = none := List.getElem?_eq_none h2
        simp [List.getD_eq_getElem?_getD, hnone]
    have hfull :
        ∑ k ∈ Finset.range R,
          (((N_rows.getD i.val []).getD k 0 : ℕ) : ZMod p) *
            (((M_rows.getD k []).getD j.val 0 : ℕ) : ZMod p) =
        ∑ k ∈ Finset.range (min (N_rows.getD i.val []).length M_rows.length),
          (((N_rows.getD i.val []).getD k 0 : ℕ) : ZMod p) *
            (((M_rows.getD k []).getD j.val 0 : ℕ) : ZMod p) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range R)
        (fun k => k < min (N_rows.getD i.val []).length M_rows.length), hzero_tail, add_zero]
      congr 1
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [← hfull, ← Fin.sum_univ_eq_sum_range]
  rw [hsum_eq, ← ZMod.natCast_mod, hlimb]
  by_cases heq : i.val = j.val
  · have : i = j := Fin.ext heq
    simp [this]
  · have : i ≠ j := fun h => heq (congrArg Fin.val h)
    simp [this, heq]

end PackedModMul

end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.exists_rat_sol_of_mod_inv
#print axioms Conjectures.Erdos.P931.dvd_of_scaled_taylor_rows
#print axioms Conjectures.Erdos.P931.getLimb_packLimbs_eq
#print axioms Conjectures.Erdos.P931.getLimb_packedLinComb
#print axioms Conjectures.Erdos.P931.mod_inv_of_packed_check

