module
public import Erdos931.FiveThree.Case1.FiveThreeCase1Bridge

@[expose] public section

/-!
# Parameterized-width certificate bridge for all `(5, 3)` systems (Cases 2–12)

Extends the verified `FiveThreeCase1Bridge` chain WITHOUT modifying any
previously verified theorem:
1. `mono3Lt` / `isMono3Sorted` / `mono3Sorted_nodup` (`O(n)` `Nodup` check).
2. Parameterized limb width `B` (`checkLimbBoundB`, `checkLimbsB`,
   `packLimbs_getLimb_eq_B`, `mod_inv_of_row_checks_B`) reusing the unmodified
   `mod_inv_of_packed_check` from `FiveThreeRank.lean`.
3. `expectedHi`, `expectedLj`, `expectedP`, `expectedQ`, `expectedPQ_spec`
   for exact reduced rational centres.
4. `fiveThreeWitness_of_row_checks_B` supporting:
   - arbitrary injective column selection `cols : Fin R → Fin N` (needed for
     Case 11 where column `342` is non-pivot and column `343` is used), and
   - exact `sum(m) > n` shortcut blocks (`p = 0, q = 1, c = 0..n`), which certify
     `B.coeff c = 0` for all `c ≤ n`, hence `B = 0`, hence `(X - C r₀)^m ∣ B`
     for every centre `r₀` and order `m`.

No `sorry`, no `native_decide`, no extra axioms, no `JetCore` dependency.
-/

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators

section Mono3Sorting

def mono3Lt (a b : Mono3) : Bool :=
  decide (a.s < b.s) ||
    (decide (a.s = b.s) && (decide (a.v < b.v) || (decide (a.v = b.v) && decide (a.u < b.u))))

private theorem mono3Lt_trans {a b c : Mono3}
    (h1 : mono3Lt a b = true) (h2 : mono3Lt b c = true) : mono3Lt a c = true := by
  unfold mono3Lt at h1 h2 ⊢
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
  omega

private theorem mono3Lt_ne {a b : Mono3} (h : mono3Lt a b = true) : a ≠ b := by
  intro he; subst he
  unfold mono3Lt at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

def isMono3Sorted : List Mono3 → Bool
  | a :: b :: rest => mono3Lt a b && isMono3Sorted (b :: rest)
  | _ => true

private theorem pairwise_of_isMono3Sorted :
    ∀ l : List Mono3, isMono3Sorted l = true → l.Pairwise (fun a b => mono3Lt a b = true)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isMono3Sorted, Bool.and_eq_true] at h
    have ih := pairwise_of_isMono3Sorted (b :: rest) h.2
    rw [List.pairwise_cons] at ih ⊢
    refine ⟨?_, List.pairwise_cons.mpr ih⟩
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc'
    · exact h.1
    · exact mono3Lt_trans h.1 (ih.1 c hc')

theorem mono3Sorted_nodup {l : List Mono3} (h : isMono3Sorted l = true) : l.Nodup :=
  (pairwise_of_isMono3Sorted l h).imp mono3Lt_ne

end Mono3Sorting

section WidePackedCheck

/-- Iterative kernel check that all `w` limbs of width `B` (base `base = 2^B`)
in `x` are strictly below `bound`. -/
def checkLimbBoundB (B base bound : ℕ) : ℕ → ℕ → Bool
  | 0, x => x == 0
  | w + 1, x => if x % base < bound then checkLimbBoundB B base bound w (x >>> B) else false

theorem checkLimbBoundB_sound (B base bound : ℕ) (hbase : base = 1 <<< B)
    (hpos : 0 < bound) (hb : bound ≤ base) :
    ∀ (w x : ℕ), checkLimbBoundB B base bound w x = true →
      (∀ j : ℕ, getLimb B x j < bound) ∧ x < 1 <<< (w * B)
  | 0, x, h => by
    unfold checkLimbBoundB at h
    have hx : x = 0 := by simpa using h
    subst hx
    exact ⟨fun j => by simpa [getLimb, Nat.zero_shiftRight] using hpos, by simp⟩
  | w + 1, x, h => by
    unfold checkLimbBoundB at h
    by_cases hlt : x % base < bound
    · rw [ite_eq_left hlt] at h
      have ih := checkLimbBoundB_sound B base bound hbase hpos hb w (x >>> B) h
      have hbase_pow : base = 2 ^ B := by rw [hbase, Nat.shiftLeft_eq, one_mul]
      refine ⟨fun j => ?_, ?_⟩
      · cases j with
        | zero =>
          unfold getLimb
          rw [Nat.zero_mul, Nat.shiftRight_zero, ← hbase]
          exact hlt
        | succ k =>
          have hidx : (k + 1) * B = B + k * B := by ring
          have hsh : getLimb B x (k + 1) = getLimb B (x >>> B) k := by
            unfold getLimb; rw [hidx, Nat.shiftRight_add]
          rw [hsh]; exact ih.1 k
      · have hsh_eq : x >>> B = x / 2 ^ B := Nat.shiftRight_eq_div_pow x B
        have hlt2 : x / 2 ^ B < 2 ^ (w * B) := by
          rw [← hsh_eq]; simpa [Nat.shiftLeft_eq] using ih.2
        have hmul : (w + 1) * B = w * B + B := by ring
        have hmod : x % 2 ^ B < 2 ^ B := Nat.mod_lt _ (Nat.two_pow_pos B)
        have hdiv_eq : x = (x / 2 ^ B) * 2 ^ B + x % 2 ^ B := by
          have := Nat.div_add_mod x (2 ^ B); rw [Nat.mul_comm] at this; omega
        rw [Nat.shiftLeft_eq, one_mul, hmul, pow_add]
        have h1 : (x / 2 ^ B + 1) * 2 ^ B ≤ 2 ^ (w * B) * 2 ^ B :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (x / 2 ^ B + 1) * 2 ^ B = (x / 2 ^ B) * 2 ^ B + 2 ^ B := by ring
        omega
    · rw [ite_eq_right hlt] at h; cases h

private theorem range'_shift_B : ∀ (s w : ℕ), List.range' (s + 1) w = (List.range' s w).map (· + 1)
  | _, 0 => rfl
  | s, w + 1 => by simp [List.range'_succ, range'_shift_B (s + 1) w]

theorem packLimbs_getLimb_eq_B (B : ℕ) :
    ∀ (w x : ℕ), x < 1 <<< (w * B) →
      packLimbs B ((List.range w).map (getLimb B x)) = x
  | 0, x, h => by
    simp only [Nat.zero_mul, Nat.shiftLeft_zero] at h
    have : x = 0 := by omega
    simp [this, packLimbs]
  | w + 1, x, h => by
    rw [List.range_eq_range', List.range'_succ, List.map_cons, packLimbs]
    have hsh : ((List.range' 1 w).map (getLimb B x)) = (List.range w).map (getLimb B (x >>> B)) := by
      rw [show List.range' 1 w = (List.range w).map (· + 1) from by
        rw [List.range_eq_range']; exact range'_shift_B 0 w, List.map_map]
      apply List.map_congr_left
      intro k _
      unfold getLimb
      simp only [Function.comp_apply]
      rw [show (k + 1) * B = B + k * B by ring, Nat.shiftRight_add]
    have hlt_sh : x >>> B < 1 <<< (w * B) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul]
      rw [Nat.shiftLeft_eq, one_mul, show (w + 1) * B = w * B + B by ring, pow_add] at h
      exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    rw [hsh, packLimbs_getLimb_eq_B B w (x >>> B) hlt_sh]
    unfold getLimb
    rw [Nat.zero_mul, Nat.shiftRight_zero, Nat.shiftLeft_eq, one_mul,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    have := Nat.div_add_mod x (2 ^ B)
    rw [Nat.mul_comm (2 ^ B) (x / 2 ^ B)] at this
    omega

/-- Iterative limb checker parameterized by limb width `B` and `base = 2^B`. -/
def checkLimbsB (B base p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | w + 1, i, j, x =>
    if (x % base) % p == (if i == j then 1 else 0) then
      checkLimbsB B base p w i (j + 1) (x >>> B)
    else false

theorem checkLimbsB_sound (B base p : ℕ) (hbase : base = 1 <<< B) :
    ∀ (w i j x : ℕ), checkLimbsB B base p w i j x = true →
      ∀ k : ℕ, k < w → getLimb B x k % p = if i = j + k then 1 else 0
  | 0, _, _, _, _, k, hk => by omega
  | w + 1, i, j, x, h, 0, _ => by
    unfold checkLimbsB at h
    by_cases hcond : ((x % base) % p == (if i == j then 1 else 0)) = true
    · unfold getLimb
      rw [Nat.zero_mul, Nat.shiftRight_zero, Nat.add_zero, ← hbase]
      simpa using hcond
    · rw [ite_eq_right hcond] at h
      cases h
  | w + 1, i, j, x, h, k + 1, hk => by
    unfold checkLimbsB at h
    by_cases heq : ((x % base) % p == (if i == j then 1 else 0)) = true
    · rw [ite_eq_left heq] at h
      have ih := checkLimbsB_sound B base p hbase w i (j + 1) (x >>> B) h k (by omega)
      have hidx : (k + 1) * B = B + k * B := by ring
      have hshift : getLimb B (x >>> B) k = getLimb B x (k + 1) := by
        unfold getLimb
        rw [hidx, Nat.shiftRight_add]
      rw [hshift] at ih
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using ih
    · rw [ite_eq_right heq] at h
      cases h

/-- Generic `B`-bit-limb soundness for `N_mat * M_mat = 1` over `ZMod p`. -/
theorem mod_inv_of_row_checks_B {R p B base : ℕ} (hp : 1 < p) (hbase : base = 1 <<< B)
    (M_rows N_rows : List (List ℕ))
    (hMlen : M_rows.length = R) (hNlen : N_rows.length = R)
    (hMrows_len : ∀ r ∈ M_rows, r.length ≤ R)
    (hMbound : ∀ r ∈ M_rows, ∀ a ∈ r, a < p)
    (hNbound : ∀ r ∈ N_rows, ∀ b ∈ r, b < p)
    (hno_overflow : R * (p - 1) * (p - 1) < 1 <<< B)
    (nPacked : List ℕ) (hnP : nPacked = N_rows.map (packLimbs B))
    (hrows : ∀ i : ℕ, i < R →
      checkLimbsB B base p R i 0 (spComb 0 (M_rows.getD i []) nPacked) = true) :
    let M_mat : Matrix (Fin R) (Fin R) (ZMod p) :=
      fun i j => ((M_rows.getD i.val []).getD j.val 0 : ZMod p)
    let N_mat : Matrix (Fin R) (Fin R) (ZMod p) :=
      fun i j => ((N_rows.getD i.val []).getD j.val 0 : ZMod p)
    N_mat * M_mat = 1 := by
  intro M_mat N_mat
  have hMN : M_mat * N_mat = 1 := by
    apply mod_inv_of_packed_check (B := B) hp M_rows N_rows hMlen hNlen hMrows_len hMbound hNbound
      hno_overflow
    apply List.all_eq_true.mpr
    intro i hi
    have hiR : i < R := List.mem_range.mp hi
    have hok := checkLimbsB_sound B base p hbase R i 0 _ (hrows i hiR)
    rw [spComb_eq_add_packedLinComb, Nat.zero_add, hnP] at hok
    unfold checkIdentityRow
    apply List.all_eq_true.mpr
    intro j hj
    have hjR : j < R := List.mem_range.mp hj
    have hjok := hok j hjR
    simp only [Nat.zero_add] at hjok
    exact decide_eq_true (by simpa [getLimb] using hjok)
  have hdet : M_mat.det * N_mat.det = 1 := by
    have := congrArg Matrix.det hMN
    rwa [Matrix.det_mul, Matrix.det_one] at this
  have hunit : IsUnit M_mat.det :=
    isUnit_iff_exists_inv.mpr ⟨N_mat.det, hdet⟩
  have hNeq : N_mat = M_mat⁻¹ := by
    calc
      N_mat = (M_mat⁻¹ * M_mat) * N_mat := by
        rw [Matrix.nonsing_inv_mul M_mat hunit, Matrix.one_mul]
      _ = M_mat⁻¹ * (M_mat * N_mat) := Matrix.mul_assoc _ _ _
      _ = M_mat⁻¹ := by rw [hMN, Matrix.mul_one]
  rw [hNeq, Matrix.nonsing_inv_mul M_mat hunit]

end WidePackedCheck

section ListHelpers

theorem getD_append_left_eq {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega), List.getElem_append_left hi,
    List.getD_eq_getElem _ _ hi]

theorem getD_append_right_eq {α : Type*} (l₁ l₂ : List α) (d : α) {i : ℕ} (hi : l₁.length ≤ i) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  by_cases h2 : i - l₁.length < l₂.length
  · rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega), List.getElem_append_right hi,
      List.getD_eq_getElem _ _ h2]
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by rw [List.length_append]; omega),
      List.getElem?_eq_none (by omega)]

end ListHelpers

section CanonicalCentres

def expectedHi (iIdx : ℕ) : ℤ :=
  if iIdx = 0 then 64 else if iIdx = 1 then -96 else 384

def expectedLj (jFlag : Bool) : ℤ :=
  if jFlag then 8 else -4

def expectedP (iIdx : ℕ) (jFlag : Bool) (x y : ℕ) : ℤ :=
  let numZ : ℤ := (y : ℤ) * expectedHi iIdx
  let denZ : ℤ := (x : ℤ) * expectedLj jFlag
  let g : ℕ := Nat.gcd numZ.natAbs denZ.natAbs
  let sgn : ℤ := if denZ < 0 then -1 else 1
  sgn * (numZ / (g : ℤ))

def expectedQ (iIdx : ℕ) (jFlag : Bool) (x y : ℕ) : ℕ :=
  let numZ : ℤ := (y : ℤ) * expectedHi iIdx
  let denZ : ℤ := (x : ℤ) * expectedLj jFlag
  let g : ℕ := Nat.gcd numZ.natAbs denZ.natAbs
  let sgn : ℤ := if denZ < 0 then -1 else 1
  (sgn * (denZ / (g : ℤ))).toNat

theorem expectedPQ_spec (iIdx : ℕ) (jFlag : Bool) {x y : ℕ} (hx : 0 < x) :
    0 < expectedQ iIdx jFlag x y ∧
      (expectedP iIdx jFlag x y : ℚ) / (expectedQ iIdx jFlag x y : ℚ) =
        ((y : ℚ) * (expectedHi iIdx : ℚ)) / ((x : ℚ) * (expectedLj jFlag : ℚ)) := by
  unfold expectedP expectedQ
  set numZ : ℤ := (y : ℤ) * expectedHi iIdx
  set denZ : ℤ := (x : ℤ) * expectedLj jFlag
  set g : ℕ := Nat.gcd numZ.natAbs denZ.natAbs
  set sgn : ℤ := if denZ < 0 then -1 else 1
  have hLj_ne : expectedLj jFlag ≠ 0 := by unfold expectedLj; cases jFlag <;> norm_num
  have hden_ne : denZ ≠ 0 := mul_ne_zero (by exact_mod_cast (ne_of_gt hx)) hLj_ne
  have hg_dvd_num : (g : ℤ) ∣ numZ := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hg_dvd_den : (g : ℤ) ∣ denZ := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hg_pos : (0 : ℤ) < (g : ℤ) := by
    exact_mod_cast Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hden_ne)
  have hsgn_den_pos : 0 < sgn * (denZ / (g : ℤ)) := by
    have hden_eq : (g : ℤ) * (denZ / (g : ℤ)) = denZ := Int.mul_ediv_cancel' hg_dvd_den
    by_cases hneg : denZ < 0
    · have hdl : denZ / (g : ℤ) < 0 := by nlinarith
      simp [sgn, hneg]; omega
    · have hdp : 0 < denZ := lt_of_le_of_ne (le_of_not_gt hneg) (Ne.symm hden_ne)
      have hdg : 0 < denZ / (g : ℤ) := by nlinarith
      simp [sgn, hneg]; omega
  have hq_pos : 0 < (sgn * (denZ / (g : ℤ))).toNat := by omega
  refine ⟨hq_pos, ?_⟩
  have hq_cast : ((sgn * (denZ / (g : ℤ))).toNat : ℤ) = sgn * (denZ / (g : ℤ)) :=
    Int.toNat_of_nonneg hsgn_den_pos.le
  have hnum_eq : numZ = (g : ℤ) * (numZ / (g : ℤ)) := (Int.mul_ediv_cancel' hg_dvd_num).symm
  have hden_eq : denZ = (g : ℤ) * (denZ / (g : ℤ)) := (Int.mul_ediv_cancel' hg_dvd_den).symm
  have hcross : (sgn * (numZ / (g : ℤ))) * denZ = numZ * ((sgn * (denZ / (g : ℤ))).toNat : ℤ) := by
    rw [hq_cast]
    calc
      sgn * (numZ / (g : ℤ)) * denZ =
          sgn * (numZ / (g : ℤ)) * ((g : ℤ) * (denZ / (g : ℤ))) := by rw [← hden_eq]
      _ = ((g : ℤ) * (numZ / (g : ℤ))) * (sgn * (denZ / (g : ℤ))) := by ring
      _ = numZ * (sgn * (denZ / (g : ℤ))) := by rw [← hnum_eq]
  have hq_ne : ((sgn * (denZ / (g : ℤ))).toNat : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hq_pos)
  have hden_q_ne : (denZ : ℚ) ≠ 0 := by exact_mod_cast hden_ne
  have hcross_q : ((sgn * (numZ / (g : ℤ)) : ℤ) : ℚ) * (denZ : ℚ) =
      (numZ : ℚ) * (((sgn * (denZ / (g : ℤ))).toNat : ℕ) : ℚ) := by exact_mod_cast hcross
  have hrhs : ((y : ℚ) * (expectedHi iIdx : ℚ)) / ((x : ℚ) * (expectedLj jFlag : ℚ)) =
      (numZ : ℚ) / (denZ : ℚ) := by dsimp only [numZ, denZ]; push_cast; rfl
  rw [hrhs, div_eq_div_iff hq_ne hden_q_ne]
  exact hcross_q

end CanonicalCentres

section FullSystemToWitnessB

/-- Exact row dot-product identity connecting the Bernstein polynomial `B` to
the integer matrix `U` and right-hand side `v`. -/
private theorem scaled_taylor_row_eq_mat_dot {R N : ℕ} {c : SlopeCase} (hv : c.valid53)
    (low : List Mono3) (hlow_len : low.length = N) (hlow_nodup : low.Nodup)
    (hlow_mem : ∀ m ∈ low, IsLowerMono c m)
    (rows : List RowSpec53) (hrows_len : rows.length = R)
    (x : Fin N → ℚ)
    (row : RowSpec53) (hrow_mem : row ∈ rows)
    (i : ℚ) (r a : ℕ) (p₀ : ℤ) (q₀ : ℕ) (s_ord : ℕ)
    (hri : row.iVal = i) (hrr : row.r = r) (hra : row.a = a)
    (hrp : row.p = p₀) (hrq : row.q = q₀) (hrc : row.c = s_ord)
    (hx : ∀ ri : Fin R,
      (∑ j : Fin N,
        (entryInt53 c.n c.V (rows.getD ri.val ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)
          (low.getD j.val ⟨0, 0, 0⟩) : ℚ) * x j) +
      (entryInt53 c.n c.V (rows.getD ri.val ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)
        (topMono53 c) : ℚ) = 0) :
    let lowSet : Finset Mono3 := low.toFinset
    let P : AuxPoly ℚ := {
      supp := insert (topMono53 c) lowSet
      coeff := fun m =>
        if m = topMono53 c then 1
        else if h : m ∈ low then x ⟨low.idxOf m, by rw [← hlow_len]; exact List.idxOf_lt_length_of_mem h⟩
        else 0
    }
    let B : ℚ[X] := P.bernsteinZ c.V i r a
    (∑ s ∈ Finset.range (c.n + 1),
      if s_ord ≤ s then B.coeff s * (s.choose s_ord : ℚ) * (p₀ : ℚ) ^ (s - s_ord) * (q₀ : ℚ) ^ (c.n - s)
      else 0) = 0 := by
  intro lowSet P B
  let dmono : Mono3 := ⟨0, 0, 0⟩
  let drow : RowSpec53 := ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩
  have htop_not_mem : topMono53 c ∉ low := fun h => topMono53_not_lower hv (hlow_mem _ h)
  have hsupp_deg : ∀ m ∈ P.supp, m.s ≤ c.n := by
    intro m hm
    by_cases he : m = topMono53 c
    · rw [he]; exact (topMono53_bounds hv).1
    · exact (hlow_mem m (List.mem_toFinset.mp ((Finset.mem_insert.mp hm).resolve_left he))).1.1
  have hidx_eq : ∀ j : Fin N, low.idxOf (low.getD j.val dmono) = j.val := by
    intro j
    have hj : j.val < low.length := by rw [hlow_len]; exact j.isLt
    rw [List.getD_eq_getElem _ _ hj]
    exact hlow_nodup.idxOf_getElem j.val hj
  have hcoeff_low : ∀ j : Fin N, P.coeff (low.getD j.val dmono) = x j := by
    intro j
    have hj : j.val < low.length := by rw [hlow_len]; exact j.isLt
    have hmem : low.getD j.val dmono ∈ low := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
    have hne : low.getD j.val dmono ≠ topMono53 c := fun h => htop_not_mem (h ▸ hmem)
    simp only [P, hne, ↓reduceIte, hmem, dite_eq_left]
    congr 1; exact Fin.ext (hidx_eq j)
  obtain ⟨ri_val, hri_lt, hri_get⟩ := List.getElem_of_mem hrow_mem
  let ri : Fin R := ⟨ri_val, by rw [← hrows_len]; exact hri_lt⟩
  have hrow_eq : rows.getD ri.val drow = row := by
    rw [List.getD_eq_getElem _ _ hri_lt]; exact hri_get
  have hB_coeff : ∀ s : ℕ, B.coeff s =
      ∑ m ∈ P.supp,
        if r ≤ m.u ∧ m.v / 2 ≤ a ∧ m.s = s then
          P.coeff m * (m.u.choose r : ℚ) * i ^ (m.u - r) *
            (4 : ℚ) ^ (m.v / 2) * ((c.V - m.v / 2).choose (a - m.v / 2) : ℚ)
        else 0 := by
    intro s
    unfold B AuxPoly.bernsteinZ
    rw [← Polynomial.lcoeff_apply, map_sum]
    apply Finset.sum_congr rfl
    intro m _
    by_cases h1 : r ≤ m.u ∧ m.v / 2 ≤ a
    · simp only [h1, and_self, ↓reduceIte, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      by_cases h2 : s = m.s
      · simp [h2]
      · simp [h2, Ne.symm h2]
    · rw [ite_eq_right h1, Polynomial.lcoeff_apply, Polynomial.coeff_zero]
      exact (ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩)).symm
  have hswap :
      ∑ s ∈ Finset.range (c.n + 1),
        (if s_ord ≤ s then B.coeff s * (s.choose s_ord : ℚ) * (p₀ : ℚ) ^ (s - s_ord) * (q₀ : ℚ) ^ (c.n - s) else 0) =
      ∑ m ∈ P.supp, (entryInt53 c.n c.V row m : ℚ) * P.coeff m := by
    simp_rw [hB_coeff]
    calc
      ∑ s ∈ Finset.range (c.n + 1),
          (if s_ord ≤ s then
            (∑ m ∈ P.supp,
              if r ≤ m.u ∧ m.v / 2 ≤ a ∧ m.s = s then
                P.coeff m * (m.u.choose r : ℚ) * i ^ (m.u - r) *
                  (4 : ℚ) ^ (m.v / 2) * ((c.V - m.v / 2).choose (a - m.v / 2) : ℚ)
              else 0) * (s.choose s_ord : ℚ) * (p₀ : ℚ) ^ (s - s_ord) * (q₀ : ℚ) ^ (c.n - s)
          else 0)
        = ∑ s ∈ Finset.range (c.n + 1), ∑ m ∈ P.supp,
            (if s_ord ≤ s ∧ r ≤ m.u ∧ m.v / 2 ≤ a ∧ m.s = s then
              (P.coeff m * (m.u.choose r : ℚ) * i ^ (m.u - r) *
                (4 : ℚ) ^ (m.v / 2) * ((c.V - m.v / 2).choose (a - m.v / 2) : ℚ)) *
              ((s.choose s_ord : ℚ) * (p₀ : ℚ) ^ (s - s_ord) * (q₀ : ℚ) ^ (c.n - s))
            else 0) := by
          apply Finset.sum_congr rfl
          intro s _
          by_cases hs : s_ord ≤ s
          · simp only [hs, true_and, ↓reduceIte, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro m _
            by_cases hm : r ≤ m.u ∧ m.v / 2 ≤ a ∧ m.s = s
            · simp [hm]; ring
            · simp [hm]
          · simp [hs]
      _ = ∑ m ∈ P.supp, ∑ s ∈ Finset.range (c.n + 1),
            (if s_ord ≤ s ∧ r ≤ m.u ∧ m.v / 2 ≤ a ∧ m.s = s then
              (P.coeff m * (m.u.choose r : ℚ) * i ^ (m.u - r) *
                (4 : ℚ) ^ (m.v / 2) * ((c.V - m.v / 2).choose (a - m.v / 2) : ℚ)) *
              ((s.choose s_ord : ℚ) * (p₀ : ℚ) ^ (s - s_ord) * (q₀ : ℚ) ^ (c.n - s))
            else 0) := Finset.sum_comm
      _ = ∑ m ∈ P.supp, (entryInt53 c.n c.V row m : ℚ) * P.coeff m := by
          apply Finset.sum_congr rfl
          intro m hm
          have hmem : m.s ∈ Finset.range (c.n + 1) :=
            Finset.mem_range.mpr (by have := hsupp_deg m hm; omega)
          rw [Finset.sum_eq_single m.s]
          · rw [entryInt53_rat_eq, hri, hrr, hra, hrp, hrq, hrc]
            by_cases hcond : r ≤ m.u ∧ m.v / 2 ≤ a ∧ s_ord ≤ m.s
            · simp only [hcond.1, hcond.2.1, hcond.2.2, and_self, ↓reduceIte]; ring
            · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond ⟨h.2.1, h.2.2.1, h.1⟩), zero_mul]
          · intro s _ hs; simp [hs.symm]
          · intro hnm; exact absurd hmem hnm
  rw [hswap]
  have htop_not_lowSet : topMono53 c ∉ lowSet := fun h => htop_not_mem (List.mem_toFinset.mp h)
  have hc₀ : P.coeff (topMono53 c) = 1 := by simp [P]
  change ∑ m ∈ insert (topMono53 c) lowSet, (entryInt53 c.n c.V row m : ℚ) * P.coeff m = 0
  rw [Finset.sum_insert htop_not_lowSet, hc₀, mul_one, add_comm]
  have hlow_sum : (∑ m ∈ lowSet, (entryInt53 c.n c.V row m : ℚ) * P.coeff m) =
      ∑ j : Fin N, (entryInt53 c.n c.V (rows.getD ri.val drow) (low.getD j.val dmono) : ℚ) * x j := by
    symm
    refine Finset.sum_bij (fun j _ => low.getD j.val dmono) ?_ ?_ ?_ ?_
    · intro j _
      have hj : j.val < low.length := by rw [hlow_len]; exact j.isLt
      rw [List.getD_eq_getElem _ _ hj]
      exact List.mem_toFinset.mpr (List.getElem_mem _)
    · intro a1 _ b1 _ hab
      have ha1 : a1.val < low.length := by rw [hlow_len]; exact a1.isLt
      have hb1 : b1.val < low.length := by rw [hlow_len]; exact b1.isLt
      rw [List.getD_eq_getElem _ _ ha1, List.getD_eq_getElem _ _ hb1] at hab
      exact Fin.ext ((List.Nodup.getElem_inj_iff hlow_nodup).mp hab)
    · intro m hm
      obtain ⟨k, hk, hget⟩ := List.getElem_of_mem (List.mem_toFinset.mp hm)
      refine ⟨⟨k, by rw [← hlow_len]; exact hk⟩, Finset.mem_univ _, ?_⟩
      rw [List.getD_eq_getElem _ _ hk]; exact hget
    · intro j _
      rw [hcoeff_low j, hrow_eq]
  rw [hlow_sum, ← hrow_eq]
  exact hx ri

/-- Master theorem for any full-row-rank `(5, 3)` system with arbitrary limb
width `B`, arbitrary injective pivot columns `cols`, and optional `sum(m) > n`
coefficient-zero shortcut blocks (`p = 0, q = 1, c = 0..n`). -/
theorem fiveThreeWitness_of_row_checks_B {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {c : SlopeCase} (hv : c.valid53)
    {R N p B base : ℕ} (hp : 1 < p) (hbase : base = 1 <<< B)
    (cols : Fin R → Fin N) (hcols_inj : Function.Injective cols)
    (low : List Mono3) (hlow_len : low.length = N)
    (hlow_nodup : low.Nodup)
    (hlow_mem : ∀ m ∈ low, IsLowerMono c m)
    (rows : List RowSpec53) (hrows_len : rows.length = R)
    (hrows_cover : ∀ i ∈ ({0, 2, 4} : Finset ℚ),
      ∀ r ∈ Finset.range (c.n - c.A - c.B),
      (i = 0 → (r : ℤ) % 2 = c.E % 2) →
      ∀ a ∈ Finset.range (c.V + 1),
      (∀ s_ord < c.n + 1,
        ∃ row ∈ rows,
          row.iVal = i ∧ row.r = r ∧ row.a = a ∧
          row.p = 0 ∧ row.q = 1 ∧ row.c = s_ord) ∨
      (∀ j ∈ ({0, 2} : Finset ℚ),
        let d : ℕ := if j = 0 then 2 * a + (c.C.emod 2).toNat else c.V - a
        ∀ x' y' : ℕ, 0 < x' → 0 < y' → Nat.Coprime x' y' →
        c.A * x' + c.B * y' < c.n →
        let m_ord : ℕ := ((c.n : ℤ) - ((c.A + r : ℕ) : ℤ) * x' - ((c.B + d : ℕ) : ℤ) * y').toNat
        ∃ (pq : ℤ × ℕ), 0 < pq.2 ∧
          (pq.1 : ℚ) / (pq.2 : ℚ) =
            ((y' : ℚ) * (if i = 0 then 64 else if i = 2 then -96 else 384)) /
              ((x' : ℚ) * (if j = 0 then -4 else 8)) ∧
          ∀ s_ord < m_ord,
            ∃ row ∈ rows,
              row.iVal = i ∧ row.r = r ∧ row.a = a ∧ row.jVal = j ∧
              row.p = pq.1 ∧ row.q = pq.2 ∧ row.c = s_ord))
    (M_rows N_rows : List (List ℕ))
    (hMlen : M_rows.length = R) (hNlen : N_rows.length = R)
    (hMrows_len : ∀ r ∈ M_rows, r.length ≤ R)
    (hMbound : ∀ r ∈ M_rows, ∀ a ∈ r, a < p)
    (hNbound : ∀ r ∈ N_rows, ∀ b ∈ r, b < p)
    (hno_overflow : R * (p - 1) * (p - 1) < 1 <<< B)
    (hM_bind : ∀ (i : Fin R) (j : Fin R),
      (M_rows.getD i.val []).getD j.val 0 =
        entryMod53 p c.n c.V (rows.getD i.val ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)
          (low.getD (cols j).val ⟨0, 0, 0⟩))
    (nPacked : List ℕ) (hnP : nPacked = N_rows.map (packLimbs B))
    (hchecks : ∀ i : ℕ, i < R →
      checkLimbsB B base p R i 0 (spComb 0 (M_rows.getD i []) nPacked) = true) :
    FiveThreeWitness K c := by
  let drow : RowSpec53 := ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩
  let dmono : Mono3 := ⟨0, 0, 0⟩
  let U : Matrix (Fin R) (Fin N) ℤ :=
    fun i j => entryInt53 c.n c.V (rows.getD i.val drow) (low.getD j.val dmono)
  let v : Fin R → ℤ :=
    fun i => entryInt53 c.n c.V (rows.getD i.val drow) (topMono53 c)
  have hmod_inv := mod_inv_of_row_checks_B hp hbase M_rows N_rows hMlen hNlen hMrows_len
    hMbound hNbound hno_overflow nPacked hnP hchecks
  have hM_eq : (fun i j : Fin R => ((M_rows.getD i.val []).getD j.val 0 : ZMod p)) =
      (U.submatrix id cols).map (Int.castRingHom (ZMod p)) := by
    ext i j
    rw [hM_bind i j, entryMod53_cast (by omega)]
    rfl
  rw [hM_eq] at hmod_inv
  obtain ⟨x, hx⟩ := exists_rat_sol_of_mod_inv hp U v cols hcols_inj _ hmod_inv
  let lowSet : Finset Mono3 := low.toFinset
  let P : AuxPoly ℚ := {
    supp := insert (topMono53 c) lowSet
    coeff := fun m =>
      if m = topMono53 c then 1
      else if h : m ∈ low then x ⟨low.idxOf m, by rw [← hlow_len]; exact List.idxOf_lt_length_of_mem h⟩
      else 0
  }
  have hm₀ : topMono53 c ∈ P.supp := Finset.mem_insert_self _ _
  have hc₀ : P.coeff (topMono53 c) = 1 := by simp [P]
  have hlow_P : ∀ m ∈ P.supp, m ≠ topMono53 c → IsLowerMono c m := by
    intro m hm hne
    exact hlow_mem m (List.mem_toFinset.mp ((Finset.mem_insert.mp hm).resolve_left hne))
  have hsupp_deg : ∀ m ∈ P.supp, m.s ≤ c.n := by
    intro m hm
    by_cases he : m = topMono53 c
    · rw [he]; exact (topMono53_bounds hv).1
    · exact (hlow_P m hm he).1.1
  apply fiveThreeWitness_of_bernstein hv P hm₀ hc₀ hlow_P
  intro i hi r hr hpi a ha j hj d x' y' hx' hy' hcop hAB r₀
  let Bpoly : ℚ[X] := P.bernsteinZ c.V i r a
  have hB_deg : ∀ s : ℕ, Bpoly.coeff s ≠ 0 → s ≤ c.n := by
    intro s hs
    by_contra hgt
    apply hs
    unfold Bpoly AuxPoly.bernsteinZ
    rw [← Polynomial.lcoeff_apply, map_sum]
    apply Finset.sum_eq_zero
    intro m hm
    by_cases hcond : r ≤ m.u ∧ m.v / 2 ≤ a
    · simp only [hcond, and_self, ↓reduceIte, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      have hne : s ≠ m.s := by have := hsupp_deg m hm; omega
      simp [hne]
    · simp [hcond]
  rcases hrows_cover i hi r hr hpi a ha with hzero | hnorm
  · -- Shortcut block: all coefficients `0..n` vanish, so `Bpoly = 0`.
    have hB_zero : Bpoly = 0 := by
      ext s_ord
      rw [Polynomial.coeff_zero]
      by_cases hs : s_ord < c.n + 1
      · obtain ⟨row, hrow_mem, hri, hrr, hra, hrp, hrq, hrc⟩ := hzero s_ord hs
        have hdot := scaled_taylor_row_eq_mat_dot hv low hlow_len hlow_nodup hlow_mem rows
          hrows_len x row hrow_mem i r a 0 1 s_ord hri hrr hra hrp hrq hrc hx
        have hpick : (∑ s ∈ Finset.range (c.n + 1),
            if s_ord ≤ s then Bpoly.coeff s * (s.choose s_ord : ℚ) * (0 : ℚ) ^ (s - s_ord) *
              (1 : ℚ) ^ (c.n - s) else 0) = Bpoly.coeff s_ord := by
          rw [Finset.sum_eq_single s_ord]
          · simp
          · intro s _ hne
            by_cases hle : s_ord ≤ s
            · have hpos : s - s_ord ≠ 0 := by omega
              simp [hle, zero_pow hpos]
            · simp [hle]
          · intro hnm; exact absurd (Finset.mem_range.mpr hs) hnm
        dsimp only at hdot
        rw [show (0 : ℤ) = (0 : ℤ) from rfl, Int.cast_zero, Nat.cast_one] at hdot
        exact hpick.symm.trans hdot
      · by_contra hne
        have := hB_deg s_ord hne
        omega
    change _ ∣ Bpoly
    rw [hB_zero]
    exact dvd_zero _
  · -- Normal block: scaled Taylor rows at reduced `p₀ / q₀`.
    obtain ⟨⟨p₀, q₀⟩, hq_pos, hpq_eq, hrow_ex⟩ := hnorm j hj x' y' hx' hy' hcop hAB
    rw [show r₀ = (p₀ : ℚ) / (q₀ : ℚ) from hpq_eq.symm]
    apply dvd_of_scaled_taylor_rows Bpoly c.n hB_deg p₀ q₀ hq_pos _
    intro s_ord hs_ord
    obtain ⟨row, hrow_mem, hri, hrr, hra, _, hrp, hrq, hrc⟩ := hrow_ex s_ord hs_ord
    exact scaled_taylor_row_eq_mat_dot hv low hlow_len hlow_nodup hlow_mem rows hrows_len x
      row hrow_mem i r a p₀ q₀ s_ord hri hrr hra hrp hrq hrc hx

end FullSystemToWitnessB

section ExpectedRows53

def blockOrderSum53 (n A B V eps r a : ℕ) : ℕ :=
  ([false, true].map fun jFlag =>
    let d : ℕ := if jFlag then V - a else 2 * a + eps
    ((List.range (n / A)).map fun xm =>
      let x := xm + 1
      ((List.range (n / B)).map fun ym =>
        let y := ym + 1
        if Nat.gcd x y == 1 && A * x + B * y < n then
          ((n : ℤ) - ((A + r : ℕ) : ℤ) * x - ((B + d : ℕ) : ℤ) * y).toNat
        else 0).sum).sum).sum

def expectedBlockRows53 (n A B V eps iIdx r a : ℕ) : List RowSpec53 :=
  if n < blockOrderSum53 n A B V eps r a then
    (List.range (n + 1)).map fun s_ord => ⟨iIdx, r, a, false, 0, 0, 0, 1, s_ord⟩
  else
    [false, true].flatMap fun jFlag =>
      let d : ℕ := if jFlag then V - a else 2 * a + eps
      (List.range (n / A)).flatMap fun xm =>
        let x := xm + 1
        (List.range (n / B)).flatMap fun ym =>
          let y := ym + 1
          if Nat.gcd x y == 1 && A * x + B * y < n then
            let m_ord := ((n : ℤ) - ((A + r : ℕ) : ℤ) * x - ((B + d : ℕ) : ℤ) * y).toNat
            (List.range m_ord).map fun s_ord =>
              ⟨iIdx, r, a, jFlag, x, y, expectedP iIdx jFlag x y, expectedQ iIdx jFlag x y, s_ord⟩
          else []

def expectedAllRows53 (n A B V eps parE : ℕ) : List RowSpec53 :=
  [0, 1, 2].flatMap fun iIdx =>
    (List.range (n - A - B)).flatMap fun r =>
      if iIdx == 0 && r % 2 != parE then []
      else
        (List.range (V + 1)).flatMap fun a =>
          expectedBlockRows53 n A B V eps iIdx r a

/-- Soundness of the `O(R)` canonical row-list equality check `expectedAllRows53 ... = rows`
for the `hrows_cover` hypothesis of `fiveThreeWitness_of_row_checks_B`. -/
theorem expectedAllRows53_cover {c : SlopeCase} (hv : c.valid53) {rows : List RowSpec53}
    (heq : expectedAllRows53 c.n c.A c.B c.V (c.C.emod 2).toNat (c.E.emod 2).toNat = rows) :
    ∀ i ∈ ({0, 2, 4} : Finset ℚ),
      ∀ r ∈ Finset.range (c.n - c.A - c.B),
      (i = 0 → (r : ℤ) % 2 = c.E % 2) →
      ∀ a ∈ Finset.range (c.V + 1),
      (∀ s_ord < c.n + 1,
        ∃ row ∈ rows,
          row.iVal = i ∧ row.r = r ∧ row.a = a ∧
          row.p = 0 ∧ row.q = 1 ∧ row.c = s_ord) ∨
      (∀ j ∈ ({0, 2} : Finset ℚ),
        let d : ℕ := if j = 0 then 2 * a + (c.C.emod 2).toNat else c.V - a
        ∀ x' y' : ℕ, 0 < x' → 0 < y' → Nat.Coprime x' y' →
        c.A * x' + c.B * y' < c.n →
        let m_ord : ℕ := ((c.n : ℤ) - ((c.A + r : ℕ) : ℤ) * x' - ((c.B + d : ℕ) : ℤ) * y').toNat
        ∃ (pq : ℤ × ℕ), 0 < pq.2 ∧
          (pq.1 : ℚ) / (pq.2 : ℚ) =
            ((y' : ℚ) * (if i = 0 then 64 else if i = 2 then -96 else 384)) /
              ((x' : ℚ) * (if j = 0 then -4 else 8)) ∧
          ∀ s_ord < m_ord,
            ∃ row ∈ rows,
              row.iVal = i ∧ row.r = r ∧ row.a = a ∧ row.jVal = j ∧
              row.p = pq.1 ∧ row.q = pq.2 ∧ row.c = s_ord) := by
  intro i hi r hr hpi a ha
  have hi_ex : ∃ iIdx ∈ ([0, 1, 2] : List ℕ), (2 * iIdx : ℚ) = i ∧
      expectedHi iIdx = (if i = 0 then 64 else if i = 2 then -96 else 384) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact ⟨0, by simp, by norm_num, by simp [expectedHi]⟩
    · exact ⟨1, by simp, by norm_num, by norm_num [expectedHi]⟩
    · exact ⟨2, by simp, by norm_num, by norm_num [expectedHi]⟩
  obtain ⟨iIdx, hiIdx, hi_eq, hHi_eq⟩ := hi_ex
  have hpar_ok : (iIdx == 0 && r % 2 != (c.E.emod 2).toNat) = false := by
    by_cases h0 : iIdx = 0
    · subst h0
      have hp := hpi (by simpa using hi_eq.symm)
      have hre : r % 2 = (c.E.emod 2).toNat := by
        change (r : ℤ) % 2 = c.E % 2 at hp
        change r % 2 = (c.E % 2).toNat
        omega
      simp [hre]
    · simp [h0]
  have hsub : ∀ row ∈ expectedBlockRows53 c.n c.A c.B c.V (c.C.emod 2).toNat iIdx r a,
      row ∈ rows := by
    intro row hrow
    rw [← heq]
    unfold expectedAllRows53
    rw [List.mem_flatMap]
    refine ⟨iIdx, hiIdx, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨r, List.mem_range.mpr (Finset.mem_range.mp hr), ?_⟩
    simp only [hpar_ok, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
    exact ⟨a, List.mem_range.mpr (Finset.mem_range.mp ha), hrow⟩
  by_cases hshort : c.n < blockOrderSum53 c.n c.A c.B c.V (c.C.emod 2).toNat r a
  · left
    intro s_ord hs_ord
    refine ⟨⟨iIdx, r, a, false, 0, 0, 0, 1, s_ord⟩, hsub _ ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
    · unfold expectedBlockRows53
      rw [ite_eq_left hshort]
      exact List.mem_map.mpr ⟨s_ord, List.mem_range.mpr hs_ord, rfl⟩
    · unfold RowSpec53.iVal; exact_mod_cast hi_eq
  · right
    intro j hj d x' y' hx' hy' hcop hAB m_ord
    have hj_ex : ∃ jFlag ∈ ([false, true] : List Bool), (if jFlag then (2 : ℚ) else 0) = j ∧
        expectedLj jFlag = (if j = 0 then -4 else 8) ∧
        (if jFlag then c.V - a else 2 * a + (c.C.emod 2).toNat) = d := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact ⟨false, by simp, by simp, by simp [expectedLj], by simp [d]⟩
      · exact ⟨true, by simp, by simp, by norm_num [expectedLj], by simp [d]⟩
    obtain ⟨jFlag, hjFlag, hj_eq, hLj_eq, hd_eq⟩ := hj_ex
    have hApos : 0 < c.A := hv.2.2.2.2.2.1
    have hBpos : 0 < c.B := hv.2.2.2.2.2.2.1
    have hxm : x' - 1 < c.n / c.A := by
      have h1 : x' ≤ c.n / c.A := (Nat.le_div_iff_mul_le hApos).mpr (by nlinarith)
      omega
    have hspec := expectedPQ_spec iIdx jFlag (y := y') hx'
    refine ⟨(expectedP iIdx jFlag x' y', expectedQ iIdx jFlag x' y'), hspec.1, ?_, ?_⟩
    · rw [hspec.2]
      have hHi_q : (expectedHi iIdx : ℚ) = (if i = 0 then 64 else if i = 2 then -96 else 384) := by exact_mod_cast hHi_eq
      have hLj_q : (expectedLj jFlag : ℚ) = (if j = 0 then -4 else 8) := by exact_mod_cast hLj_eq
      rw [hHi_q, hLj_q]
    · intro s_ord hs_ord
      refine ⟨⟨iIdx, r, a, jFlag, x', y', expectedP iIdx jFlag x' y', expectedQ iIdx jFlag x' y', s_ord⟩,
        hsub _ ?_, ?_, rfl, rfl, ?_, rfl, rfl, rfl⟩
      · unfold expectedBlockRows53
        rw [ite_eq_right hshort]
        rw [List.mem_flatMap]
        refine ⟨jFlag, hjFlag, ?_⟩
        rw [List.mem_flatMap]
        refine ⟨x' - 1, List.mem_range.mpr hxm, ?_⟩
        rw [List.mem_flatMap]
        have hym : y' - 1 < c.n / c.B := by
          have h1 : y' ≤ c.n / c.B := (Nat.le_div_iff_mul_le hBpos).mpr (by nlinarith)
          omega
        refine ⟨y' - 1, List.mem_range.mpr hym, ?_⟩
        have hx_eq : x' - 1 + 1 = x' := by omega
        have hy_eq : y' - 1 + 1 = y' := by omega
        simp only [hx_eq, hy_eq, hcop, hAB, beq_self_eq_true, decide_true, Bool.and_self, ↓reduceIte]
        rw [List.mem_map]
        refine ⟨s_ord, List.mem_range.mpr ?_, rfl⟩
        rw [hd_eq]; exact hs_ord
      · unfold RowSpec53.iVal; exact_mod_cast hi_eq
      · unfold RowSpec53.jVal; exact hj_eq

end ExpectedRows53

end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.mono3Sorted_nodup
#print axioms Conjectures.Erdos.P931.checkLimbBoundB_sound
#print axioms Conjectures.Erdos.P931.packLimbs_getLimb_eq_B
#print axioms Conjectures.Erdos.P931.checkLimbsB_sound
#print axioms Conjectures.Erdos.P931.mod_inv_of_row_checks_B
#print axioms Conjectures.Erdos.P931.expectedPQ_spec
#print axioms Conjectures.Erdos.P931.fiveThreeWitness_of_row_checks_B
#print axioms Conjectures.Erdos.P931.expectedAllRows53_cover
