module
public import Conjectures.Erdos.P931.FiveThreeRank

@[expose] public section

/-!
# Reusable certificate bridge for full-row-rank `(5, 3)` systems

Stage C (part 3): binds sparse `mod p` row-inverse certificates directly to:
1. Original monomials `Mono3` and exact integer Bernstein matrix entries
   `entryInt53` matching `eq:firstmatrixBern`.
2. Fast tail-recursive `fastChoose` (proved equal to `Nat.choose`) and
   `checkLimbs` / `spComb` (proved sound for `M * N = 1` over `ZMod p`).
3. `Matrix.mul_eq_one_comm` + `exists_rat_sol_of_mod_inv` +
   `dvd_of_scaled_taylor_rows` + `fiveThreeWitness_of_bernstein`.

No `native_decide`, no `sorry`, no extra axioms, and no `JetCore` dependency.
-/

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators

section FastChooseAndEntry

/-- Multiplicative binomial coefficient computed in `O(k)` arithmetic steps
for fast kernel reduction. -/
def fastChoose (n k : ℕ) : ℕ :=
  let rec loop (i acc : ℕ) : ℕ :=
    match i with
    | 0 => acc
    | m + 1 =>
      let j := k - m
      loop m ((acc * (n - j + 1)) / j)
  if k ≤ n then loop k 1 else 0

private theorem fastChoose_loop_eq (n k : ℕ) (hkn : k ≤ n) :
    ∀ m acc : ℕ, m ≤ k → acc = n.choose (k - m) →
      fastChoose.loop n k m acc = n.choose k
  | 0, acc, _, hacc => by
    simp only [fastChoose.loop, Nat.sub_zero] at hacc ⊢
    exact hacc
  | m + 1, acc, hm, hacc => by
    simp only [fastChoose.loop]
    apply fastChoose_loop_eq n k hkn m _ (by omega)
    have hj_pos : 0 < k - m := by omega
    have hstep : n.choose (k - (m + 1)) * (n - (k - m) + 1) = n.choose (k - m) * (k - m) := by
      have hsucc : k - (m + 1) + 1 = k - m := by omega
      have h := Nat.choose_succ_right_eq n (k - (m + 1))
      rw [hsucc] at h
      have hsub : n - (k - (m + 1)) = n - (k - m) + 1 := by omega
      rw [hsub] at h
      exact h.symm
    rw [hacc, hstep, Nat.mul_div_cancel _ hj_pos]

theorem fastChoose_eq_choose (n k : ℕ) : fastChoose n k = n.choose k := by
  unfold fastChoose
  by_cases hkn : k ≤ n
  · rw [ite_eq_left hkn]
    exact fastChoose_loop_eq n k hkn k 1 (le_refl _) (by simp)
  · rw [ite_eq_right hkn]
    exact (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkn)).symm

/-- Row specification for a `(5, 3)` Bernstein Taylor condition.
`iIdx ∈ {0, 1, 2}` represents `i = 2 * iIdx ∈ {0, 2, 4}`.
`jFlag = false` represents `j = 0`, `jFlag = true` represents `j = 2`. -/
structure RowSpec53 where
  iIdx : ℕ
  r : ℕ
  a : ℕ
  jFlag : Bool
  x : ℕ
  y : ℕ
  p : ℤ
  q : ℕ
  c : ℕ
  deriving DecidableEq, Repr

def RowSpec53.iVal (row : RowSpec53) : ℚ := (2 * row.iIdx : ℕ)
def RowSpec53.jVal (row : RowSpec53) : ℚ := if row.jFlag then 2 else 0

def RowSpec53.derivH (row : RowSpec53) : ℤ :=
  match row.iIdx with
  | 0 => 64
  | 1 => -96
  | _ => 384

def RowSpec53.derivL (row : RowSpec53) : ℤ :=
  if row.jFlag then 8 else -4

def RowSpec53.dVal (row : RowSpec53) (V ε : ℕ) : ℕ :=
  if row.jFlag then V - row.a else 2 * row.a + ε

/-- Exact integer entry of `eq:firstmatrixBern` (with `0^0 = 1`). -/
def entryInt53 (n V : ℕ) (row : RowSpec53) (m : Mono3) : ℤ :=
  if m.u < row.r ∨ row.a < m.v / 2 ∨ m.s < row.c then 0
  else
    ((fastChoose m.u row.r : ℤ) * ((2 * row.iIdx : ℕ) : ℤ) ^ (m.u - row.r)) *
    ((4 : ℤ) ^ (m.v / 2) * (fastChoose (V - m.v / 2) (row.a - m.v / 2) : ℤ)) *
    ((fastChoose m.s row.c : ℤ) * row.p ^ (m.s - row.c) * (row.q : ℤ) ^ (n - m.s))

/-- Nonnegative canonical residue of `entryInt53` modulo `modp`. -/
def entryMod53 (modp n V : ℕ) (row : RowSpec53) (m : Mono3) : ℕ :=
  ((entryInt53 n V row m).emod (modp : ℤ)).toNat

theorem entryMod53_cast {modp n V : ℕ} (hp : 0 < modp) (row : RowSpec53) (m : Mono3) :
    ((entryMod53 modp n V row m : ℕ) : ZMod modp) = (entryInt53 n V row m : ZMod modp) := by
  unfold entryMod53
  set z : ℤ := entryInt53 n V row m
  have hnn : 0 ≤ z.emod (modp : ℤ) := Int.emod_nonneg _ (by omega)
  have hcast : ((z.emod (modp : ℤ)).toNat : ZMod modp) = (z.emod (modp : ℤ) : ZMod modp) := by
    have h1 := congrArg (fun t : ℤ => (t : ZMod modp)) (Int.toNat_of_nonneg hnn)
    rwa [Int.cast_natCast] at h1
  rw [hcast]
  have hdiv : z = z.emod (modp : ℤ) + (modp : ℤ) * z.ediv (modp : ℤ) :=
    (Int.emod_add_mul_ediv z (modp : ℤ)).symm
  conv_rhs => rw [hdiv]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero]

/-- Fast pure-integer dominance check avoiding `ℚ` normalization in kernel reduction. -/
def isLowerMonoIntBool (aN aD bN bD : ℤ) (n V : ℕ) (E C : ℤ) (m : Mono3) : Bool :=
  let v0 : ℤ := C + 2 * (m.s : ℤ)
  let u0 : ℤ := E - 4 * (m.s : ℤ)
  let f : ℤ := u0 - (m.u : ℤ)
  let g : ℤ := v0 - (m.v : ℤ)
  decide (m.s ≤ n) &&
  decide (m.v ≤ 2 * V + (C.emod 2).toNat) &&
  decide ((m.u : ℤ) % 2 = u0 % 2) &&
  decide ((m.v : ℤ) % 2 = v0 % 2) &&
  decide (0 ≤ f * aD + g * aN) &&
  decide (0 ≤ f * bD + g * bN) &&
  decide (0 < (f * aD + g * aN) * bD + (f * bD + g * bN) * aD)

theorem isLowerMono_of_intBool {c : SlopeCase} (hv : c.valid53)
    {aN aD bN bD : ℤ} (haD : 0 < aD) (hbD : 0 < bD)
    (ha : c.left = (aN : ℚ) / (aD : ℚ)) (hb : c.right = (bN : ℚ) / (bD : ℚ))
    {m : Mono3} (hok : isLowerMonoIntBool aN aD bN bD c.n c.V c.E c.C m = true) :
    IsLowerMono c m := by
  have hk : c.k = 5 := hv.1
  have hl : c.l = 3 := hv.2.1
  unfold isLowerMonoIntBool at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨hs, hvv⟩, hpu⟩, hpv⟩, h1⟩, h2⟩, h3⟩ := hok
  have haD_pos : (0 : ℚ) < (aD : ℚ) := by exact_mod_cast haD
  have hbD_pos : (0 : ℚ) < (bD : ℚ) := by exact_mod_cast hbD
  have haD_ne : (aD : ℚ) ≠ 0 := ne_of_gt haD_pos
  have hbD_ne : (bD : ℚ) ≠ 0 := ne_of_gt hbD_pos
  set f : ℚ := (c.E : ℚ) - (m.weightE c.k : ℚ)
  set g : ℚ := (c.C : ℚ) - (m.weightH c.l : ℚ)
  have hf_eq : f = (((c.E - 4 * (m.s : ℤ) - (m.u : ℤ)) : ℤ) : ℚ) := by
    change (c.E : ℚ) - (m.weightE c.k : ℚ) = _
    unfold Mono3.weightE; rw [hk]; push_cast; ring
  have hg_eq : g = (((c.C + 2 * (m.s : ℤ) - (m.v : ℤ)) : ℤ) : ℚ) := by
    change (c.C : ℚ) - (m.weightH c.l : ℚ) = _
    unfold Mono3.weightH; rw [hl]; push_cast; ring
  have h1q : 0 ≤ f + g * c.left := by
    have hq : (0 : ℚ) ≤ (((c.E - 4 * (m.s : ℤ) - (m.u : ℤ)) * aD +
        (c.C + 2 * (m.s : ℤ) - (m.v : ℤ)) * aN : ℤ) : ℚ) := by exact_mod_cast h1
    have hrel : (aD : ℚ) * (f + g * c.left) =
        (((c.E - 4 * (m.s : ℤ) - (m.u : ℤ)) * aD +
          (c.C + 2 * (m.s : ℤ) - (m.v : ℤ)) * aN : ℤ) : ℚ) := by
      rw [hf_eq, hg_eq, ha]; field_simp [haD_ne]; push_cast; ring
    nlinarith
  have h2q : 0 ≤ f + g * c.right := by
    have hq : (0 : ℚ) ≤ (((c.E - 4 * (m.s : ℤ) - (m.u : ℤ)) * bD +
        (c.C + 2 * (m.s : ℤ) - (m.v : ℤ)) * bN : ℤ) : ℚ) := by exact_mod_cast h2
    have hrel : (bD : ℚ) * (f + g * c.right) =
        (((c.E - 4 * (m.s : ℤ) - (m.u : ℤ)) * bD +
          (c.C + 2 * (m.s : ℤ) - (m.v : ℤ)) * bN : ℤ) : ℚ) := by
      rw [hf_eq, hg_eq, hb]; field_simp [hbD_ne]; push_cast; ring
    nlinarith
  have h3q : 0 < (f + g * c.left) + (f + g * c.right) := by
    have hq : (0 : ℚ) < ((((c.E - 4 * (m.s : ℤ) - (m.u : ℤ)) * aD +
        (c.C + 2 * (m.s : ℤ) - (m.v : ℤ)) * aN) * bD +
        ((c.E - 4 * (m.s : ℤ) - (m.u : ℤ)) * bD +
          (c.C + 2 * (m.s : ℤ) - (m.v : ℤ)) * bN) * aD : ℤ) : ℚ) := by exact_mod_cast h3
    have hrel : (aD : ℚ) * (bD : ℚ) * ((f + g * c.left) + (f + g * c.right)) =
        ((((c.E - 4 * (m.s : ℤ) - (m.u : ℤ)) * aD +
          (c.C + 2 * (m.s : ℤ) - (m.v : ℤ)) * aN) * bD +
          ((c.E - 4 * (m.s : ℤ) - (m.u : ℤ)) * bD +
            (c.C + 2 * (m.s : ℤ) - (m.v : ℤ)) * bN) * aD : ℤ) : ℚ) := by
      rw [hf_eq, hg_eq, ha, hb]; field_simp [haD_ne, hbD_ne]; push_cast; ring
    have hprod_pos : (0 : ℚ) < (aD : ℚ) * (bD : ℚ) := mul_pos haD_pos hbD_pos
    nlinarith
  refine ⟨⟨hs, hvv, ?_, ?_⟩, h1q, h2q, h3q⟩
  · unfold Mono3.weightE; rw [hk]; omega
  · unfold Mono3.weightH; rw [hl]; omega

/-- Fast integer check equivalent to `IsLowerMono c m` for `(5, 3)` valid rows. -/
def isLowerMono53Bool (c : SlopeCase) (m : Mono3) : Bool :=
  let v0 : ℤ := c.C + 2 * (m.s : ℤ)
  let u0 : ℤ := c.E - 4 * (m.s : ℤ)
  let z : ℚ := if (m.v : ℤ) ≤ v0 then c.left else c.right
  let strict : Bool := decide (c.left = c.right ∨ (m.v : ℤ) = v0)
  decide (
    m.s ≤ c.n ∧
    m.v ≤ 2 * c.V + (c.C.emod 2).toNat ∧
    (m.u : ℤ) % 2 = u0 % 2 ∧
    (m.v : ℤ) % 2 = v0 % 2 ∧
    if strict then
      0 < ((u0 : ℚ) - (m.u : ℚ)) + z * ((v0 : ℚ) - (m.v : ℚ))
    else
      0 ≤ ((u0 : ℚ) - (m.u : ℚ)) + z * ((v0 : ℚ) - (m.v : ℚ)))

theorem isLowerMono53_of_bool {c : SlopeCase} (hv : c.valid53) {m : Mono3}
    (hb : isLowerMono53Bool c m = true) : IsLowerMono c m := by
  rw [isLowerMono53_iff_gridBounds hv m]
  unfold isLowerMono53Bool at hb
  have h := of_decide_eq_true hb
  dsimp only at h ⊢
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_⟩
  by_cases hs : c.left = c.right ∨ (m.v : ℤ) = c.C + 2 * (m.s : ℤ)
  · simp only [hs, decide_true, ↓reduceIte] at h ⊢
    exact h.2.2.2.2
  · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte, zero_ne_one] at h ⊢
    exact h.2.2.2.2

/-- Exact `entryInt53` equals the Bernstein polynomial coefficient contribution. -/
theorem entryInt53_rat_eq (n V : ℕ) (row : RowSpec53) (m : Mono3) :
    (entryInt53 n V row m : ℚ) =
      if row.r ≤ m.u ∧ m.v / 2 ≤ row.a ∧ row.c ≤ m.s then
        ((m.u.choose row.r : ℚ) * (row.iVal) ^ (m.u - row.r) *
          (4 : ℚ) ^ (m.v / 2) * ((V - m.v / 2).choose (row.a - m.v / 2) : ℚ)) *
        ((m.s.choose row.c : ℚ) * (row.p : ℚ) ^ (m.s - row.c) * (row.q : ℚ) ^ (n - m.s))
      else 0 := by
  unfold entryInt53 RowSpec53.iVal
  by_cases h : row.r ≤ m.u ∧ m.v / 2 ≤ row.a ∧ row.c ≤ m.s
  · have hn : ¬ (m.u < row.r ∨ row.a < m.v / 2 ∨ m.s < row.c) := by omega
    simp only [hn, h, and_self, ↓reduceIte, fastChoose_eq_choose]
    push_cast; ring
  · have hy : m.u < row.r ∨ row.a < m.v / 2 ∨ m.s < row.c := by omega
    simp [hy, h]

end FastChooseAndEntry

section FastPackedCheck

/-- Iterative limb checker matching `30`-bit base `2^30 = 1073741824`. -/
def checkLimbs (p : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | w + 1, i, j, x =>
    if (x % 1073741824) % p == (if i == j then 1 else 0) then
      checkLimbs p w i (j + 1) (x >>> 30)
    else false

/-- Tail-recursive sparse-skipping packed linear combination. -/
def spComb (acc : ℕ) : List ℕ → List ℕ → ℕ
  | a :: as, b :: bs => spComb (if a == 0 then acc else acc + a * b) as bs
  | _, _ => acc

theorem spComb_eq_add_packedLinComb (acc : ℕ) :
    ∀ as bs : List ℕ, spComb acc as bs = acc + packedLinComb as bs
  | [], _ => by simp [spComb, packedLinComb]
  | _ :: _, [] => by simp [spComb, packedLinComb]
  | a :: as, b :: bs => by
    simp only [spComb, packedLinComb]
    rw [spComb_eq_add_packedLinComb]
    by_cases ha : a = 0
    · simp [ha]
    · simp [ha]; ring

theorem checkLimbs_sound (p : ℕ) :
    ∀ (w i j x : ℕ), checkLimbs p w i j x = true →
      ∀ k : ℕ, k < w → getLimb 30 x k % p = if i = j + k then 1 else 0
  | 0, _, _, _, _, k, hk => by omega
  | w + 1, i, j, x, h, 0, _ => by
    unfold checkLimbs at h
    by_cases hcond : ((x % 1073741824) % p == (if i == j then 1 else 0)) = true
    · simpa [getLimb, Nat.shiftLeft_eq] using hcond
    · rw [ite_eq_right hcond] at h
      cases h
  | w + 1, i, j, x, h, k + 1, hk => by
    unfold checkLimbs at h
    by_cases heq : ((x % 1073741824) % p == (if i == j then 1 else 0)) = true
    · rw [ite_eq_left heq] at h
      have ih := checkLimbs_sound p w i (j + 1) (x >>> 30) h k (by omega)
      have hidx : (k + 1) * 30 = 30 + k * 30 := by ring
      have hshift : getLimb 30 (x >>> 30) k = getLimb 30 x (k + 1) := by
        unfold getLimb
        rw [hidx, Nat.shiftRight_add]
      rw [hshift] at ih
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using ih
    · rw [ite_eq_right heq] at h
      cases h

/-- Complete soundness of verifying `M * N = 1` over `ZMod p` via row-by-row
`checkLimbs p R i 0 (spComb 0 mRow_i nPacked) = true`. -/
theorem mod_inv_of_row_checks {R p : ℕ} (hp : 1 < p)
    (M_rows N_rows : List (List ℕ))
    (hMlen : M_rows.length = R) (hNlen : N_rows.length = R)
    (hMrows_len : ∀ r ∈ M_rows, r.length ≤ R)
    (hMbound : ∀ r ∈ M_rows, ∀ a ∈ r, a < p)
    (hNbound : ∀ r ∈ N_rows, ∀ b ∈ r, b < p)
    (hno_overflow : R * (p - 1) * (p - 1) < 1 <<< 30)
    (nPacked : List ℕ) (hnP : nPacked = N_rows.map (packLimbs 30))
    (hrows : ∀ i : ℕ, i < R →
      checkLimbs p R i 0 (spComb 0 (M_rows.getD i []) nPacked) = true) :
    let M_mat : Matrix (Fin R) (Fin R) (ZMod p) :=
      fun i j => ((M_rows.getD i.val []).getD j.val 0 : ZMod p)
    let N_mat : Matrix (Fin R) (Fin R) (ZMod p) :=
      fun i j => ((N_rows.getD i.val []).getD j.val 0 : ZMod p)
    N_mat * M_mat = 1 := by
  intro M_mat N_mat
  have hMN : M_mat * N_mat = 1 := by
    apply mod_inv_of_packed_check (B := 30) hp M_rows N_rows hMlen hNlen hMrows_len hMbound hNbound
      hno_overflow
    apply List.all_eq_true.mpr
    intro i hi
    have hiR : i < R := List.mem_range.mp hi
    have hok := checkLimbs_sound p R i 0 _ (hrows i hiR)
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

end FastPackedCheck

section FullSystemToWitness

/-- Master theorem for any full-row-rank `(5, 3)` system:
binds the verified sparse mod-`p` inverse directly to `FiveThreeWitness K c`
for EVERY characteristic-zero field `K`. -/
theorem fiveThreeWitness_of_row_checks {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {c : SlopeCase} (hv : c.valid53)
    {R N p : ℕ} (hp : 1 < p) (hRN : R ≤ N)
    (low : List Mono3) (hlow_len : low.length = N)
    (hlow_nodup : low.Nodup)
    (hlow_mem : ∀ m ∈ low, IsLowerMono c m)
    (rows : List RowSpec53) (hrows_len : rows.length = R)
    (hrows_cover : ∀ i ∈ ({0, 2, 4} : Finset ℚ),
      ∀ r ∈ Finset.range (c.n - c.A - c.B),
      (i = 0 → (r : ℤ) % 2 = c.E % 2) →
      ∀ a ∈ Finset.range (c.V + 1),
      ∀ j ∈ ({0, 2} : Finset ℚ),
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
            row.p = pq.1 ∧ row.q = pq.2 ∧ row.c = s_ord)
    (M_rows N_rows : List (List ℕ))
    (hMlen : M_rows.length = R) (hNlen : N_rows.length = R)
    (hMrows_len : ∀ r ∈ M_rows, r.length ≤ R)
    (hMbound : ∀ r ∈ M_rows, ∀ a ∈ r, a < p)
    (hNbound : ∀ r ∈ N_rows, ∀ b ∈ r, b < p)
    (hno_overflow : R * (p - 1) * (p - 1) < 1 <<< 30)
    (hM_bind : ∀ (i : Fin R) (j : Fin R),
      (M_rows.getD i.val []).getD j.val 0 =
        entryMod53 p c.n c.V (rows.getD i.val ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)
          (low.getD j.val ⟨0, 0, 0⟩))
    (nPacked : List ℕ) (hnP : nPacked = N_rows.map (packLimbs 30))
    (hchecks : ∀ i : ℕ, i < R →
      checkLimbs p R i 0 (spComb 0 (M_rows.getD i []) nPacked) = true) :
    FiveThreeWitness K c := by
  let drow : RowSpec53 := ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩
  let dmono : Mono3 := ⟨0, 0, 0⟩
  let U : Matrix (Fin R) (Fin N) ℤ :=
    fun i j => entryInt53 c.n c.V (rows.getD i.val drow) (low.getD j.val dmono)
  let v : Fin R → ℤ :=
    fun i => entryInt53 c.n c.V (rows.getD i.val drow) (topMono53 c)
  let cols : Fin R → Fin N := fun k => ⟨k.val, lt_of_lt_of_le k.isLt hRN⟩
  have hcols_inj : Function.Injective cols := fun a b h => by
    have hv' : (cols a).val = (cols b).val := congrArg Fin.val h
    exact Fin.ext hv'
  have hmod_inv := mod_inv_of_row_checks hp M_rows N_rows hMlen hNlen hMrows_len hMbound hNbound
    hno_overflow nPacked hnP hchecks
  have hM_eq : (fun i j : Fin R => ((M_rows.getD i.val []).getD j.val 0 : ZMod p)) =
      (U.submatrix id cols).map (Int.castRingHom (ZMod p)) := by
    ext i j
    rw [hM_bind i j, entryMod53_cast (by omega)]
    rfl
  rw [hM_eq] at hmod_inv
  obtain ⟨x, hx⟩ := exists_rat_sol_of_mod_inv hp U v cols hcols_inj _ hmod_inv
  have htop_not_mem : topMono53 c ∉ low := fun h => topMono53_not_lower hv (hlow_mem _ h)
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
    have hml : m ∈ lowSet := (Finset.mem_insert.mp hm).resolve_left hne
    exact hlow_mem m (List.mem_toFinset.mp hml)
  have hsupp_deg : ∀ m ∈ P.supp, m.s ≤ c.n := by
    intro m hm
    by_cases he : m = topMono53 c
    · rw [he]; exact (topMono53_bounds hv).1
    · exact (hlow_P m hm he).1.1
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
  apply fiveThreeWitness_of_bernstein hv P hm₀ hc₀ hlow_P
  intro i hi r hr hpi a ha j hj d x' y' hx' hy' hcop hAB r₀
  obtain ⟨⟨p₀, q₀⟩, hq_pos, hpq_eq, hrow_ex⟩ := hrows_cover i hi r hr hpi a ha j hj x' y' hx' hy' hcop hAB
  rw [show r₀ = (p₀ : ℚ) / (q₀ : ℚ) from hpq_eq.symm]
  let B : ℚ[X] := P.bernsteinZ c.V i r a
  have hB_deg : ∀ s : ℕ, B.coeff s ≠ 0 → s ≤ c.n := by
    intro s hs
    by_contra hgt
    apply hs
    unfold B AuxPoly.bernsteinZ
    rw [← Polynomial.lcoeff_apply, map_sum]
    apply Finset.sum_eq_zero
    intro m hm
    by_cases hcond : r ≤ m.u ∧ m.v / 2 ≤ a
    · simp only [hcond, and_self, ↓reduceIte, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      have hne : s ≠ m.s := by have := hsupp_deg m hm; omega
      simp [hne]
    · simp [hcond]
  apply dvd_of_scaled_taylor_rows B c.n hB_deg p₀ q₀ hq_pos _
  intro s_ord hs_ord
  obtain ⟨row, hrow_mem, hri, hrr, hra, hrj, hrp, hrq, hrc⟩ := hrow_ex s_ord hs_ord
  obtain ⟨ri_val, hri_lt, hri_get⟩ := List.getElem_of_mem hrow_mem
  let ri : Fin R := ⟨ri_val, by rw [← hrows_len]; exact hri_lt⟩
  have hrow_eq : rows.getD ri.val drow = row := by
    rw [List.getD_eq_getElem _ _ hri_lt]; exact hri_get
  have hdot := hx ri
  have hsum_eq :
      ∑ s ∈ Finset.range (c.n + 1),
        (if s_ord ≤ s then B.coeff s * (s.choose s_ord : ℚ) * (p₀ : ℚ) ^ (s - s_ord) * (q₀ : ℚ) ^ (c.n - s) else 0) =
      (∑ j : Fin N, (U ri j : ℚ) * x j) + (v ri : ℚ) := by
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
    change ∑ m ∈ insert (topMono53 c) lowSet, (entryInt53 c.n c.V row m : ℚ) * P.coeff m = _
    rw [Finset.sum_insert htop_not_lowSet, hc₀, mul_one, add_comm]
    congr 1
    · rw [show (∑ m ∈ lowSet, (entryInt53 c.n c.V row m : ℚ) * P.coeff m) =
        ∑ j : Fin N, (entryInt53 c.n c.V row (low.getD j.val dmono) : ℚ) *
          P.coeff (low.getD j.val dmono) from by
        symm
        refine Finset.sum_bij (fun j _ => low.getD j.val dmono) ?_ ?_ ?_ ?_
        · intro j _
          have hj : j.val < low.length := by rw [hlow_len]; exact j.isLt
          rw [List.getD_eq_getElem _ _ hj]
          exact List.mem_toFinset.mpr (List.getElem_mem _)
        · intro a _ b _ hab
          have ha : a.val < low.length := by rw [hlow_len]; exact a.isLt
          have hb : b.val < low.length := by rw [hlow_len]; exact b.isLt
          rw [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ hb] at hab
          exact Fin.ext ((List.Nodup.getElem_inj_iff hlow_nodup).mp hab)
        · intro m hm
          obtain ⟨k, hk, hget⟩ := List.getElem_of_mem (List.mem_toFinset.mp hm)
          refine ⟨⟨k, by rw [← hlow_len]; exact hk⟩, Finset.mem_univ _, ?_⟩
          rw [List.getD_eq_getElem _ _ hk]; exact hget
        · intro _ _; rfl]
      apply Finset.sum_congr rfl
      intro j _
      rw [hcoeff_low j]
      simp only [U]
      rw [hrow_eq]
    · simp only [v]
      rw [hrow_eq]
  rw [hsum_eq, hdot]

end FullSystemToWitness

end Conjectures.Erdos.P931

#print axioms Conjectures.Erdos.P931.isLowerMono_of_intBool
#print axioms Conjectures.Erdos.P931.fastChoose_eq_choose
#print axioms Conjectures.Erdos.P931.entryMod53_cast
#print axioms Conjectures.Erdos.P931.entryInt53_rat_eq
#print axioms Conjectures.Erdos.P931.mod_inv_of_row_checks
#print axioms Conjectures.Erdos.P931.fiveThreeWitness_of_row_checks

