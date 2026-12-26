module
public import Conjectures.Erdos.P931.FiveThreeGenBridge

@[expose] public section

/-!
# Kernel checks for base-2^32 inverse certificates for the 5+3 systems

Each matrix row is stored as a single natural number, ten bits per coefficient.
The first factor of the Bernstein entry depends only on u, the second on v
and the third on s. Pack three short tables for each row and use them to prove
the original binding equality, including its exact pivot order.

The inverse and product checks use whole-row operations. A mask with ten low
bits per slot checks every digit against 1024 before and after adding fifteen.
For a product row, subtract its target diagonal bit and check the quotient
by 1009. Its 22-bit digits guarantee no carries when restoring the dividend.
The soundness theorems produce the original recursive Boolean checks.
-/

namespace Conjectures.Erdos.P931

/-- The first coefficient occupies the ten least significant bits. -/
def unpackRow53 : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => x % 1024 :: unpackRow53 n (x >>> 10)

end Conjectures.Erdos.P931

namespace Conjectures.Erdos.P931.Packed53

def U (r : RowSpec53) (u : ℕ) : ℤ :=
  if u < r.r then 0 else
    (fastChoose u r.r : ℤ) * ((2 * r.iIdx : ℕ) : ℤ) ^ (u - r.r)

def V (d : ℕ) (r : RowSpec53) (v : ℕ) : ℤ :=
  if r.a < v / 2 then 0 else
    (4 : ℤ) ^ (v / 2) * (fastChoose (d - v / 2) (r.a - v / 2) : ℤ)

def S (n : ℕ) (r : RowSpec53) (s : ℕ) : ℤ :=
  if s < r.c then 0 else
    (fastChoose s r.c : ℤ) * r.p ^ (s - r.c) * (r.q : ℤ) ^ (n - s)

private theorem factored (n d : ℕ) (r : RowSpec53) (m : Mono3) :
    entryInt53 n d r m = U r m.u * V d r m.v * S n r m.s := by
  unfold entryInt53 U V S
  by_cases hu : m.u < r.r
  · simp [hu]
  by_cases hv : r.a < m.v / 2
  · simp [hv]
  by_cases hs : m.s < r.c
  · simp [hs]
  simp [hu, hv, hs]

def res (x : ℤ) : ℕ := (x % 1009).toNat

private theorem res_mul (a b : ℤ) : res (a * b) = res a * res b % 1009 := by
  have ha : 0 ≤ a % 1009 := Int.emod_nonneg _ (by decide)
  have hb : 0 ≤ b % 1009 := Int.emod_nonneg _ (by decide)
  unfold res
  rw [Int.mul_emod, Int.toNat_emod (Int.mul_nonneg ha hb) (by decide), Int.toNat_mul ha hb]
  rfl

def table (w : ℕ) (f : ℕ → ℤ) : ℕ :=
  packLimbs 10 ((List.range w).map (fun a => res (f a)))

private theorem lookup {w i : ℕ} (f : ℕ → ℤ) (h : i < w) :
    getLimb 10 (table w f) i = res (f i) := by
  have b : ∀ a ∈ (List.range w).map (fun x => res (f x)), a < 1 <<< 10 := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    have hx := Int.emod_lt_of_pos (f x) (show (0 : ℤ) < 1009 by decide)
    unfold res
    change _ < 1024
    omega
  unfold table
  rw [getLimb_packLimbs_eq _ _ b, List.getD_eq_getElem _ _ (by simpa using h),
      List.getElem_map, List.getElem_range]

def entry (n d : ℕ) (r : RowSpec53) (m : Mono3) : ℕ :=
  if m.u < 64 ∧ m.v < 32 ∧ m.s < 32 then
    (getLimb 10 (table 64 (U r)) m.u * getLimb 10 (table 32 (V d r)) m.v % 1009) *
      getLimb 10 (table 32 (S n r)) m.s % 1009
  else entryMod53 1009 n d r m

private theorem entry_eq (n d : ℕ) (r : RowSpec53) (m : Mono3) :
    entry n d r m = entryMod53 1009 n d r m := by
  unfold entry
  split
  · next h =>
      change _ = res (entryInt53 n d r m)
      rw [factored, res_mul, res_mul, lookup _ h.1, lookup _ h.2.1, lookup _ h.2.2]
  · rfl

theorem bind {xs : List ℕ} {ms : List Mono3} {n d : ℕ} {r : RowSpec53}
    (h : xs = ms.map (entry n d r)) :
    xs = ms.map (entryMod53 1009 n d r) := by
  rw [h, show entry n d r = entryMod53 1009 n d r from funext (entry_eq n d r)]

def agrees (f : Mono3 → ℕ) : List Mono3 → ℕ → Bool
  | [], _ => true
  | m :: ms, x => (x % 1024 == f m) && agrees f ms (x >>> 10)

private theorem agrees_spec {f : Mono3 → ℕ} {ms : List Mono3} {x : ℕ}
    (h : agrees f ms x = true) : unpackRow53 ms.length x = ms.map f := by
  induction ms generalizing x with
  | nil => rfl
  | cons m ms ih =>
    simp only [agrees, Bool.and_eq_true, beq_iff_eq] at h
    rw [List.length_cons, unpackRow53, h.1, ih h.2, List.map_cons]

theorem bind_packed {ms : List Mono3} {n d w x : ℕ} {r : RowSpec53}
    (hw : ms.length = w) (h : agrees (entry n d r) ms x = true) :
    unpackRow53 w x = ms.map (entryMod53 1009 n d r) := by
  rw [← hw]
  exact bind (agrees_spec h)

/-- One at the bottom of every 32-bit slot. -/
def ones (w : ℕ) : ℕ := ((1 <<< (32 * w)) - 1) / 4294967295

private theorem expand (w : ℕ) :
    1 <<< (32 * (w + 1)) = (1 <<< (32 * w)) * 4294967296 := by
  rw [Nat.mul_succ, Nat.shiftLeft_add, Nat.shiftLeft_eq]

private theorem ones_spec (w : ℕ) : 4294967295 * ones w + 1 = 1 <<< (32 * w) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have e : (1 <<< (32 * (w + 1))) - 1 =
        4294967295 * (1 + 4294967296 * ones w) := by rw [expand]; omega
    unfold ones at *
    rw [e, Nat.mul_div_cancel_left _ (by decide)]
    rw [expand]
    omega

private theorem ones_succ (w : ℕ) : ones (w + 1) = 1 + 4294967296 * ones w := by
  have h := ones_spec (w + 1)
  rw [expand] at h
  have := ones_spec w
  omega

private theorem peel {w k x : ℕ} (hk : 2 ^ k - 1 < 4294967296)
    (h : x &&& ((2 ^ k - 1) * ones (w + 1)) = x) :
    x % 4294967296 < 2 ^ k ∧
    (x / 4294967296) &&& ((2 ^ k - 1) * ones w) = x / 4294967296 := by
  have e : (2 ^ k - 1) * ones (w + 1) =
      2 ^ k - 1 + 4294967296 * ((2 ^ k - 1) * ones w) := by
    rw [ones_succ, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
  rw [e] at h
  have lo := congrArg (fun n : ℕ => n % 2 ^ 32) h
  have hi := congrArg (fun n : ℕ => n / 2 ^ 32) h
  rw [Nat.and_mod_two_pow, show 2 ^ 32 = (4294967296 : ℕ) from rfl,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk, Nat.and_two_pow_sub_one_eq_mod] at lo
  rw [Nat.and_div_two_pow, show 2 ^ 32 = (4294967296 : ℕ) from rfl,
      Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hk, Nat.zero_add] at hi
  have lt := Nat.mod_lt (x % 4294967296) (Nat.two_pow_pos k)
  rw [lo] at lt
  exact ⟨lt, hi⟩

/-- Simultaneously check that each digit lies below 1024, before and after adding 15. -/
def bound (w x : ℕ) : Bool :=
  let mask := 1023 * ones w
  let y := x + 15 * ones w
  (x &&& mask == x) && (y &&& mask == y)

theorem bound_sound {w x : ℕ} (h : bound w x = true) :
    checkLimbBoundB 32 4294967296 1009 w x = true := by
  induction w generalizing x with
  | zero =>
    have hx : x &&& 0 = x := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
    rw [Nat.and_zero] at hx
    rw [← hx]
    rfl
  | succ w ih =>
    simp only [bound, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨ha, hb⟩ := peel (w := w) (k := 10) (by decide) h.1
    obtain ⟨hc, hd⟩ := peel (w := w) (k := 10) (by decide) h.2
    rw [ones_succ] at hc hd
    rw [show 2 ^ 10 = (1024 : ℕ) from rfl] at ha hc
    have hx : x % 4294967296 < 1009 := by omega
    have hy : (x + 15 * (1 + 4294967296 * ones w)) / 4294967296 =
        x / 4294967296 + 15 * ones w := by omega
    rw [hy] at hd
    rw [checkLimbBoundB, ite_eq_left hx, Nat.shiftRight_eq_div_pow]
    apply ih
    simp only [bound, Bool.and_eq_true, beq_iff_eq]
    exact ⟨hb, hd⟩

private def delta (i j : ℕ) := if i < j then 0 else 1 <<< (32 * (i - j))

private theorem delta_step (i j : ℕ) :
    delta i j = (if i == j then 1 else 0) + 4294967296 * delta i (j + 1) := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [delta, h, show i < j + 1 by omega, ne_of_lt h]
  · simp [delta]
  · simp only [delta, ite_eq_right (not_lt.mpr h.le), ite_eq_right (show ¬ i < j + 1 by omega),
      beq_iff_eq, ite_eq_right (ne_of_gt h), Nat.zero_add]
    rw [show i - j = i - (j + 1) + 1 by omega, expand, Nat.mul_comm]

private theorem check {w i j q : ℕ} (h : q &&& (4194303 * ones w) = q) :
    checkLimbsB 32 4294967296 1009 w i j (1009 * q + delta i j) = true := by
  induction w generalizing j q with
  | zero => rfl
  | succ w ih =>
    obtain ⟨ha, hb⟩ := peel (w := w) (k := 22) (by decide) h
    change q % 4294967296 < 4194304 at ha
    have hb1 : (if i == j then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
    have hlt : 1009 * (q % 4294967296) + (if i == j then 1 else 0) < 4294967296 := by omega
    have hs : 1009 * q + delta i j =
        1009 * (q % 4294967296) + (if i == j then 1 else 0) +
          4294967296 * (1009 * (q / 4294967296) + delta i (j + 1)) := by
      rw [delta_step]
      omega
    have e : (1009 * q + delta i j) % 4294967296 % 1009 = (if i == j then 1 else 0) := by
      rw [hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, Nat.mul_add_mod_self_left,
          Nat.mod_eq_of_lt (lt_of_le_of_lt hb1 (by decide : 1 < 1009))]
    have d : (1009 * q + delta i j) >>> 32 = 1009 * (q / 4294967296) + delta i (j + 1) := by
      rw [Nat.shiftRight_eq_div_pow, show 2 ^ 32 = (4294967296 : ℕ) from rfl, hs,
          Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlt, Nat.zero_add]
    rw [checkLimbsB, ite_eq_left (beq_iff_eq.mpr e), d]
    exact ih hb

/-- Verify the quotient and its 22-bit slots, precluding carries in the product. -/
def product (w i x : ℕ) : Bool :=
  let u := 1 <<< (32 * i)
  let q := (x - u) / 1009
  (x == 1009 * q + u) && (q &&& (4194303 * ones w) == q)

theorem product_sound {w i x : ℕ} (h : product w i x = true) :
    checkLimbsB 32 4294967296 1009 w i 0 x = true := by
  simp only [product, Bool.and_eq_true, beq_iff_eq] at h
  have hc := check (i := i) (j := 0) h.2
  simp only [delta, Nat.not_lt_zero, ite_false, Nat.sub_zero] at hc
  rw [h.1]
  exact hc

end Conjectures.Erdos.P931.Packed53

#print axioms Conjectures.Erdos.P931.Packed53.bind_packed
#print axioms Conjectures.Erdos.P931.Packed53.bound_sound
#print axioms Conjectures.Erdos.P931.Packed53.product_sound
