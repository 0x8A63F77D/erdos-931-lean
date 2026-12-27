module
public import Erdos931.Integer.IntegerLUFast
@[expose] public section

/-! Index dense rows in increasing order to reuse the sparse dot product proof.
We encode the right operands from the original tables and check the entire
inverse product and kernel table. Each earlier chunk follows by taking its
original interval from the full result. -/

namespace Conjectures.Erdos.P931.IntegerDense

open IntegerFastChecks IntegerMultiChecks IntegerLUFast
noncomputable section

def numbered (i : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | a :: as => (i, a) :: numbered (i + 1) as

def bound (xs : List Nat) : Bool :=
  Nat.ble xs.length 256 && xs.all (fun a => Nat.ble a 1024)

def pack : List Nat → Nat
  | [] => 0
  | a :: as => Nat.add a (Nat.mul radix (pack as))

private theorem lower_pack (xs : List Nat) (i : Nat) :
    lower (numbered i xs) = pack xs * radix ^ i := by
  induction xs generalizing i with
  | nil => simp [numbered, lower, pack]
  | cons x xs ih =>
    rw [numbered, lower, ih, pow_succ, pack]
    change _ = (x + radix * pack xs) * radix ^ i
    rw [Nat.add_mul]
    rw [Nat.mul_comm radix (pack xs), Nat.mul_assoc, Nat.mul_comm radix]

private theorem numbered_length (xs : List Nat) (i : Nat) :
    (numbered i xs).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => simp [numbered, ih]

private theorem numbered_sorted (xs : List Nat) (i : Nat) :
    isSortedLt (numbered i xs) = true := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [numbered]
      change (decide (i < i + 1) && isSortedLt (numbered (i + 1) (y :: ys))) = true
      simp [ih]

private theorem numbered_bound (xs : List Nat) (i : Nat) (hn : i + xs.length ≤ 256)
    (h : xs.all (fun a => Nat.ble a 1024) = true) :
    (numbered i xs).all (fun p => Nat.ble p.1 255 && Nat.ble p.2 1024) = true := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at hn
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [numbered, List.all_cons, ih (i + 1) (by omega) h.2]
    simp only [h.1, Bool.and_true, Nat.ble_eq]
    omega

private theorem valid_numbered (xs : List Nat) (h : bound xs = true) :
    valid (numbered 0 xs) = true := by
  simp only [bound, Bool.and_eq_true, Nat.ble_eq] at h
  simp only [valid, numbered_length, numbered_sorted, Nat.ble_eq, Bool.and_eq_true]
  exact ⟨⟨h.1, trivial⟩, numbered_bound xs 0 (by omega) h.2⟩

private theorem dot_eq (xs ys : List Nat) (i : Nat) :
    dotSparse (numbered i xs) (numbered i ys) = dotNat xs ys := by
  induction xs generalizing i ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [numbered, dotSparse, sparseStep, beq_self_eq_true, ↓reduceIte, ih, dotNat]
      rfl

def packTop (i : Nat) : List Nat → Nat
  | [] => 0
  | a :: xs => Nat.add (a <<< (40 * (255 - i))) (packTop (i+1) xs)

private theorem upper_pack (xs : List Nat) (i : Nat) :
    packTop i xs = upper (numbered i xs) := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    rw [packTop, numbered, upper, ih, Nat.shiftLeft_eq, pow_mul]
    rfl

def extract (x y : Nat) : Nat :=
  Nat.mod (Nat.mul x y >>> 10200) radix

private theorem shift_eq (z i : Nat) : z >>> (40 * i) = z / radix ^ i := by
  rw [Nat.shiftRight_eq_div_pow, pow_mul]
  rfl

private theorem extract_eq (x y : Nat) : extract x y = middle x y :=
  congrArg (fun z => Nat.mod z radix) (shift_eq (Nat.mul x y) 255)

theorem packed_dot (xs ys : List Nat) (hx : bound xs = true) (hy : bound ys = true) :
    extract (pack xs) (packTop 0 ys) = dotNat xs ys := by
  rw [extract_eq, upper_pack]
  have h := middle_sound _ _ (valid_numbered xs hx) (valid_numbered ys hy)
  rwa [lower_pack, pow_zero, Nat.mul_one, dot_eq] at h

def cache : List (List Nat) → List Nat → Bool
  | [], [] => true
  | r :: rs, v :: vs =>
    bound r && Nat.beq v (packTop 0 r) && cache rs vs
  | _, _ => false

def invRow (r : Nat) : List Nat → Nat → Nat → Bool
  | [], _, _ => true
  | v :: vs, t, j =>
    Nat.beq (extract r v % 1009) (if Nat.beq j t then 1 else 0) && invRow r vs t (j + 1)

def inv (vs : List Nat) : List (List Nat) → Nat → Bool
  | [], _ => true
  | r :: rs, i => bound r && invRow (pack r) vs i 0 && inv vs rs (i + 1)

private theorem invRow_sound {cs : List (List Nat)} {vs : List Nat} (hc : cache cs vs = true)
    {r : List Nat} (hr : bound r = true) (t j : Nat) (h : invRow (pack r) vs t j = true) :
    checkInvRow r cs t j = true := by
  induction cs generalizing vs j with
  | nil => rfl
  | cons c cs ih =>
    cases vs with
    | nil => simp [cache] at hc
    | cons v vs =>
      simp only [cache, Bool.and_eq_true, Nat.beq_eq] at hc
      obtain ⟨⟨hy, rfl⟩, htail⟩ := hc
      rw [invRow, Bool.and_eq_true, packed_dot _ _ hr hy] at h
      rw [checkInvRow, Bool.and_eq_true]
      exact ⟨h.1, ih htail (j+1) h.2⟩

theorem inv_sound {cs : List (List Nat)} {vs : List Nat} (hc : cache cs vs = true)
    {rs : List (List Nat)} {i : Nat} (h : inv vs rs i = true) :
    checkInvChunk cs rs i = true := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rs ih =>
    rw [inv, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [checkInvChunk, Bool.and_eq_true]
    exact ⟨invRow_sound hc h.1.1 i 0 h.1.2, ih h.2⟩

def kernel (vs : List Nat) (rs : List (List Nat)) : Bool :=
  rs.all fun r => bound r && vs.all fun v => Nat.beq (extract (pack r) v % 1009) 0

private theorem dot_comm (xs ys : List Nat) : dotNat xs ys = dotNat ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      change x * y + dotNat xs ys = y * x + dotNat ys xs
      rw [Nat.mul_comm x, ih]

private theorem kernelRow_sound {cs : List (List Nat)} {vs : List Nat} (hc : cache cs vs = true)
    {r : List Nat} (hr : bound r = true)
    (h : (vs.all fun v => Nat.beq (extract (pack r) v % 1009) 0) = true) :
    checkKernelVec cs r = true := by
  unfold checkKernelVec
  induction cs generalizing vs with
  | nil => rfl
  | cons c cs ih =>
    cases vs with
    | nil => simp [cache] at hc
    | cons v vs =>
      simp only [cache, Bool.and_eq_true, Nat.beq_eq] at hc
      obtain ⟨⟨hy, rfl⟩, htail⟩ := hc
      rw [List.all_cons, Bool.and_eq_true, packed_dot _ _ hr hy, dot_comm r] at h
      rw [List.all_cons, Bool.and_eq_true]
      exact ⟨h.1, ih htail h.2⟩

theorem kernel_sound {cs : List (List Nat)} {vs : List Nat} (hc : cache cs vs = true)
    {rs : List (List Nat)} (h : kernel vs rs = true) :
    checkKernelChunk cs rs = true := by
  rw [checkKernelChunk, List.all_eq_true]
  intro r hr
  obtain ⟨hb, hv⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp h r hr)
  exact kernelRow_sound hc hb hv

def encode (xs : List (List Nat)) : List Nat :=
  xs.map fun x => packTop 0 x

private theorem encode_sound {xs : List (List Nat)} (h : xs.all bound = true) :
    cache xs (encode xs) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    change cache (x :: xs) (packTop 0 x :: encode xs) = true
    simp only [cache, h.1, Nat.beq_eq, ih h.2, Bool.and_eq_true, and_self]

theorem full_inv {cs rs : List (List Nat)} (h : (cs.all bound && inv (encode cs) rs 0) = true) :
    checkInvChunk cs rs 0 = true := by
  obtain ⟨hc,hi⟩ := (Bool.and_eq_true _ _).mp h
  exact inv_sound (encode_sound hc) hi

theorem full_kernel {cs rs : List (List Nat)} (h : (cs.all bound && kernel (encode cs) rs) = true) :
    checkKernelChunk cs rs = true := by
  obtain ⟨hc,hi⟩ := (Bool.and_eq_true _ _).mp h
  exact kernel_sound (encode_sound hc) hi

private theorem inv_drop {cs rs : List (List Nat)} {j : Nat}
    (h : checkInvChunk cs rs j = true) (i : Nat) :
    checkInvChunk cs (rs.drop i) (j+i) = true := by
  induction i generalizing rs j with
  | zero => exact h
  | succ i ih =>
    cases rs with
    | nil => rfl
    | cons r rs =>
      rw [List.drop_succ_cons, show j + (i+1) = j+1+i by omega]
      rw [checkInvChunk, Bool.and_eq_true] at h
      exact ih h.2

private theorem inv_take {cs rs : List (List Nat)} {j : Nat}
    (h : checkInvChunk cs rs j = true) (n : Nat) :
    checkInvChunk cs (rs.take n) j = true := by
  induction n generalizing rs j with
  | zero => rfl
  | succ n ih =>
    cases rs with
    | nil => rfl
    | cons r rs =>
      rw [checkInvChunk, Bool.and_eq_true] at h
      rw [List.take_succ_cons, checkInvChunk, Bool.and_eq_true]
      exact ⟨h.1, ih h.2⟩

theorem inv_range {cs rs : List (List Nat)} (h : checkInvChunk cs rs 0 = true) (i n : Nat) :
    checkInvChunk cs ((rs.drop i).take n) i = true := by
  simpa only [Nat.zero_add] using inv_take (inv_drop h i) n

theorem kernel_range {cs rs : List (List Nat)} (h : checkKernelChunk cs rs = true) (i n : Nat) :
    checkKernelChunk cs ((rs.drop i).take n) = true := by
  rw [checkKernelChunk, List.all_eq_true] at *
  intro r hr
  exact h r (List.mem_of_mem_drop (List.mem_of_mem_take hr))

theorem dotZ_eq_dotNat (xs ys : List ℕ) : dotZ xs ys = dotNat xs ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => rw [dotZ, dotNat, ih]

private theorem cols_of_row {r : List ℕ} {cs : List (List ℕ)} {i j : ℕ}
    (h : checkInvRow r cs i j = true) : checkCols 1009 i r j cs = true := by
  induction cs generalizing j with
  | nil => rfl
  | cons c cs ih =>
    simp only [checkInvRow, Bool.and_eq_true, Nat.beq_eq] at h
    rw [checkCols, Bool.and_eq_true, decide_eq_true_eq, dotZ_eq_dotNat]
    exact ⟨by simpa only [eq_comm (a := i) (b := j)] using h.1, ih h.2⟩

private theorem row_at {cs rs : List (List ℕ)} {start : ℕ}
    (h : checkInvChunk cs rs start = true) (i : ℕ) (hi : i < rs.length) :
    checkInvRow (rs.getD i []) cs (start + i) 0 = true := by
  induction rs generalizing start i with
  | nil => simp at hi
  | cons r rs ih =>
    rw [checkInvChunk, Bool.and_eq_true] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      rw [List.getD_cons_succ, show start + i.succ = start + 1 + i by omega]
      exact ih h.2 i (by simpa using hi)

theorem cols_at {cs rs : List (List ℕ)} {n : ℕ}
    (hn : rs.length = n) (h : checkInvChunk cs rs 0 = true) (i : ℕ) (hi : i < n) :
    checkCols 1009 i (rs.getD i []) 0 cs = true := by
  apply cols_of_row
  simpa only [Nat.zero_add] using row_at h i (hn.symm ▸ hi)

end
end Conjectures.Erdos.P931.IntegerDense

#print axioms Conjectures.Erdos.P931.IntegerDense.full_inv
#print axioms Conjectures.Erdos.P931.IntegerDense.full_kernel
#print axioms Conjectures.Erdos.P931.IntegerDense.cols_at
