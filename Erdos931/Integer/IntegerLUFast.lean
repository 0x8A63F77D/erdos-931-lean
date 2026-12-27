module
public import Erdos931.Integer.IntegerMultiChecks
@[expose] public section

namespace Conjectures.Erdos.P931.IntegerLUFast

open GeneralFirstOrder IntegerFastChecks IntegerMultiChecks
noncomputable section

def radix : Nat := 1099511627776

def lower : List (Nat × Nat) → Nat
  | [] => 0
  | (i, a) :: xs => a * radix ^ i + lower xs

def upper : List (Nat × Nat) → Nat
  | [] => 0
  | (i, a) :: xs => a * radix ^ (255 - i) + upper xs

def valid (xs : List (Nat × Nat)) : Bool :=
  Nat.ble xs.length 256 && isSortedLt xs && xs.all (fun p => Nat.ble p.1 255 && Nat.ble p.2 1024)

def middle (x y : Nat) : Nat := (x * y / radix ^ 255) % radix

def sameCol {n : Nat} (a b : Col n) : Bool := Nat.beq a.u b.u && Nat.beq a.v b.v && Nat.beq a.s b.s

def validCache {n : Nat} (cs : List (Col n)) :
    List Nat → List (List (Nat × Nat)) → List (Nat × Col n) → Bool
  | [], [], [] => true
  | p :: ps, r :: rs, (v, c) :: vs =>
    valid r && Nat.beq v (upper r) && sameCol c (cs.getD p ⟨0,0,0,Nat.zero_le n⟩) &&
    validCache cs ps rs vs
  | _, _, _ => false

def rowAux {n : Nat} (i j k l : Nat) (rs : RowSpec) (value : Nat) : List (Nat × Col n) → Bool
  | [] => true
  | (v,c) :: vs => Nat.beq (middle value v % 1009) (scaledEntrySpecNat n i j k l rs c) &&
    rowAux i j k l rs value vs

def checkRow {n : Nat} (i j k l : Nat) (rs : RowSpec) (xs : List (Nat × Nat))
    (cache : List (Nat × Col n)) : Bool :=
  valid xs && rowAux i j k l rs (lower xs) cache

/-- A product of sparse polynomials whose coefficient at index 255 is `d`.
The two bounds reserve at most 1024² per pair of input entries. -/
private def Fits (x d count : Nat) : Prop :=
  ∃ lo hi : Nat, x = lo + radix ^ 255 * (d + radix * hi) ∧
    lo ≤ radix ^ 254 * (1048576 * count) ∧ d ≤ 1048576 * count

private theorem fits_zero : Fits 0 0 0 := by
  exact ⟨0, 0, by simp, by simp, by simp⟩

private theorem Fits.add {x d n y e m : Nat} (hx : Fits x d n) (hy : Fits y e m) :
    Fits (x + y) (d + e) (n + m) := by
  obtain ⟨a, b, rfl, ha, hd⟩ := hx
  obtain ⟨c, f, rfl, hc, he⟩ := hy
  refine ⟨a + c, b + f, ?_, ?_, ?_⟩
  · simp only [Nat.mul_add]
    ac_rfl
  · rw [Nat.mul_add, Nat.mul_add]
    exact Nat.add_le_add ha hc
  · rw [Nat.mul_add]
    exact Nat.add_le_add hd he

private theorem fits_pair (i a j b : Nat) (hi : i ≤ 255) (ha : a ≤ 1024)
    (hj : j ≤ 255) (hb : b ≤ 1024) :
    Fits (a * radix ^ i * (b * radix ^ (255-j))) (if i = j then a*b else 0) 1 := by
  have hab : a * b ≤ 1048576 := Nat.mul_le_mul ha hb
  rw [mul_mul_mul_comm, ← pow_add]
  by_cases h : i = j
  · rw [ite_eq_left h, show i + (255-j) = 255 by omega]
    exact ⟨0, 0, by simp [Nat.mul_comm], Nat.zero_le _, by simpa using hab⟩
  rw [ite_eq_right h]
  by_cases hlt : i < j
  · refine ⟨a*b * radix ^ (i + (255-j)), 0, by simp, ?_, Nat.zero_le _⟩
    rw [Nat.mul_one, Nat.mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < radix) (by omega)) hab
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show 255 + 1 ≤ i + (255-j) by omega)
    rw [hk, pow_add, pow_succ]
    refine ⟨0, a*b*radix^k, ?_, Nat.zero_le _, Nat.zero_le _⟩
    simp only [Nat.zero_add]
    ac_rfl

private def Bounded (xs : List (Nat × Nat)) : Prop :=
  ∀ p ∈ xs, p.1 ≤ 255 ∧ p.2 ≤ 1024

private theorem fits_above (i a : Nat) (hi : i ≤ 255) (ha : a ≤ 1024)
    (ys : List (Nat × Nat)) (hy : Bounded ys) (hlt : ∀ p ∈ ys, i < p.1) :
    Fits (a * radix ^ i * upper ys) 0 ys.length := by
  induction ys with
  | nil => simpa [upper] using fits_zero
  | cons p ys ih =>
    rcases p with ⟨j,b⟩
    have hj : j ≤ 255 ∧ b ≤ 1024 := hy (j,b) List.mem_cons_self
    have hne : i ≠ j := Nat.ne_of_lt (hlt (j,b) List.mem_cons_self)
    have h := fits_pair i a j b hi ha hj.1 hj.2
    rw [ite_eq_right hne] at h
    have ht := ih (fun p hp => hy p (List.mem_cons_of_mem _ hp)) (fun p hp => hlt p (List.mem_cons_of_mem _ hp))
    rw [upper, Nat.mul_add, List.length_cons, Nat.add_comm ys.length]
    exact h.add ht

private theorem fits_below (xs : List (Nat × Nat)) (hx : Bounded xs)
    (j b : Nat) (hj : j ≤ 255) (hb : b ≤ 1024) (hlt : ∀ p ∈ xs, j < p.1) :
    Fits (lower xs * (b * radix ^ (255-j))) 0 xs.length := by
  induction xs with
  | nil => simpa [lower] using fits_zero
  | cons p xs ih =>
    rcases p with ⟨i,a⟩
    have hi : i ≤ 255 ∧ a ≤ 1024 := hx (i,a) List.mem_cons_self
    have hne : i ≠ j := Nat.ne_of_gt (hlt (i,a) List.mem_cons_self)
    have h := fits_pair i a j b hi.1 hi.2 hj hb
    rw [ite_eq_right hne] at h
    have ht := ih (fun p hp => hx p (List.mem_cons_of_mem _ hp)) (fun p hp => hlt p (List.mem_cons_of_mem _ hp))
    rw [lower, Nat.add_mul, List.length_cons, Nat.add_comm xs.length]
    exact h.add ht

private theorem fits_middle {x d n : Nat} (h : Fits x d n) (hn : n ≤ 256 * 256) :
    x / radix ^ 255 % radix = d := by
  obtain ⟨lo, hi, rfl, hlo, hd⟩ := h
  have hm : 1048576 * n < radix := by unfold radix; omega
  have hlt : lo < radix ^ 255 := by
    rw [show radix ^ 255 = radix ^ 254 * radix by rw [pow_succ]]
    exact Nat.lt_of_le_of_lt hlo (Nat.mul_lt_mul_of_pos_left hm (Nat.pow_pos (by decide : 0 < radix)))
  rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < radix)), Nat.div_eq_of_lt hlt,
    Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hd hm)]

private theorem valid_spec {xs : List (Nat × Nat)} (h : valid xs = true) :
    xs.length ≤ 256 ∧ isSortedLt xs = true ∧ Bounded xs := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem sorted_head {i a : Nat} {xs : List (Nat × Nat)}
    (h : isSortedLt ((i,a) :: xs) = true) :
    isSortedLt xs = true ∧ ∀ p ∈ xs, i < p.1 := by
  induction xs generalizing i a with
  | nil => simp [isSortedLt]
  | cons p xs ih =>
    simp only [isSortedLt, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨h.2, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact h.1
    · exact Nat.lt_trans h.1 ((ih h.2).2 q hq)

private theorem fits_full (xs ys : List (Nat × Nat)) (hxs : isSortedLt xs = true)
    (hys : isSortedLt ys = true) (hx : Bounded xs) (hy : Bounded ys) :
    Fits (lower xs * upper ys) (dotSparse xs ys) (xs.length * ys.length) := by
  suffices h : ∀ (n : ℕ) (xs ys : List (Nat × Nat)),
      xs.length + ys.length ≤ n → isSortedLt xs = true → isSortedLt ys = true →
      Bounded xs → Bounded ys →
      Fits (lower xs * upper ys) (dotSparse xs ys) (xs.length * ys.length) by
    exact h _ xs ys le_rfl hxs hys hx hy
  intro n
  induction n with
  | zero =>
    intro xs ys hn _ _ _ _
    have h : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h
    simpa [lower, dotSparse] using fits_zero
  | succ n ih =>
    intro xs ys hn sx sy bx bys
    cases xs with
    | nil => simpa [lower, dotSparse] using fits_zero
    | cons p xs =>
      rcases p with ⟨i,a⟩
      cases ys with
      | nil => simpa [upper, dotSparse, sparseStep] using fits_zero
      | cons q ys =>
        rcases q with ⟨j,b⟩
        have hxi : i ≤ 255 ∧ a ≤ 1024 := bx (i,a) List.mem_cons_self
        have hyj : j ≤ 255 ∧ b ≤ 1024 := bys (j,b) List.mem_cons_self
        have tx : Bounded xs := fun p hp => bx p (List.mem_cons_of_mem _ hp)
        have ty : Bounded ys := fun p hp => bys p (List.mem_cons_of_mem _ hp)
        obtain ⟨sx', lx⟩ := sorted_head sx
        obtain ⟨sy', ly⟩ := sorted_head sy
        rw [dotSparse, sparseStep]
        by_cases hij : i = j
        · subst j
          have heq := fits_pair i a i b hxi.1 hxi.2 hyj.1 hyj.2
          rw [ite_eq_left rfl] at heq
          have hup := fits_above i a hxi.1 hxi.2 ys ty ly
          have hdown := fits_below xs tx i b hyj.1 hyj.2 lx
          have htail := ih xs ys (by simp only [List.length_cons] at hn; omega) sx' sy' tx ty
          simp only [beq_self_eq_true, ite_true, lower, upper, Nat.add_mul, Nat.mul_add, List.length_cons]
          have hp := (heq.add hup).add (hdown.add htail)
          simp only [Nat.add_zero, Nat.zero_add] at hp
          convert hp using 1 <;> ring
        · rw [beq_false_of_ne hij]
          simp only [Bool.false_eq_true, ite_false]
          by_cases hlt : i < j
          · rw [ite_eq_left hlt, lower, Nat.add_mul, List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm (xs.length * _)]
            have hup := fits_above i a hxi.1 hxi.2 ((j,b)::ys) bys (by
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hp
              · exact hlt
              · exact Nat.lt_trans hlt (ly p hp))
            have htail := ih xs ((j,b)::ys) (by simp only [List.length_cons] at hn ⊢; omega) sx' sy tx bys
            simpa only [Nat.zero_add] using hup.add htail
          · have hgt : j < i := by omega
            rw [ite_eq_right hlt, upper, Nat.mul_add, show ((j,b) :: ys).length = ys.length + 1 from rfl, Nat.mul_add, Nat.mul_one,
              Nat.add_comm (_ * ys.length)]
            have hdown := fits_below ((i,a)::xs) bx j b hyj.1 hyj.2 (by
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hp
              · exact hgt
              · exact Nat.lt_trans hgt (lx p hp))
            have htail := ih ((i,a)::xs) ys (by simp only [List.length_cons] at hn ⊢; omega) sx sy' bx ty
            have hf := hdown.add htail
            rw [Nat.zero_add] at hf
            exact hf

theorem middle_sound (xs ys : List (Nat × Nat)) (hx : valid xs = true) (hy : valid ys = true) :
    middle (lower xs) (upper ys) = dotSparse xs ys := by
  obtain ⟨lx,sx,bx⟩ := valid_spec hx
  obtain ⟨ly,sy,by'⟩ := valid_spec hy
  exact fits_middle (fits_full xs ys sx sy bx by') (Nat.mul_le_mul lx ly)

private theorem sameCol_sound {n : Nat} {a b : Col n} (h : sameCol a b = true) : a = b := by
  rcases a with ⟨u,v,s,ha⟩
  rcases b with ⟨u',v',s',hb⟩
  simp only [sameCol, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  rfl

/-- The cached checks imply the original entry-by-entry LU row check. -/
theorem checkRow_sound {n i j k l : Nat} {cs : List (Col n)} {rs : RowSpec}
    {xs : List (Nat × Nat)} {ps : List Nat} {rows : List (List (Nat × Nat))}
    {cache : List (Nat × Col n)} (hc : validCache cs ps rows cache = true)
    (h : checkRow i j k l rs xs cache = true) :
    checkLUSparseRowAux i j k l cs rs xs ps rows = true := by
  obtain ⟨hx, hrow⟩ := (Bool.and_eq_true _ _).mp h
  clear h
  induction ps generalizing rows cache with
  | nil =>
    cases rows with
    | nil => rfl
    | cons => simp [validCache] at hc
  | cons p ps ih =>
    cases rows with
    | nil => simp [validCache] at hc
    | cons r rows =>
      cases cache with
      | nil => simp [validCache] at hc
      | cons pair cache =>
        rcases pair with ⟨y,c⟩
        simp only [validCache, Bool.and_eq_true, Nat.beq_eq] at hc
        obtain ⟨⟨⟨hy, rfl⟩, hcol⟩, hrest⟩ := hc
        simp only [rowAux, Bool.and_eq_true] at hrow
        rw [checkLUSparseRowAux, Bool.and_eq_true]
        exact ⟨by simpa only [sameCol_sound hcol, middle_sound xs r hx hy] using hrow.1,
          ih hrest hrow.2⟩


theorem chunk {slow fast : Nat → Bool}
    (h : ∀ i, fast i = true → slow i = true) (start count : Nat)
    (hc : ((List.range count).all fun off => fast (start + off)) = true) :
    ((List.range count).all fun off => slow (start + off)) = true := by
  exact List.all_eq_true.mpr (fun i hi => h _ (List.all_eq_true.mp hc i hi))

end
end Conjectures.Erdos.P931.IntegerLUFast

#print axioms Conjectures.Erdos.P931.IntegerLUFast.checkRow_sound
#print axioms Conjectures.Erdos.P931.IntegerLUFast.chunk
