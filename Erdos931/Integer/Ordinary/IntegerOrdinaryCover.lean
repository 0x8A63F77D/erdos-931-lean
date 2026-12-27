module
public import Erdos931.Integer.IntegerFastChecks

@[expose] public section

/-! Exact cover certificates for frozen ordinary matrices. Check corresponding
integer entries together by walking the column and row lists in lockstep.
The reflection theorem applies only after checking every representative, every
column parity and every original combination. For signed rows and degree four
check the full list of needs, including zero combinations. -/
namespace Conjectures.Erdos.P931.IntegerOrdinaryCover
open GeneralFirstOrder IntegerHomogeneousRows IntegerFastChecks
noncomputable section

def representative {R : ℕ} (k l : ℕ) (r : Fin R) : Need :=
  ⟨(k - 1) / 2 - r.val / ((l + 1) / 2), (l - 1) / 2 - r.val % ((l + 1) / 2), 1, 1, 0, 0, 0⟩

def lookup {R : ℕ} (k l : ℕ) (hR : 0 < R) (i j : ℕ) : Fin R :=
  let u := (k - 1) / 2 - min i (k - 1 - i)
  let v := (l - 1) / 2 - min j (l - 1 - j)
  ⟨(u * ((l + 1) / 2) + v) % R, Nat.mod_lt _ hR⟩

def fastEntry {n : ℕ} (k l i j : ℕ) (m : Col n) : ℤ :=
  let z := (tagZ k i : ℚ) / (tagZ l j : ℚ)
  labelZ k i ^ m.u * labelZ l j ^ m.v * z.num ^ m.s * (z.den : ℤ) ^ (n - m.s)

theorem intEntry_eq_fastEntry {n k l i j : ℕ} (hi : i < k) (hj : j < l) (m : Col n) :
    intEntry k l ⟨i, j, 1, 1, 0, 0, 0⟩ m = fastEntry k l i j m := by
  unfold intEntry bin fastEntry
  simp only [Nat.zero_le, ite_true, Nat.choose_zero_right, Nat.cast_one, one_mul,
    mul_one, Nat.sub_zero, needCentre_311 hi hj]

def matrixOfRows {R N : ℕ} (rows : List (List ℤ)) : Matrix (Fin R) (Fin N) ℤ :=
  fun i j => (rows.getD i.val []).getD j.val 0

/-- Keep the dimensions checked by matrix notation when reading list literals. -/
def matrix {R N : ℕ} (rows : List (List ℤ))
    (_ : rows.length = R ∧ (rows.all fun row => decide (row.length = N)) = true) :
    Matrix (Fin R) (Fin N) ℤ :=
  matrixOfRows rows

/-- The combinations are the original table in row-major order. -/
def table {R M : ℕ} (xs : List (List (Fin R × ℚ))) (_ : xs.length = M)
    (i : Fin M) : List (Fin R × ℚ) :=
  xs.getD i.val []

def checkRow {n : ℕ} (k l i j : ℕ) (scale : ℤ) : List (Col n) → List ℤ → Bool
  | [], [] => true
  | c :: cs, v :: vs =>
      decide (fastEntry k l i j c = scale * v) && checkRow k l i j scale cs vs
  | _, _ => false

theorem checkRow_sound {n k l i j : ℕ} {scale : ℤ} {cs : List (Col n)} {vs : List ℤ}
    (h : checkRow k l i j scale cs vs = true) (a : ℕ) (ha : a < cs.length) :
    fastEntry k l i j (cs.getD a ⟨0, 0, 0, by simp⟩) = scale * vs.getD a 0 := by
  induction cs generalizing vs a with
  | nil => simp at ha
  | cons c cs ih =>
    cases vs with
    | nil => simp [checkRow] at h
    | cons v vs =>
      simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq] at h
      cases a with
      | zero => simpa using h.1
      | succ a => exact ih h.2 a (by simpa using ha)

theorem checkRow_ofFn {N n k l i j : ℕ} (hi : i < k) (hj : j < l)
    {scale : ℤ} {cols : Fin N → Col n} {vs : List ℤ}
    (h : checkRow k l i j scale (List.ofFn cols) vs = true) (c : Fin N) :
    intEntry k l ⟨i, j, 1, 1, 0, 0, 0⟩ (cols c) = scale * vs.getD c.val 0 := by
  have hc : c.val < (List.ofFn cols).length := by simp
  have hh := checkRow_sound h c.val hc
  rw [List.getD_eq_getElem _ _ hc, List.getElem_ofFn] at hh
  exact (intEntry_eq_fastEntry hi hj (cols c)).trans hh

def checkedRows (R : ℕ) {N : ℕ} (k l : ℕ) (cols : Fin N → Col 3)
    (rows : List (List ℤ)) : Bool :=
  (List.finRange R).all fun i =>
    let r := representative k l i
    decide (r.i < k ∧ r.j < l) &&
    checkRow k l r.i r.j 1 (List.ofFn cols) (rows.getD i.val [])

theorem of_rep {N R : ℕ} (k l : ℕ) (cols : Fin N → Col 3)
    (rows : List (List ℤ)) (comb : Need → List (Fin R × ℚ))
    (hR : 0 < R)
    (hpar : ∀ c : Fin N, ((cols c).u + (k - 1) * (cols c).s) % 2 = 0 ∧
      ((cols c).v + (l - 1) * (cols c).s) % 2 = 0)
    (hrep : checkRepMap k l (representative k l) (lookup k l hR) = true)
    (hU : checkedRows R k l cols rows = true)
    (hc : ((needs k l 3 1 1).all fun a =>
      decide (comb a = [(lookup k l hR a.i a.j, (1 : ℚ))])) = true) :
    homogeneousCoverCheck k l 1 1 cols (matrixOfRows rows) comb = true := by
  have H := homogeneousCoverCheck_of_rep k l cols (representative k l)
    (lookup k l hR) hpar hrep
  have e : (matrixOfRows rows : Matrix (Fin R) (Fin N) ℤ) =
      (fun i j => intEntry k l (representative k l i) (cols j)) := by
    funext i j
    have hu := List.all_eq_true.mp hU i (List.mem_finRange _)
    simp only [Bool.and_eq_true] at hu
    have ⟨hr, hc⟩ := hu
    have ⟨hi, hj⟩ := of_decide_eq_true hr
    simpa only [one_mul, matrixOfRows, representative] using (checkRow_ofFn hi hj hc j).symm
  rw [e]
  unfold homogeneousCoverCheck at H ⊢
  apply List.all_eq_true.mpr
  intro a ha
  have cc := of_decide_eq_true (List.all_eq_true.mp hc a ha)
  dsimp only at cc ⊢
  rw [cc]
  exact List.all_eq_true.mp H a ha

def checkCombination {R n N : ℕ} (k l i j : ℕ) (cols : Fin N → Col n)
    (rows : List (List ℤ)) : List (Fin R × ℚ) → Bool
  | [] => checkRow k l i j 1 (List.ofFn cols) (List.replicate N 0)
  | [(r, q)] =>
      if q = 1 then checkRow k l i j 1 (List.ofFn cols) (rows.getD r.val [])
      else if q = -1 then checkRow k l i j (-1) (List.ofFn cols) (rows.getD r.val [])
      else false
  | _ => false

theorem checkCombination_sound {R n N k l i j : ℕ} (hi : i < k) (hj : j < l)
    {cols : Fin N → Col n} {rows : List (List ℤ)} {xs : List (Fin R × ℚ)}
    (h : checkCombination k l i j cols rows xs = true) (c : Fin N) :
    (intEntry k l ⟨i, j, 1, 1, 0, 0, 0⟩ (cols c) : ℚ) =
      combine xs (fun r => ((matrixOfRows rows : Matrix (Fin R) (Fin N) ℤ) r c : ℚ)) := by
  cases xs with
  | nil =>
    simp only [checkCombination] at h
    rw [checkRow_ofFn hi hj h c]
    have hc : c.val < (List.replicate N (0 : ℤ)).length := by simp
    rw [List.getD_eq_getElem _ _ hc]
    simp [combine]
  | cons x xs =>
    obtain ⟨r, q⟩ := x
    cases xs with
    | cons => simp [checkCombination] at h
    | nil =>
      simp only [checkCombination] at h
      split_ifs at h with hp hn
      · rw [checkRow_ofFn hi hj h c, hp]
        simp [combine, matrixOfRows]
      · rw [checkRow_ofFn hi hj h c, hn]
        simp [combine, matrixOfRows]

theorem direct {R n N : ℕ} (k l A B : ℕ) (cols : Fin N → Col n) (rows : List (List ℤ))
    (comb : Need → List (Fin R × ℚ))
    (h : ((needs k l n A B).all fun a =>
      decide (a.i < k ∧ a.j < l ∧ a.x = 1 ∧ a.y = 1 ∧ a.r = 0 ∧ a.d = 0 ∧ a.t = 0) &&
      checkCombination k l a.i a.j cols rows (comb a)) = true) :
    homogeneousCoverCheck k l A B cols (matrixOfRows rows) comb = true := by
  unfold homogeneousCoverCheck
  apply List.all_eq_true.mpr
  intro a ha
  have hc := List.all_eq_true.mp h a ha
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hi, hj, hx, hy, hr, hd, ht⟩, hc⟩ := hc
  obtain ⟨i, j, x, y, r, d, t⟩ := a
  dsimp only at hx hy hr hd ht
  subst x y r d t
  apply decide_eq_true
  exact checkCombination_sound hi hj hc

end
end Conjectures.Erdos.P931.IntegerOrdinaryCover
