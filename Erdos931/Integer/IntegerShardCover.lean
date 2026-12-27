module
public import Erdos931.Integer.IntegerFastChecks
@[expose] public section

namespace Conjectures.Erdos.P931.IntegerShardCover
open GeneralFirstOrder IntegerFastChecks
noncomputable section
variable {n N R : ℕ}

def entry (k l : ℕ) (a : Need) (m : Col n) : ℤ :=
  let z := ((a.y:ℚ) * (tagZ k a.i : ℚ)) / ((a.x:ℚ) * (tagZ l a.j : ℚ))
  if a.t ≤ m.s then
    bin m.u a.r (labelZ k a.i) * bin m.v a.d (labelZ l a.j) *
      (m.s.choose a.t : ℤ) * z.num^(m.s-a.t) * (z.den:ℤ)^(n-m.s)
  else 0

theorem entry_eq {k l : ℕ} {a : Need} (hi : a.i < k) (hj : a.j < l) (m : Col n) :
    entry k l a m = intEntry k l a m := by
  unfold entry intEntry needCentre centre
  rw [tagZ_eq_labelWeight hi, tagZ_eq_labelWeight hj]

def sameRow (f : Fin N → ℤ) (U : Matrix (Fin R) (Fin N) ℤ) :
    List (Fin R × ℚ) → Bool
  | [] => (List.finRange N).all fun j => decide (f j = 0)
  | [(i,q)] =>
    if q = 1 then (List.finRange N).all fun j => decide (f j = U i j)
    else decide (q = -1) && (List.finRange N).all fun j => decide (f j = -U i j)
  | _ => false

theorem sameRow_sound {f : Fin N → ℤ} {U : Matrix (Fin R) (Fin N) ℤ}
    {xs : List (Fin R × ℚ)} (h : sameRow f U xs = true) (j : Fin N) :
    (f j : ℚ) = combine xs (fun i => (U i j : ℚ)) := by
  cases xs with
  | nil =>
    rw [sameRow] at h
    simp [combine, of_decide_eq_true (List.all_eq_true.mp h j (List.mem_finRange _))]
  | cons x xs =>
    obtain ⟨i,q⟩ := x
    cases xs with
    | cons => simp [sameRow] at h
    | nil =>
      rw [sameRow] at h
      split at h
      · rename_i e
        simp [combine,e, of_decide_eq_true (List.all_eq_true.mp h j (List.mem_finRange _))]
      · rw [Bool.and_eq_true, decide_eq_true_eq] at h
        simp [combine,h.1, of_decide_eq_true (List.all_eq_true.mp h.2 j (List.mem_finRange _))]

def test (k l : ℕ) (cols : Fin N → Col n) (U : Matrix (Fin R) (Fin N) ℤ)
    (comb : Need → List (Fin R × ℚ)) (a : Need) : Bool :=
  decide (a.i < k ∧ a.j < l) && sameRow (fun j => entry k l a (cols j)) U (comb a)

theorem verify {k l : ℕ} {cols : Fin N → Col n} {U : Matrix (Fin R) (Fin N) ℤ}
    {comb : Need → List (Fin R × ℚ)} {xs : List Need}
    (h : xs.all (test k l cols U comb) = true) :
    (xs.all fun a => decide (∀ j : Fin N,
      (intEntry k l a (cols j) : ℚ) = combine (comb a) (fun i => (U i j : ℚ)))) = true := by
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨hb,hr⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h a ha)
  obtain ⟨hi,hj⟩ := of_decide_eq_true hb
  apply decide_eq_true
  intro j
  rw [← entry_eq hi hj]
  exact sameRow_sound hr j

end
end Conjectures.Erdos.P931.IntegerShardCover
#print axioms Conjectures.Erdos.P931.IntegerShardCover.verify
