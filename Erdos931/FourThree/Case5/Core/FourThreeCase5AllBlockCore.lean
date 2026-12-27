module
public import Mathlib.Data.List.GetD
public import Erdos931.FourThree.Case5.Block.FourThreeCase5BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case5TopQ : case5Top.v / 2 = 0 := by decide
theorem case5TopCoeff_pos : 0 < case5TopCoeff := by decide +kernel
theorem case5GroupsLength : case5Groups.length = 70 := by decide

def case5GroupBlock (i r m : ℕ) (g : Case5Group) : ℤ :=
  case5RawContraction i r m g +
    if g.s = 6 ∧ g.t = 0 then
      if r ≤ 24 ∧ 0 ≤ m ∧ 0 ≤ 6 then
        case5TopCoeff * (Nat.choose 24 r : ℤ) * (i : ℤ)^(24 - r) * 4^0 *
          (Nat.choose (6 - 0) (m - 0) : ℤ)
      else 0
    else 0

theorem case5RawBlock_getD (i r m : ℕ) (gi : Fin case5Groups.length) :
    (case5RawBlock i r m).getD gi.val 0 = case5GroupBlock i r m (case5Groups.get gi) := by
  have hlen : (case5RawBlock i r m).length = case5Groups.length := by
    simp [case5RawBlock]
  have hlt : gi.val < (case5RawBlock i r m).length := by simp [hlen]
  rw [List.getD_eq_getElem _ _ hlt]
  simp [case5RawBlock, case5GroupBlock, List.get_eq_getElem]

theorem case5RawBlock_getD_nat (i r m j : ℕ) (hj : j < case5Groups.length) :
    (case5RawBlock i r m).getD j 0 =
      case5GroupBlock i r m (case5Groups.getD j ⟨0,0,[]⟩) := by
  have h := case5RawBlock_getD i r m ⟨j, hj⟩
  simpa only [List.get_eq_getElem, List.getD_eq_getElem _ _ hj] using h

theorem case5RangeCheck_one (f : ℕ → Bool) (b : ℕ) (h : f b = true) :
    case5RangeCheck f b 1 = true := by
  change (f b && true) = true
  rw [h]
  rfl

noncomputable def case5BlockCoordinateOK (bi j : ℕ) : Bool :=
  let p := case5BlockParam bi
  decide ((case5LookupBlock case5BlockCache bi).getD j 0 =
    case5GroupBlock p.1 p.2.1 p.2.2 (case5Groups.getD j ⟨0,0,[]⟩))

theorem case5BlockOK_of_coords (bi : ℕ)
    (hlen : (case5LookupBlock case5BlockCache bi).length = 70)
    (h : case5RangeCheck (case5BlockCoordinateOK bi) 0 70 = true) :
    case5BlockOk bi = true := by
  let p := case5BlockParam bi
  change decide (case5LookupBlock case5BlockCache bi =
    case5RawBlock p.1 p.2.1 p.2.2) = true
  apply decide_eq_true
  apply List.ext_getElem
  · simp [case5RawBlock, case5GroupsLength, hlen]
  · intro j hleft hright
    have hj : j < 70 := by simpa only [hlen] using hleft
    have hg : j < case5Groups.length := by simpa only [case5GroupsLength] using hj
    have hc0 := case5RangeCheck_sound (case5BlockCoordinateOK bi) 0 70 h j hj
    have hc : (case5LookupBlock case5BlockCache bi).getD j 0 =
        case5GroupBlock p.1 p.2.1 p.2.2 (case5Groups.getD j ⟨0,0,[]⟩) :=
      of_decide_eq_true (by simpa only [Nat.zero_add, case5BlockCoordinateOK] using hc0)
    have hraw := case5RawBlock_getD_nat p.1 p.2.1 p.2.2 j hg
    rw [List.getD_eq_getElem _ _ hleft] at hc
    rw [List.getD_eq_getElem _ _ hright] at hraw
    exact hc.trans hraw.symm

#print axioms case5BlockOK_of_coords


theorem case5Coordinates_of_block (bi start count : ℕ) (h : case5BlockOk bi = true)
    (bound : start + count ≤ 70) :
    case5RangeCheck (case5BlockCoordinateOK bi) start count = true := by
  let p := case5BlockParam bi
  have eq : case5LookupBlock case5BlockCache bi = case5RawBlock p.1 p.2.1 p.2.2 := of_decide_eq_true h
  apply List.all_eq_true.mpr
  intro j hj
  have lt : start + j < case5Groups.length := by
    rw [case5GroupsLength]
    exact lt_of_lt_of_le (Nat.add_lt_add_left (List.mem_range.mp hj) start) bound
  change decide ((case5LookupBlock case5BlockCache bi).getD (start+j) 0 =
    case5GroupBlock p.1 p.2.1 p.2.2 (case5Groups.getD (start+j) ⟨0,0,[]⟩)) = true
  apply decide_eq_true
  rw [eq]
  exact case5RawBlock_getD_nat p.1 p.2.1 p.2.2 (start+j) lt

#print axioms case5Coordinates_of_block

end Conjectures.Erdos.P931.FourThree
