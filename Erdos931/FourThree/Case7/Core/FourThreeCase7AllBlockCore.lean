module
public import Mathlib.Data.List.GetD
public import Erdos931.FourThree.Case7.Block.FourThreeCase7BlockBase

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree


theorem case7TopQ : case7Top.v / 2 = 0 := by decide
theorem case7TopCoeff_pos : 0 < case7TopCoeff := by decide +kernel
theorem case7GroupsLength : case7Groups.length = 92 := by decide

def case7GroupBlock (i r m : ℕ) (g : Case7Group) : ℤ :=
  case7RawContraction i r m g +
    if g.s = 6 ∧ g.t = 0 then
      if r ≤ 24 ∧ 0 ≤ m ∧ 0 ≤ 5 then
        case7TopCoeff * (Nat.choose 24 r : ℤ) * (i : ℤ)^(24 - r) * 4^0 *
          (Nat.choose (5 - 0) (m - 0) : ℤ)
      else 0
    else 0

theorem case7RawBlock_getD (i r m : ℕ) (gi : Fin case7Groups.length) :
    (case7RawBlock i r m).getD gi.val 0 = case7GroupBlock i r m (case7Groups.get gi) := by
  have hlen : (case7RawBlock i r m).length = case7Groups.length := by
    simp [case7RawBlock]
  have hlt : gi.val < (case7RawBlock i r m).length := by simp [hlen]
  rw [List.getD_eq_getElem _ _ hlt]
  simp [case7RawBlock, case7GroupBlock, List.get_eq_getElem]

theorem case7RawBlock_getD_nat (i r m j : ℕ) (hj : j < case7Groups.length) :
    (case7RawBlock i r m).getD j 0 =
      case7GroupBlock i r m (case7Groups.getD j ⟨0,0,[]⟩) := by
  have h := case7RawBlock_getD i r m ⟨j, hj⟩
  simpa only [List.get_eq_getElem, List.getD_eq_getElem _ _ hj] using h

theorem case7RangeCheck_one (f : ℕ → Bool) (b : ℕ) (h : f b = true) :
    case7RangeCheck f b 1 = true := by
  change (f b && true) = true
  rw [h]
  rfl

noncomputable def case7BlockCoordinateOK (bi j : ℕ) : Bool :=
  let p := case7BlockParam bi
  decide ((case7LookupBlock case7BlockCache bi).getD j 0 =
    case7GroupBlock p.1 p.2.1 p.2.2 (case7Groups.getD j ⟨0,0,[]⟩))

theorem case7BlockOK_of_coords (bi : ℕ)
    (hlen : (case7LookupBlock case7BlockCache bi).length = 92)
    (h : case7RangeCheck (case7BlockCoordinateOK bi) 0 92 = true) :
    case7BlockOk bi = true := by
  let p := case7BlockParam bi
  change decide (case7LookupBlock case7BlockCache bi =
    case7RawBlock p.1 p.2.1 p.2.2) = true
  apply decide_eq_true
  apply List.ext_getElem
  · simp [case7RawBlock, case7GroupsLength, hlen]
  · intro j hleft hright
    have hj : j < 92 := by simpa only [hlen] using hleft
    have hg : j < case7Groups.length := by simpa only [case7GroupsLength] using hj
    have hc0 := case7RangeCheck_sound (case7BlockCoordinateOK bi) 0 92 h j hj
    have hc : (case7LookupBlock case7BlockCache bi).getD j 0 =
        case7GroupBlock p.1 p.2.1 p.2.2 (case7Groups.getD j ⟨0,0,[]⟩) :=
      of_decide_eq_true (by simpa only [Nat.zero_add, case7BlockCoordinateOK] using hc0)
    have hraw := case7RawBlock_getD_nat p.1 p.2.1 p.2.2 j hg
    rw [List.getD_eq_getElem _ _ hleft] at hc
    rw [List.getD_eq_getElem _ _ hright] at hraw
    exact hc.trans hraw.symm

#print axioms case7BlockOK_of_coords


theorem case7Coordinates_of_block (bi start count : ℕ) (h : case7BlockOk bi = true)
    (bound : start + count ≤ 92) :
    case7RangeCheck (case7BlockCoordinateOK bi) start count = true := by
  let p := case7BlockParam bi
  have eq : case7LookupBlock case7BlockCache bi = case7RawBlock p.1 p.2.1 p.2.2 := of_decide_eq_true h
  apply List.all_eq_true.mpr
  intro j hj
  have lt : start + j < case7Groups.length := by
    rw [case7GroupsLength]
    exact lt_of_lt_of_le (Nat.add_lt_add_left (List.mem_range.mp hj) start) bound
  change decide ((case7LookupBlock case7BlockCache bi).getD (start+j) 0 =
    case7GroupBlock p.1 p.2.1 p.2.2 (case7Groups.getD (start+j) ⟨0,0,[]⟩)) = true
  apply decide_eq_true
  rw [eq]
  exact case7RawBlock_getD_nat p.1 p.2.1 p.2.2 (start+j) lt

#print axioms case7Coordinates_of_block

end Conjectures.Erdos.P931.FourThree
