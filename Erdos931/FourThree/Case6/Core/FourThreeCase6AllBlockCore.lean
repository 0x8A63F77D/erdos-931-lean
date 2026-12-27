module
public import Erdos931.FourThree.Case6.Core.FourThreeCase6Q1Core

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case6RangeCheck_one (f : ℕ → Bool) (b : ℕ) (h : f b = true) :
    case6RangeCheck f b 1 = true := by
  change (f b && true) = true
  rw [h]
  rfl

noncomputable def case6BlockCoordinateOK (bi j : ℕ) : Bool :=
  let p := case6BlockParam bi
  decide ((case6LookupBlock case6BlockCache bi).getD j 0 =
    case6GroupBlock p.1 p.2.1 p.2.2 (case6Groups.getD j ⟨0,0,[]⟩))

theorem case6BlockOK_of_coords (bi : ℕ)
    (hlen : (case6LookupBlock case6BlockCache bi).length = 77)
    (h : case6RangeCheck (case6BlockCoordinateOK bi) 0 77 = true) :
    case6BlockOk bi = true := by
  let p := case6BlockParam bi
  change decide (case6LookupBlock case6BlockCache bi =
    case6RawBlock p.1 p.2.1 p.2.2) = true
  apply decide_eq_true
  apply List.ext_getElem
  · simp [case6RawBlock,case6GroupsLength,hlen]
  · intro j hleft hright
    have hj : j < 77 := by simpa only [hlen] using hleft
    have hg : j < case6Groups.length := by simpa only [case6GroupsLength] using hj
    have hc0 := case6RangeCheck_sound (case6BlockCoordinateOK bi) 0 77 h j hj
    have hc : (case6LookupBlock case6BlockCache bi).getD j 0 =
        case6GroupBlock p.1 p.2.1 p.2.2 (case6Groups.getD j ⟨0,0,[]⟩) :=
      of_decide_eq_true (by simpa only [Nat.zero_add,case6BlockCoordinateOK] using hc0)
    have hraw := case6RawBlock_getD_nat p.1 p.2.1 p.2.2 j hg
    rw [List.getD_eq_getElem _ _ hleft] at hc
    rw [List.getD_eq_getElem _ _ hright] at hraw
    exact hc.trans hraw.symm

#print axioms case6BlockOK_of_coords

theorem case6Coordinates_of_block (bi start count : ℕ) (h : case6BlockOk bi = true)
    (bound : start + count ≤ 77) :
    case6RangeCheck (case6BlockCoordinateOK bi) start count = true := by
  let p := case6BlockParam bi
  have eq : case6LookupBlock case6BlockCache bi = case6RawBlock p.1 p.2.1 p.2.2 := of_decide_eq_true h
  apply List.all_eq_true.mpr
  intro j hj
  have lt : start + j < case6Groups.length := by
    rw [case6GroupsLength]
    exact lt_of_lt_of_le (Nat.add_lt_add_left (List.mem_range.mp hj) start) bound
  change decide ((case6LookupBlock case6BlockCache bi).getD (start+j) 0 =
    case6GroupBlock p.1 p.2.1 p.2.2 (case6Groups.getD (start+j) ⟨0,0,[]⟩)) = true
  apply decide_eq_true
  rw [eq]
  exact case6RawBlock_getD_nat p.1 p.2.1 p.2.2 (start+j) lt

#print axioms case6Coordinates_of_block

end Conjectures.Erdos.P931.FourThree
