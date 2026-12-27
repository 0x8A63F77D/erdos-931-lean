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
end Conjectures.Erdos.P931.FourThree
