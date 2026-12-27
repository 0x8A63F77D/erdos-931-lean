module
public import Erdos931.FourThree.Case6.Block.FourThreeCase6BlockBase
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

/-! The actual frozen RawBlock uses q=1 in the (0,0) group, not a q=0
shortcut. All equalities below refer to the original block cache definitions. -/

theorem case6TopQ : case6Top.v / 2 = 1 := by decide
theorem case6TopCoeff_pos : 0 < case6TopCoeff := by decide +kernel
theorem case6GroupsLength : case6Groups.length = 77 := by decide
theorem case6BlockRow1Length : case6BlockRow1.length = 77 := by decide

def case6GroupBlock (i r m : ℕ) (g : Case6Group) : ℤ :=
  case6RawContraction i r m g +
    if g.s = 0 ∧ g.t = 0 then
      if r ≤ 16 ∧ 1 ≤ m ∧ 1 ≤ 4 then
        case6TopCoeff * (Nat.choose 16 r : ℤ) * (i : ℤ)^(16-r) * 4^1 *
          (Nat.choose (4-1) (m-1) : ℤ)
      else 0
    else 0


theorem case6RawBlock_getD (i r m : ℕ) (gi : Fin case6Groups.length) :
    (case6RawBlock i r m).getD gi.val 0 = case6GroupBlock i r m (case6Groups.get gi) := by
  have hlen : (case6RawBlock i r m).length = case6Groups.length := by
    simp [case6RawBlock]
  have hlt : gi.val < (case6RawBlock i r m).length := by simp [hlen]
  rw [List.getD_eq_getElem _ _ hlt]
  simp [case6RawBlock, case6GroupBlock, List.get_eq_getElem]


theorem case6RawBlock_getD_nat (i r m j : ℕ) (hj : j < case6Groups.length) :
    (case6RawBlock i r m).getD j 0 =
      case6GroupBlock i r m (case6Groups.getD j ⟨0,0,[]⟩) := by
  have h := case6RawBlock_getD i r m ⟨j,hj⟩
  simpa only [List.get_eq_getElem, List.getD_eq_getElem _ _ hj] using h

/-- Source coordinates with m=0 receive no contribution from this q=1
top term, even when the group's labels agree. -/
theorem case6Q1ZeroGuard (i r : ℕ) (g : Case6Group) :
    case6GroupBlock i r 0 g = case6RawContraction i r 0 g := by
  simp [case6GroupBlock]

/-- The actual positive-q contribution at the first nonzero-m source
block, without normalizing a whole list of big integers. -/
theorem case6Q1TopContribution (g : Case6Group) (hg : g.s=0 ∧ g.t=0) :
    case6GroupBlock 1 0 1 g = case6RawContraction 1 0 1 g + 4*case6TopCoeff := by
  unfold case6GroupBlock
  rw [ite_eq_left hg]
  norm_num
  ring

noncomputable def case6Block1CoordinateOK (j : ℕ) : Bool :=
  decide (case6BlockRow1.getD j 0 =
    case6GroupBlock 1 0 1 (case6Groups.getD j ⟨0,0,[]⟩))

theorem case6Block1Cache : case6LookupBlock case6BlockCache 1 = case6BlockRow1 := by
  rfl

theorem case6Block1Param : case6BlockParam 1 = (1,0,1) := by decide

/-- Independent bounded coordinate checks can be composed into exact
equality with the original frozen RawBlock using list extensionality. -/
theorem case6Block1_of_coordinates
    (h : case6RangeCheck case6Block1CoordinateOK 0 77 = true) :
    case6BlockRow1 = case6RawBlock 1 0 1 := by
  apply List.ext_getElem
  · simp [case6RawBlock, case6GroupsLength, case6BlockRow1Length]
  · intro j hleft hright
    have hj : j < 77 := by simpa only [case6BlockRow1Length] using hleft
    have hg : j < case6Groups.length := by simpa only [case6GroupsLength] using hj
    have hc0 := case6RangeCheck_sound case6Block1CoordinateOK 0 77 h j hj
    have hc : case6BlockRow1.getD j 0 =
        case6GroupBlock 1 0 1 (case6Groups.getD j ⟨0,0,[]⟩) :=
      of_decide_eq_true (by simpa only [Nat.zero_add,case6Block1CoordinateOK] using hc0)
    have hraw := case6RawBlock_getD_nat 1 0 1 j hg
    rw [List.getD_eq_getElem _ _ hleft] at hc
    rw [List.getD_eq_getElem _ _ hright] at hraw
    exact hc.trans hraw.symm

theorem case6Block1OK_of_coordinates
    (h : case6RangeCheck case6Block1CoordinateOK 0 77 = true) :
    case6BlockOk 1 = true := by
  change decide (case6LookupBlock case6BlockCache 1 = case6RawBlock 1 0 1) = true
  exact decide_eq_true (case6Block1Cache.trans (case6Block1_of_coordinates h))

#print axioms case6RawBlock_getD_nat
#print axioms case6TopQ
#print axioms case6TopCoeff_pos
#print axioms case6Q1ZeroGuard
#print axioms case6Q1TopContribution
#print axioms case6Block1_of_coordinates
#print axioms case6Block1OK_of_coordinates

end Conjectures.Erdos.P931.FourThree
