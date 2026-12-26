module
public import Mathlib.Data.List.GetD
public import Erdos931.FourThree.Case2.Row.FourThreeCase2RowChunk1
public import Erdos931.FourThree.Case2.Row.FourThreeCase2RowChunk2
public import Erdos931.FourThree.Case2.Row.FourThreeCase2RowChunk3
public import Erdos931.FourThree.Case2.Row.FourThreeCase2RowChunk4
public import Erdos931.FourThree.Case2.Row.FourThreeCase2RowChunk5
public import Erdos931.FourThree.Case2.Row.FourThreeCase2RowChunk6
public import Erdos931.FourThree.Case2.Row.FourThreeCase2RowChunk7
public import Erdos931.FourThree.Case2.Row.FourThreeCase2RowChunk8
public import Erdos931.FourThree.Case2.Row.FourThreeCase2RowChunk9
public import Erdos931.FourThree.Case2.Row.FourThreeCase2RowChunk10
public import Erdos931.FourThree.Case2.Row.FourThreeCase2RowChunk11
public import Erdos931.FourThree.Case2.Row.FourThreeCase2RowChunk12

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2RowSlice202 : case2RowSlice 0 202 = true :=
  case2RangeCheck_join case2RowCheckAt 0 101 101 case2RowSmoke case2RowChunk1

theorem case2RowSlice303 : case2RowSlice 0 303 = true :=
  case2RangeCheck_join case2RowCheckAt 0 202 101 case2RowSlice202 case2RowChunk2

theorem case2RowSlice404 : case2RowSlice 0 404 = true :=
  case2RangeCheck_join case2RowCheckAt 0 303 101 case2RowSlice303 case2RowChunk3

theorem case2RowSlice505 : case2RowSlice 0 505 = true :=
  case2RangeCheck_join case2RowCheckAt 0 404 101 case2RowSlice404 case2RowChunk4

theorem case2RowSlice606 : case2RowSlice 0 606 = true :=
  case2RangeCheck_join case2RowCheckAt 0 505 101 case2RowSlice505 case2RowChunk5

theorem case2RowSlice707 : case2RowSlice 0 707 = true :=
  case2RangeCheck_join case2RowCheckAt 0 606 101 case2RowSlice606 case2RowChunk6

theorem case2RowSlice808 : case2RowSlice 0 808 = true :=
  case2RangeCheck_join case2RowCheckAt 0 707 101 case2RowSlice707 case2RowChunk7

theorem case2RowSlice909 : case2RowSlice 0 909 = true :=
  case2RangeCheck_join case2RowCheckAt 0 808 101 case2RowSlice808 case2RowChunk8

theorem case2RowSlice1010 : case2RowSlice 0 1010 = true :=
  case2RangeCheck_join case2RowCheckAt 0 909 101 case2RowSlice909 case2RowChunk9

theorem case2RowSlice1111 : case2RowSlice 0 1111 = true :=
  case2RangeCheck_join case2RowCheckAt 0 1010 101 case2RowSlice1010 case2RowChunk10

theorem case2RowSlice1212 : case2RowSlice 0 1212 = true :=
  case2RangeCheck_join case2RowCheckAt 0 1111 101 case2RowSlice1111 case2RowChunk11

theorem case2RowsAll : case2RowSlice 0 1226 = true :=
  case2RangeCheck_join case2RowCheckAt 0 1212 14 case2RowSlice1212 case2RowChunk12

theorem case2RowChecks_of_mem {p : ℕ × Case2RowKey} (hp : p ∈ case2RowAt) :
    case2RowOk p = true := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hp
  have hi' : i.val < 1226 := by
    rw [← case2RowAtLength]
    exact i.isLt
  have hh := case2RangeCheck_sound case2RowCheckAt 0 1226 case2RowsAll i.val hi'
  have hgetD : case2RowAt.getD i.val (0, case2DefaultKey) = p := by
    rw [List.getD_eq_getElem _ _ i.isLt]
    exact hi
  unfold case2RowCheckAt at hh
  rw [Nat.zero_add] at hh
  rw [hgetD] at hh
  exact hh

end Conjectures.Erdos.P931.FourThree
