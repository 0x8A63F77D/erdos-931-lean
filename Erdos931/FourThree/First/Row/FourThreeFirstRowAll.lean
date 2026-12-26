module
public import Mathlib.Data.List.GetD
public import Erdos931.FourThree.First.Row.FourThreeFirstRowChunk1
public import Erdos931.FourThree.First.Row.FourThreeFirstRowChunk2
public import Erdos931.FourThree.First.Row.FourThreeFirstRowChunk3
public import Erdos931.FourThree.First.Row.FourThreeFirstRowChunk4
public import Erdos931.FourThree.First.Row.FourThreeFirstRowChunk5
public import Erdos931.FourThree.First.Row.FourThreeFirstRowChunk6
public import Erdos931.FourThree.First.Row.FourThreeFirstRowChunk7
public import Erdos931.FourThree.First.Row.FourThreeFirstRowChunk8
public import Erdos931.FourThree.First.Row.FourThreeFirstRowChunk9
public import Erdos931.FourThree.First.Row.FourThreeFirstRowChunk10
public import Erdos931.FourThree.First.Row.FourThreeFirstRowChunk11

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstRowSlice202 : firstRowSlice 0 202 = true :=
  firstRangeCheck_join firstRowCheckAt 0 101 101 firstRowSmoke firstRowChunk1

theorem firstRowSlice303 : firstRowSlice 0 303 = true :=
  firstRangeCheck_join firstRowCheckAt 0 202 101 firstRowSlice202 firstRowChunk2

theorem firstRowSlice404 : firstRowSlice 0 404 = true :=
  firstRangeCheck_join firstRowCheckAt 0 303 101 firstRowSlice303 firstRowChunk3

theorem firstRowSlice505 : firstRowSlice 0 505 = true :=
  firstRangeCheck_join firstRowCheckAt 0 404 101 firstRowSlice404 firstRowChunk4

theorem firstRowSlice606 : firstRowSlice 0 606 = true :=
  firstRangeCheck_join firstRowCheckAt 0 505 101 firstRowSlice505 firstRowChunk5

theorem firstRowSlice707 : firstRowSlice 0 707 = true :=
  firstRangeCheck_join firstRowCheckAt 0 606 101 firstRowSlice606 firstRowChunk6

theorem firstRowSlice808 : firstRowSlice 0 808 = true :=
  firstRangeCheck_join firstRowCheckAt 0 707 101 firstRowSlice707 firstRowChunk7

theorem firstRowSlice909 : firstRowSlice 0 909 = true :=
  firstRangeCheck_join firstRowCheckAt 0 808 101 firstRowSlice808 firstRowChunk8

theorem firstRowSlice1010 : firstRowSlice 0 1010 = true :=
  firstRangeCheck_join firstRowCheckAt 0 909 101 firstRowSlice909 firstRowChunk9

theorem firstRowSlice1111 : firstRowSlice 0 1111 = true :=
  firstRangeCheck_join firstRowCheckAt 0 1010 101 firstRowSlice1010 firstRowChunk10

theorem firstRowsAll : firstRowSlice 0 1208 = true :=
  firstRangeCheck_join firstRowCheckAt 0 1111 97 firstRowSlice1111 firstRowChunk11

theorem firstRowChecks_of_mem {p : ℕ × FirstRowKey} (hp : p ∈ firstRowAt) :
    firstRowOk p = true := by
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp hp
  have hi' : i.val < 1208 := by
    rw [← firstRowAtLength]
    exact i.isLt
  have hh := firstRangeCheck_sound firstRowCheckAt 0 1208 firstRowsAll i.val hi'
  have hgetD : firstRowAt.getD i.val (0, firstDefaultKey) = p := by
    rw [List.getD_eq_getElem _ _ i.isLt]
    exact hi
  unfold firstRowCheckAt at hh
  rw [Nat.zero_add] at hh
  rw [hgetD] at hh
  exact hh

end Conjectures.Erdos.P931.FourThree
