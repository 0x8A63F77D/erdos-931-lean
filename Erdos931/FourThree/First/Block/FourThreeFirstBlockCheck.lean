module
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockChunk0
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockChunk1
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockChunk2
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockChunk3
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockChunk4
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockChunk5
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockChunk6
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockChunk7
public import Erdos931.FourThree.First.Block.FourThreeFirstBlockChunk8

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstBlockSlice28 : firstRangeCheck firstBlockOk 0 28 = true :=
  firstRangeCheck_join firstBlockOk 0 14 14 firstBlockChunk0 firstBlockChunk1

theorem firstBlockSlice42 : firstRangeCheck firstBlockOk 0 42 = true :=
  firstRangeCheck_join firstBlockOk 0 28 14 firstBlockSlice28 firstBlockChunk2

theorem firstBlockSlice56 : firstRangeCheck firstBlockOk 0 56 = true :=
  firstRangeCheck_join firstBlockOk 0 42 14 firstBlockSlice42 firstBlockChunk3

theorem firstBlockSlice70 : firstRangeCheck firstBlockOk 0 70 = true :=
  firstRangeCheck_join firstBlockOk 0 56 14 firstBlockSlice56 firstBlockChunk4

theorem firstBlockSlice84 : firstRangeCheck firstBlockOk 0 84 = true :=
  firstRangeCheck_join firstBlockOk 0 70 14 firstBlockSlice70 firstBlockChunk5

theorem firstBlockSlice98 : firstRangeCheck firstBlockOk 0 98 = true :=
  firstRangeCheck_join firstBlockOk 0 84 14 firstBlockSlice84 firstBlockChunk6

theorem firstBlockSlice112 : firstRangeCheck firstBlockOk 0 112 = true :=
  firstRangeCheck_join firstBlockOk 0 98 14 firstBlockSlice98 firstBlockChunk7

theorem firstBlocksAll : firstRangeCheck firstBlockOk 0 126 = true :=
  firstRangeCheck_join firstBlockOk 0 112 14 firstBlockSlice112 firstBlockChunk8

theorem firstBlockOk_of_lt {bi : ℕ} (hbi : bi < 126) : firstBlockOk bi = true :=
  List.all_eq_true.mp (by simpa [firstRangeCheck] using firstBlocksAll) bi
    (List.mem_range.mpr hbi)

theorem firstBlockParam_index (i r m : ℕ) (hi : i = 1 ∨ i = 3) (hr : r < 9) (hm : m < 7) :
    firstBlockParam (firstBlockIndex i r m) = (i, r, m) := by
  rcases hi with rfl | rfl
  · have hmul : r * 7 + m < 63 := by omega
    have hdiv : (r * 7 + m) / 7 = r := by
      rw [show r * 7 + m = 7 * r + m by omega, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hm]
      omega
    have hmod : (r * 7 + m) % 7 = m := by
      rw [show r * 7 + m = 7 * r + m by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
    simp [firstBlockIndex, firstBlockParam, hmul, hdiv, hmod]
  · have hnot : ¬ (63 + r * 7 + m < 63) := by omega
    have hsub : 63 + r * 7 + m - 63 = r * 7 + m := by omega
    have hdiv : (r * 7 + m) / 7 = r := by
      rw [show r * 7 + m = 7 * r + m by omega, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hm]
      omega
    have hmod : (r * 7 + m) % 7 = m := by
      rw [show r * 7 + m = 7 * r + m by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
    simp [firstBlockIndex, firstBlockParam, hnot, hsub, hdiv, hmod]

theorem firstBlockIndex_lt (i r m : ℕ) (hi : i = 1 ∨ i = 3) (hr : r < 9) (hm : m < 7) :
    firstBlockIndex i r m < 126 := by
  rcases hi with rfl | rfl <;> simp [firstBlockIndex] <;> omega

theorem firstBlockLookup_raw (i r m : ℕ) (hi : i = 1 ∨ i = 3) (hr : r < 9) (hm : m < 7) :
    firstLookupBlock firstBlockCache (firstBlockIndex i r m) = firstRawBlock i r m := by
  have h := firstBlockOk_of_lt (firstBlockIndex_lt i r m hi hr hm)
  unfold firstBlockOk at h
  rw [firstBlockParam_index i r m hi hr hm] at h
  exact of_decide_eq_true h

end Conjectures.Erdos.P931.FourThree
