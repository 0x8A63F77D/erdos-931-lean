module
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockChunk0
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockChunk1
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockChunk2
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockChunk3
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockChunk4
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockChunk5
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockChunk6
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockChunk7
public import Erdos931.FourThree.Case2.Block.FourThreeCase2BlockChunk8

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2BlockSlice28 : case2RangeCheck case2BlockOk 0 28 = true :=
  case2RangeCheck_join case2BlockOk 0 14 14 case2BlockChunk0 case2BlockChunk1

theorem case2BlockSlice42 : case2RangeCheck case2BlockOk 0 42 = true :=
  case2RangeCheck_join case2BlockOk 0 28 14 case2BlockSlice28 case2BlockChunk2

theorem case2BlockSlice56 : case2RangeCheck case2BlockOk 0 56 = true :=
  case2RangeCheck_join case2BlockOk 0 42 14 case2BlockSlice42 case2BlockChunk3

theorem case2BlockSlice70 : case2RangeCheck case2BlockOk 0 70 = true :=
  case2RangeCheck_join case2BlockOk 0 56 14 case2BlockSlice56 case2BlockChunk4

theorem case2BlockSlice84 : case2RangeCheck case2BlockOk 0 84 = true :=
  case2RangeCheck_join case2BlockOk 0 70 14 case2BlockSlice70 case2BlockChunk5

theorem case2BlockSlice98 : case2RangeCheck case2BlockOk 0 98 = true :=
  case2RangeCheck_join case2BlockOk 0 84 14 case2BlockSlice84 case2BlockChunk6

theorem case2BlockSlice112 : case2RangeCheck case2BlockOk 0 112 = true :=
  case2RangeCheck_join case2BlockOk 0 98 14 case2BlockSlice98 case2BlockChunk7

theorem case2BlocksAll : case2RangeCheck case2BlockOk 0 126 = true :=
  case2RangeCheck_join case2BlockOk 0 112 14 case2BlockSlice112 case2BlockChunk8

theorem case2BlockOk_of_lt {bi : ℕ} (hbi : bi < 126) : case2BlockOk bi = true :=
  List.all_eq_true.mp (by simpa [case2RangeCheck] using case2BlocksAll) bi
    (List.mem_range.mpr hbi)

theorem case2BlockParam_index (i r m : ℕ) (hi : i = 1 ∨ i = 3) (hr : r < 9) (hm : m < 7) :
    case2BlockParam (case2BlockIndex i r m) = (i, r, m) := by
  rcases hi with rfl | rfl
  · have hmul : r * 7 + m < 63 := by omega
    have hdiv : (r * 7 + m) / 7 = r := by
      rw [show r * 7 + m = 7 * r + m by omega, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hm]
      omega
    have hmod : (r * 7 + m) % 7 = m := by
      rw [show r * 7 + m = 7 * r + m by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
    simp [case2BlockIndex, case2BlockParam, hmul, hdiv, hmod]
  · have hnot : ¬ (63 + r * 7 + m < 63) := by omega
    have hsub : 63 + r * 7 + m - 63 = r * 7 + m := by omega
    have hdiv : (r * 7 + m) / 7 = r := by
      rw [show r * 7 + m = 7 * r + m by omega, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hm]
      omega
    have hmod : (r * 7 + m) % 7 = m := by
      rw [show r * 7 + m = 7 * r + m by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
    simp [case2BlockIndex, case2BlockParam, hnot, hsub, hdiv, hmod]

theorem case2BlockIndex_lt (i r m : ℕ) (hi : i = 1 ∨ i = 3) (hr : r < 9) (hm : m < 7) :
    case2BlockIndex i r m < 126 := by
  rcases hi with rfl | rfl <;> simp [case2BlockIndex] <;> omega

theorem case2BlockLookup_raw (i r m : ℕ) (hi : i = 1 ∨ i = 3) (hr : r < 9) (hm : m < 7) :
    case2LookupBlock case2BlockCache (case2BlockIndex i r m) = case2RawBlock i r m := by
  have h := case2BlockOk_of_lt (case2BlockIndex_lt i r m hi hr hm)
  unfold case2BlockOk at h
  rw [case2BlockParam_index i r m hi hr hm] at h
  exact of_decide_eq_true h

end Conjectures.Erdos.P931.FourThree
