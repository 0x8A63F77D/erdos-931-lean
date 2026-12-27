module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_1648 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1648 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1648_bind : case3MRow_1648 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1648 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1648_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1648 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1648_ok : checkLimbsB 32 4294967296 1009 1649 1648 0 (spComb 0 case3MRow_1648 case3NPacked) = true := case3ProductAt case3Segment10 48 (by decide) ⟨2, 11, 9, true, 1, 1, 48, 1, 0⟩ rfl case3Factor0_1648 case3Factor1_118 case3Factor2_320 (by decide +kernel)

def case3MRows_51 : List (List ℕ) := [
  case3MRow_1648
]
theorem case3MRows_51_len : case3MRows_51.length = 1 := by simp only [case3MRows_51, List.length_cons, List.length_nil]

theorem case3NBound_c51 (i : ℕ) (h1 : 1648 ≤ i) (h2 : i < 1649) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeOne case3NBound_1648_ok)

theorem case3MRow_bind_c51 (i : ℕ) (h1 : 1648 ≤ i) (h2 : i < 1649) :
    case3MRows_51.getD (i - 1648) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeOne case3MRow_1648_bind)

theorem case3Row_ok_c51 (i : ℕ) (h1 : 1648 ≤ i) (h2 : i < 1649) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_51.getD (i - 1648) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeOne case3Row_1648_ok)

end Conjectures.Erdos.P931
