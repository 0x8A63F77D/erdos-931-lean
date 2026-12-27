module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931
set_option maxHeartbeats 2000000 in
theorem case4ProductBatch1662 : ((Packed53.product 1664 1662 (case4Dot0 0xd499b21fe8dc6e7c310b389cb958e2dc1003f51a3d5173f031fbcf62fc9956293a9ecda919988da831f37f486ca69110a935f7c97df135687e0dfcc4a27d32382f0b0010000000000000000000000000 0xf03c03c0f00f03c03c0f4010010040040100100400401 0xcc0314f5882185d8def69f4beab99644c696e32062bbb0b3096b9f90a644ec87d53daad686000400)) && (Packed53.product 1664 1663 (case4Dot0 0xf498a4f64aaafe28b945455cbb487ccd08df55ab89940047e97df35a5b7421f6e4ba8dbbe4e41cd4be2e53070a070bfc6b6e3830737de38267fec7b0518593bc30004000000000000000000000000000 0xf03c03c0f00f03c03c0f4010010040040100100400401 0xea9e2f46a003acb1e1fb712568bd7150d182b97e0cbc8d74514f5968adc5907e82f44398d1e0c001))) = true := by decide +kernel

def case4MRow_1662 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1662 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1662_bind : case4MRow_1662 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1662 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1662_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1662 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1662_ok : checkLimbsB 32 4294967296 1009 1664 1662 0 (spComb 0 case4MRow_1662 case4NPacked) = true := case4ProductAt case4Segment10 62 (by decide) ⟨2, 10, 8, true, 1, 1, 48, 1, 1⟩ rfl case4Factor0_1659 case4Factor1_142 case4Factor2_546 (case4BatchSplit case4ProductBatch1662).1

def case4MRow_1663 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1663 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1663_bind : case4MRow_1663 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1663 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1663_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1663 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1663_ok : checkLimbsB 32 4294967296 1009 1664 1663 0 (spComb 0 case4MRow_1663 case4NPacked) = true := case4ProductAt case4Segment10 63 (by decide) ⟨2, 11, 8, true, 1, 1, 48, 1, 0⟩ rfl case4Factor0_1663 case4Factor1_142 case4Factor2_402 (case4BatchSplit case4ProductBatch1662).2

def case4MRows_48 : List (List ℕ) := [
  case4MRow_1662, case4MRow_1663
]
theorem case4MRows_48_len : case4MRows_48.length = 2 := by simp only [case4MRows_48, List.length_cons, List.length_nil]

theorem case4NBound_c48 (i : ℕ) (h1 : 1662 ≤ i) (h2 : i < 1664) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1663
    (Packed53.rangeOne case4NBound_1662_ok)
    (Packed53.rangeOne case4NBound_1663_ok))

theorem case4MRow_bind_c48 (i : ℕ) (h1 : 1662 ≤ i) (h2 : i < 1664) :
    case4MRows_48.getD (i - 1662) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1663
    (Packed53.rangeOne case4MRow_1662_bind)
    (Packed53.rangeOne case4MRow_1663_bind))

theorem case4Row_ok_c48 (i : ℕ) (h1 : 1662 ≤ i) (h2 : i < 1664) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_48.getD (i - 1662) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1663
    (Packed53.rangeOne case4Row_1662_ok)
    (Packed53.rangeOne case4Row_1663_ok))

end Conjectures.Erdos.P931
