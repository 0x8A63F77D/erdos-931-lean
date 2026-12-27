module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_1662 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1662 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1662_bind : case4MRow_1662 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1662 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1662_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1662 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1662_ok : checkLimbsB 32 4294967296 1009 1664 1662 0 (spComb 0 case4MRow_1662 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1663 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1663 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1663_bind : case4MRow_1663 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1663 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1663_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1663 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1663_ok : checkLimbsB 32 4294967296 1009 1664 1663 0 (spComb 0 case4MRow_1663 case4NPacked) = true := case4Product (by decide +kernel)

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
