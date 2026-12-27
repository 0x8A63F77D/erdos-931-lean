module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_1110 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1110 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1110_bind : case4MRow_1110 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1110 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1110_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1110 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1110_ok : checkLimbsB 32 4294967296 1009 1664 1110 0 (spComb 0 case4MRow_1110 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1111 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1111 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1111_bind : case4MRow_1111 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1111 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1111_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1111 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1111_ok : checkLimbsB 32 4294967296 1009 1664 1111 0 (spComb 0 case4MRow_1111 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1112 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1112 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1112_bind : case4MRow_1112 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1112 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1112_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1112 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1112_ok : checkLimbsB 32 4294967296 1009 1664 1112 0 (spComb 0 case4MRow_1112 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1113 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1113 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1113_bind : case4MRow_1113 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1113 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1113_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1113 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1113_ok : checkLimbsB 32 4294967296 1009 1664 1113 0 (spComb 0 case4MRow_1113 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1114 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1114 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1114_bind : case4MRow_1114 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1114 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1114_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1114 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1114_ok : checkLimbsB 32 4294967296 1009 1664 1114 0 (spComb 0 case4MRow_1114 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1115 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1115 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1115_bind : case4MRow_1115 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1115 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1115_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1115 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1115_ok : checkLimbsB 32 4294967296 1009 1664 1115 0 (spComb 0 case4MRow_1115 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1116 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1116 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1116_bind : case4MRow_1116 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1116 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1116_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1116 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1116_ok : checkLimbsB 32 4294967296 1009 1664 1116 0 (spComb 0 case4MRow_1116 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1117 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1117 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1117_bind : case4MRow_1117 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1117 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1117_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1117 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1117_ok : checkLimbsB 32 4294967296 1009 1664 1117 0 (spComb 0 case4MRow_1117 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1118 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1118 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1118_bind : case4MRow_1118 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1118 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1118_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1118 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1118_ok : checkLimbsB 32 4294967296 1009 1664 1118 0 (spComb 0 case4MRow_1118 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1119 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1119 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1119_bind : case4MRow_1119 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1119 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1119_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1119 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1119_ok : checkLimbsB 32 4294967296 1009 1664 1119 0 (spComb 0 case4MRow_1119 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1120 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1120 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1120_bind : case4MRow_1120 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1120 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1120_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1120 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1120_ok : checkLimbsB 32 4294967296 1009 1664 1120 0 (spComb 0 case4MRow_1120 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1121 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1121 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1121_bind : case4MRow_1121 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1121 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1121_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1121 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1121_ok : checkLimbsB 32 4294967296 1009 1664 1121 0 (spComb 0 case4MRow_1121 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1122 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1122 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1122_bind : case4MRow_1122 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1122 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1122_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1122 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1122_ok : checkLimbsB 32 4294967296 1009 1664 1122 0 (spComb 0 case4MRow_1122 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1123 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1123 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1123_bind : case4MRow_1123 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1123 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1123_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1123 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1123_ok : checkLimbsB 32 4294967296 1009 1664 1123 0 (spComb 0 case4MRow_1123 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1124 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1124 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1124_bind : case4MRow_1124 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1124 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1124_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1124 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1124_ok : checkLimbsB 32 4294967296 1009 1664 1124 0 (spComb 0 case4MRow_1124 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1125 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1125 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1125_bind : case4MRow_1125 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1125 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1125_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1125 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1125_ok : checkLimbsB 32 4294967296 1009 1664 1125 0 (spComb 0 case4MRow_1125 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1126 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1126 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1126_bind : case4MRow_1126 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1126 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1126_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1126 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1126_ok : checkLimbsB 32 4294967296 1009 1664 1126 0 (spComb 0 case4MRow_1126 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1127 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1127 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1127_bind : case4MRow_1127 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1127 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1127_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1127 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1127_ok : checkLimbsB 32 4294967296 1009 1664 1127 0 (spComb 0 case4MRow_1127 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1128 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1128 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1128_bind : case4MRow_1128 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1128 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1128_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1128 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1128_ok : checkLimbsB 32 4294967296 1009 1664 1128 0 (spComb 0 case4MRow_1128 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1129 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1129 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1129_bind : case4MRow_1129 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1129 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1129_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1129 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1129_ok : checkLimbsB 32 4294967296 1009 1664 1129 0 (spComb 0 case4MRow_1129 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1130 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1130 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1130_bind : case4MRow_1130 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1130 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1130_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1130 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1130_ok : checkLimbsB 32 4294967296 1009 1664 1130 0 (spComb 0 case4MRow_1130 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_31 : List (List ℕ) := [
  case4MRow_1110, case4MRow_1111, case4MRow_1112, case4MRow_1113, case4MRow_1114, case4MRow_1115, case4MRow_1116, case4MRow_1117,
  case4MRow_1118, case4MRow_1119, case4MRow_1120, case4MRow_1121, case4MRow_1122, case4MRow_1123, case4MRow_1124, case4MRow_1125,
  case4MRow_1126, case4MRow_1127, case4MRow_1128, case4MRow_1129, case4MRow_1130
]
theorem case4MRows_31_len : case4MRows_31.length = 21 := by simp only [case4MRows_31, List.length_cons, List.length_nil]

theorem case4NBound_c31 (i : ℕ) (h1 : 1110 ≤ i) (h2 : i < 1131) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1120
    (Packed53.rangeSplit 1115
      (Packed53.rangeSplit 1112
        (Packed53.rangeSplit 1111
          (Packed53.rangeOne case4NBound_1110_ok)
          (Packed53.rangeOne case4NBound_1111_ok))
        (Packed53.rangeSplit 1113
          (Packed53.rangeOne case4NBound_1112_ok)
          (Packed53.rangeSplit 1114
            (Packed53.rangeOne case4NBound_1113_ok)
            (Packed53.rangeOne case4NBound_1114_ok))))
      (Packed53.rangeSplit 1117
        (Packed53.rangeSplit 1116
          (Packed53.rangeOne case4NBound_1115_ok)
          (Packed53.rangeOne case4NBound_1116_ok))
        (Packed53.rangeSplit 1118
          (Packed53.rangeOne case4NBound_1117_ok)
          (Packed53.rangeSplit 1119
            (Packed53.rangeOne case4NBound_1118_ok)
            (Packed53.rangeOne case4NBound_1119_ok)))))
    (Packed53.rangeSplit 1125
      (Packed53.rangeSplit 1122
        (Packed53.rangeSplit 1121
          (Packed53.rangeOne case4NBound_1120_ok)
          (Packed53.rangeOne case4NBound_1121_ok))
        (Packed53.rangeSplit 1123
          (Packed53.rangeOne case4NBound_1122_ok)
          (Packed53.rangeSplit 1124
            (Packed53.rangeOne case4NBound_1123_ok)
            (Packed53.rangeOne case4NBound_1124_ok))))
      (Packed53.rangeSplit 1128
        (Packed53.rangeSplit 1126
          (Packed53.rangeOne case4NBound_1125_ok)
          (Packed53.rangeSplit 1127
            (Packed53.rangeOne case4NBound_1126_ok)
            (Packed53.rangeOne case4NBound_1127_ok)))
        (Packed53.rangeSplit 1129
          (Packed53.rangeOne case4NBound_1128_ok)
          (Packed53.rangeSplit 1130
            (Packed53.rangeOne case4NBound_1129_ok)
            (Packed53.rangeOne case4NBound_1130_ok))))))

theorem case4MRow_bind_c31 (i : ℕ) (h1 : 1110 ≤ i) (h2 : i < 1131) :
    case4MRows_31.getD (i - 1110) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1120
    (Packed53.rangeSplit 1115
      (Packed53.rangeSplit 1112
        (Packed53.rangeSplit 1111
          (Packed53.rangeOne case4MRow_1110_bind)
          (Packed53.rangeOne case4MRow_1111_bind))
        (Packed53.rangeSplit 1113
          (Packed53.rangeOne case4MRow_1112_bind)
          (Packed53.rangeSplit 1114
            (Packed53.rangeOne case4MRow_1113_bind)
            (Packed53.rangeOne case4MRow_1114_bind))))
      (Packed53.rangeSplit 1117
        (Packed53.rangeSplit 1116
          (Packed53.rangeOne case4MRow_1115_bind)
          (Packed53.rangeOne case4MRow_1116_bind))
        (Packed53.rangeSplit 1118
          (Packed53.rangeOne case4MRow_1117_bind)
          (Packed53.rangeSplit 1119
            (Packed53.rangeOne case4MRow_1118_bind)
            (Packed53.rangeOne case4MRow_1119_bind)))))
    (Packed53.rangeSplit 1125
      (Packed53.rangeSplit 1122
        (Packed53.rangeSplit 1121
          (Packed53.rangeOne case4MRow_1120_bind)
          (Packed53.rangeOne case4MRow_1121_bind))
        (Packed53.rangeSplit 1123
          (Packed53.rangeOne case4MRow_1122_bind)
          (Packed53.rangeSplit 1124
            (Packed53.rangeOne case4MRow_1123_bind)
            (Packed53.rangeOne case4MRow_1124_bind))))
      (Packed53.rangeSplit 1128
        (Packed53.rangeSplit 1126
          (Packed53.rangeOne case4MRow_1125_bind)
          (Packed53.rangeSplit 1127
            (Packed53.rangeOne case4MRow_1126_bind)
            (Packed53.rangeOne case4MRow_1127_bind)))
        (Packed53.rangeSplit 1129
          (Packed53.rangeOne case4MRow_1128_bind)
          (Packed53.rangeSplit 1130
            (Packed53.rangeOne case4MRow_1129_bind)
            (Packed53.rangeOne case4MRow_1130_bind))))))

theorem case4Row_ok_c31 (i : ℕ) (h1 : 1110 ≤ i) (h2 : i < 1131) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_31.getD (i - 1110) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1120
    (Packed53.rangeSplit 1115
      (Packed53.rangeSplit 1112
        (Packed53.rangeSplit 1111
          (Packed53.rangeOne case4Row_1110_ok)
          (Packed53.rangeOne case4Row_1111_ok))
        (Packed53.rangeSplit 1113
          (Packed53.rangeOne case4Row_1112_ok)
          (Packed53.rangeSplit 1114
            (Packed53.rangeOne case4Row_1113_ok)
            (Packed53.rangeOne case4Row_1114_ok))))
      (Packed53.rangeSplit 1117
        (Packed53.rangeSplit 1116
          (Packed53.rangeOne case4Row_1115_ok)
          (Packed53.rangeOne case4Row_1116_ok))
        (Packed53.rangeSplit 1118
          (Packed53.rangeOne case4Row_1117_ok)
          (Packed53.rangeSplit 1119
            (Packed53.rangeOne case4Row_1118_ok)
            (Packed53.rangeOne case4Row_1119_ok)))))
    (Packed53.rangeSplit 1125
      (Packed53.rangeSplit 1122
        (Packed53.rangeSplit 1121
          (Packed53.rangeOne case4Row_1120_ok)
          (Packed53.rangeOne case4Row_1121_ok))
        (Packed53.rangeSplit 1123
          (Packed53.rangeOne case4Row_1122_ok)
          (Packed53.rangeSplit 1124
            (Packed53.rangeOne case4Row_1123_ok)
            (Packed53.rangeOne case4Row_1124_ok))))
      (Packed53.rangeSplit 1128
        (Packed53.rangeSplit 1126
          (Packed53.rangeOne case4Row_1125_ok)
          (Packed53.rangeSplit 1127
            (Packed53.rangeOne case4Row_1126_ok)
            (Packed53.rangeOne case4Row_1127_ok)))
        (Packed53.rangeSplit 1129
          (Packed53.rangeOne case4Row_1128_ok)
          (Packed53.rangeSplit 1130
            (Packed53.rangeOne case4Row_1129_ok)
            (Packed53.rangeOne case4Row_1130_ok))))))

end Conjectures.Erdos.P931
