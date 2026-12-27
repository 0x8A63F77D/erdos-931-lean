module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_1088 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1088 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1088_bind : case4MRow_1088 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1088 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1088_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1088 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1088_ok : checkLimbsB 32 4294967296 1009 1664 1088 0 (spComb 0 case4MRow_1088 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1089 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1089 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1089_bind : case4MRow_1089 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1089 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1089_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1089 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1089_ok : checkLimbsB 32 4294967296 1009 1664 1089 0 (spComb 0 case4MRow_1089 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1090 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1090 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1090_bind : case4MRow_1090 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1090 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1090_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1090 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1090_ok : checkLimbsB 32 4294967296 1009 1664 1090 0 (spComb 0 case4MRow_1090 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1091 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1091 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1091_bind : case4MRow_1091 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1091 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1091_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1091 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1091_ok : checkLimbsB 32 4294967296 1009 1664 1091 0 (spComb 0 case4MRow_1091 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1092 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1092 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1092_bind : case4MRow_1092 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1092 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1092_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1092 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1092_ok : checkLimbsB 32 4294967296 1009 1664 1092 0 (spComb 0 case4MRow_1092 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1093 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1093 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1093_bind : case4MRow_1093 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1093 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1093_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1093 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1093_ok : checkLimbsB 32 4294967296 1009 1664 1093 0 (spComb 0 case4MRow_1093 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1094 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1094 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1094_bind : case4MRow_1094 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1094 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1094_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1094 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1094_ok : checkLimbsB 32 4294967296 1009 1664 1094 0 (spComb 0 case4MRow_1094 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1095 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1095 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1095_bind : case4MRow_1095 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1095 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1095_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1095 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1095_ok : checkLimbsB 32 4294967296 1009 1664 1095 0 (spComb 0 case4MRow_1095 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1096 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1096 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1096_bind : case4MRow_1096 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1096 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1096_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1096 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1096_ok : checkLimbsB 32 4294967296 1009 1664 1096 0 (spComb 0 case4MRow_1096 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1097 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1097 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1097_bind : case4MRow_1097 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1097 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1097_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1097 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1097_ok : checkLimbsB 32 4294967296 1009 1664 1097 0 (spComb 0 case4MRow_1097 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1098 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1098 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1098_bind : case4MRow_1098 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1098 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1098_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1098 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1098_ok : checkLimbsB 32 4294967296 1009 1664 1098 0 (spComb 0 case4MRow_1098 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1099 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1099 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1099_bind : case4MRow_1099 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1099 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1099_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1099 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1099_ok : checkLimbsB 32 4294967296 1009 1664 1099 0 (spComb 0 case4MRow_1099 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1100 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1100 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1100_bind : case4MRow_1100 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1100 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1100_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1100 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1100_ok : checkLimbsB 32 4294967296 1009 1664 1100 0 (spComb 0 case4MRow_1100 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1101 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1101 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1101_bind : case4MRow_1101 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1101 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1101_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1101 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1101_ok : checkLimbsB 32 4294967296 1009 1664 1101 0 (spComb 0 case4MRow_1101 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1102 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1102 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1102_bind : case4MRow_1102 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1102 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1102_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1102 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1102_ok : checkLimbsB 32 4294967296 1009 1664 1102 0 (spComb 0 case4MRow_1102 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1103 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1103 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1103_bind : case4MRow_1103 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1103 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1103_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1103 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1103_ok : checkLimbsB 32 4294967296 1009 1664 1103 0 (spComb 0 case4MRow_1103 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1104 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1104 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1104_bind : case4MRow_1104 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1104 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1104_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1104 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1104_ok : checkLimbsB 32 4294967296 1009 1664 1104 0 (spComb 0 case4MRow_1104 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1105 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1105 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1105_bind : case4MRow_1105 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1105 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1105_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1105 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1105_ok : checkLimbsB 32 4294967296 1009 1664 1105 0 (spComb 0 case4MRow_1105 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1106 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1106 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1106_bind : case4MRow_1106 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1106 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1106_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1106 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1106_ok : checkLimbsB 32 4294967296 1009 1664 1106 0 (spComb 0 case4MRow_1106 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1107 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1107 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1107_bind : case4MRow_1107 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1107 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1107_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1107 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1107_ok : checkLimbsB 32 4294967296 1009 1664 1107 0 (spComb 0 case4MRow_1107 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1108 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1108 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1108_bind : case4MRow_1108 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1108 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1108_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1108 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1108_ok : checkLimbsB 32 4294967296 1009 1664 1108 0 (spComb 0 case4MRow_1108 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1109 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1109 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1109_bind : case4MRow_1109 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1109 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1109_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1109 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1109_ok : checkLimbsB 32 4294967296 1009 1664 1109 0 (spComb 0 case4MRow_1109 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_30 : List (List ℕ) := [
  case4MRow_1088, case4MRow_1089, case4MRow_1090, case4MRow_1091, case4MRow_1092, case4MRow_1093, case4MRow_1094, case4MRow_1095,
  case4MRow_1096, case4MRow_1097, case4MRow_1098, case4MRow_1099, case4MRow_1100, case4MRow_1101, case4MRow_1102, case4MRow_1103,
  case4MRow_1104, case4MRow_1105, case4MRow_1106, case4MRow_1107, case4MRow_1108, case4MRow_1109
]
theorem case4MRows_30_len : case4MRows_30.length = 22 := by simp only [case4MRows_30, List.length_cons, List.length_nil]

theorem case4NBound_c30 (i : ℕ) (h1 : 1088 ≤ i) (h2 : i < 1110) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1099
    (Packed53.rangeSplit 1093
      (Packed53.rangeSplit 1090
        (Packed53.rangeSplit 1089
          (Packed53.rangeOne case4NBound_1088_ok)
          (Packed53.rangeOne case4NBound_1089_ok))
        (Packed53.rangeSplit 1091
          (Packed53.rangeOne case4NBound_1090_ok)
          (Packed53.rangeSplit 1092
            (Packed53.rangeOne case4NBound_1091_ok)
            (Packed53.rangeOne case4NBound_1092_ok))))
      (Packed53.rangeSplit 1096
        (Packed53.rangeSplit 1094
          (Packed53.rangeOne case4NBound_1093_ok)
          (Packed53.rangeSplit 1095
            (Packed53.rangeOne case4NBound_1094_ok)
            (Packed53.rangeOne case4NBound_1095_ok)))
        (Packed53.rangeSplit 1097
          (Packed53.rangeOne case4NBound_1096_ok)
          (Packed53.rangeSplit 1098
            (Packed53.rangeOne case4NBound_1097_ok)
            (Packed53.rangeOne case4NBound_1098_ok)))))
    (Packed53.rangeSplit 1104
      (Packed53.rangeSplit 1101
        (Packed53.rangeSplit 1100
          (Packed53.rangeOne case4NBound_1099_ok)
          (Packed53.rangeOne case4NBound_1100_ok))
        (Packed53.rangeSplit 1102
          (Packed53.rangeOne case4NBound_1101_ok)
          (Packed53.rangeSplit 1103
            (Packed53.rangeOne case4NBound_1102_ok)
            (Packed53.rangeOne case4NBound_1103_ok))))
      (Packed53.rangeSplit 1107
        (Packed53.rangeSplit 1105
          (Packed53.rangeOne case4NBound_1104_ok)
          (Packed53.rangeSplit 1106
            (Packed53.rangeOne case4NBound_1105_ok)
            (Packed53.rangeOne case4NBound_1106_ok)))
        (Packed53.rangeSplit 1108
          (Packed53.rangeOne case4NBound_1107_ok)
          (Packed53.rangeSplit 1109
            (Packed53.rangeOne case4NBound_1108_ok)
            (Packed53.rangeOne case4NBound_1109_ok))))))

theorem case4MRow_bind_c30 (i : ℕ) (h1 : 1088 ≤ i) (h2 : i < 1110) :
    case4MRows_30.getD (i - 1088) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1099
    (Packed53.rangeSplit 1093
      (Packed53.rangeSplit 1090
        (Packed53.rangeSplit 1089
          (Packed53.rangeOne case4MRow_1088_bind)
          (Packed53.rangeOne case4MRow_1089_bind))
        (Packed53.rangeSplit 1091
          (Packed53.rangeOne case4MRow_1090_bind)
          (Packed53.rangeSplit 1092
            (Packed53.rangeOne case4MRow_1091_bind)
            (Packed53.rangeOne case4MRow_1092_bind))))
      (Packed53.rangeSplit 1096
        (Packed53.rangeSplit 1094
          (Packed53.rangeOne case4MRow_1093_bind)
          (Packed53.rangeSplit 1095
            (Packed53.rangeOne case4MRow_1094_bind)
            (Packed53.rangeOne case4MRow_1095_bind)))
        (Packed53.rangeSplit 1097
          (Packed53.rangeOne case4MRow_1096_bind)
          (Packed53.rangeSplit 1098
            (Packed53.rangeOne case4MRow_1097_bind)
            (Packed53.rangeOne case4MRow_1098_bind)))))
    (Packed53.rangeSplit 1104
      (Packed53.rangeSplit 1101
        (Packed53.rangeSplit 1100
          (Packed53.rangeOne case4MRow_1099_bind)
          (Packed53.rangeOne case4MRow_1100_bind))
        (Packed53.rangeSplit 1102
          (Packed53.rangeOne case4MRow_1101_bind)
          (Packed53.rangeSplit 1103
            (Packed53.rangeOne case4MRow_1102_bind)
            (Packed53.rangeOne case4MRow_1103_bind))))
      (Packed53.rangeSplit 1107
        (Packed53.rangeSplit 1105
          (Packed53.rangeOne case4MRow_1104_bind)
          (Packed53.rangeSplit 1106
            (Packed53.rangeOne case4MRow_1105_bind)
            (Packed53.rangeOne case4MRow_1106_bind)))
        (Packed53.rangeSplit 1108
          (Packed53.rangeOne case4MRow_1107_bind)
          (Packed53.rangeSplit 1109
            (Packed53.rangeOne case4MRow_1108_bind)
            (Packed53.rangeOne case4MRow_1109_bind))))))

theorem case4Row_ok_c30 (i : ℕ) (h1 : 1088 ≤ i) (h2 : i < 1110) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_30.getD (i - 1088) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1099
    (Packed53.rangeSplit 1093
      (Packed53.rangeSplit 1090
        (Packed53.rangeSplit 1089
          (Packed53.rangeOne case4Row_1088_ok)
          (Packed53.rangeOne case4Row_1089_ok))
        (Packed53.rangeSplit 1091
          (Packed53.rangeOne case4Row_1090_ok)
          (Packed53.rangeSplit 1092
            (Packed53.rangeOne case4Row_1091_ok)
            (Packed53.rangeOne case4Row_1092_ok))))
      (Packed53.rangeSplit 1096
        (Packed53.rangeSplit 1094
          (Packed53.rangeOne case4Row_1093_ok)
          (Packed53.rangeSplit 1095
            (Packed53.rangeOne case4Row_1094_ok)
            (Packed53.rangeOne case4Row_1095_ok)))
        (Packed53.rangeSplit 1097
          (Packed53.rangeOne case4Row_1096_ok)
          (Packed53.rangeSplit 1098
            (Packed53.rangeOne case4Row_1097_ok)
            (Packed53.rangeOne case4Row_1098_ok)))))
    (Packed53.rangeSplit 1104
      (Packed53.rangeSplit 1101
        (Packed53.rangeSplit 1100
          (Packed53.rangeOne case4Row_1099_ok)
          (Packed53.rangeOne case4Row_1100_ok))
        (Packed53.rangeSplit 1102
          (Packed53.rangeOne case4Row_1101_ok)
          (Packed53.rangeSplit 1103
            (Packed53.rangeOne case4Row_1102_ok)
            (Packed53.rangeOne case4Row_1103_ok))))
      (Packed53.rangeSplit 1107
        (Packed53.rangeSplit 1105
          (Packed53.rangeOne case4Row_1104_ok)
          (Packed53.rangeSplit 1106
            (Packed53.rangeOne case4Row_1105_ok)
            (Packed53.rangeOne case4Row_1106_ok)))
        (Packed53.rangeSplit 1108
          (Packed53.rangeOne case4Row_1107_ok)
          (Packed53.rangeSplit 1109
            (Packed53.rangeOne case4Row_1108_ok)
            (Packed53.rangeOne case4Row_1109_ok))))))

end Conjectures.Erdos.P931
