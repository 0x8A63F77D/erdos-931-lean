module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_1072 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1072 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1072_bind : case3MRow_1072 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1072 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1072_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1072 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1072_ok : checkLimbsB 32 4294967296 1009 1649 1072 0 (spComb 0 case3MRow_1072 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1073 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1073 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1073_bind : case3MRow_1073 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1073 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1073_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1073 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1073_ok : checkLimbsB 32 4294967296 1009 1649 1073 0 (spComb 0 case3MRow_1073 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1074 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1074 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1074_bind : case3MRow_1074 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1074 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1074_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1074 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1074_ok : checkLimbsB 32 4294967296 1009 1649 1074 0 (spComb 0 case3MRow_1074 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1075 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1075 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1075_bind : case3MRow_1075 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1075 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1075_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1075 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1075_ok : checkLimbsB 32 4294967296 1009 1649 1075 0 (spComb 0 case3MRow_1075 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1076 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1076 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1076_bind : case3MRow_1076 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1076 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1076_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1076 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1076_ok : checkLimbsB 32 4294967296 1009 1649 1076 0 (spComb 0 case3MRow_1076 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1077 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1077 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1077_bind : case3MRow_1077 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1077 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1077_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1077 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1077_ok : checkLimbsB 32 4294967296 1009 1649 1077 0 (spComb 0 case3MRow_1077 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1078 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1078 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1078_bind : case3MRow_1078 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1078 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1078_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1078 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1078_ok : checkLimbsB 32 4294967296 1009 1649 1078 0 (spComb 0 case3MRow_1078 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1079 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1079 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1079_bind : case3MRow_1079 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1079 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1079_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1079 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1079_ok : checkLimbsB 32 4294967296 1009 1649 1079 0 (spComb 0 case3MRow_1079 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1080 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1080 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1080_bind : case3MRow_1080 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1080 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1080_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1080 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1080_ok : checkLimbsB 32 4294967296 1009 1649 1080 0 (spComb 0 case3MRow_1080 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1081 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1081 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1081_bind : case3MRow_1081 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1081 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1081_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1081 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1081_ok : checkLimbsB 32 4294967296 1009 1649 1081 0 (spComb 0 case3MRow_1081 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1082 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1082 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1082_bind : case3MRow_1082 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1082 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1082_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1082 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1082_ok : checkLimbsB 32 4294967296 1009 1649 1082 0 (spComb 0 case3MRow_1082 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1083 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1083 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1083_bind : case3MRow_1083 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1083 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1083_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1083 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1083_ok : checkLimbsB 32 4294967296 1009 1649 1083 0 (spComb 0 case3MRow_1083 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1084 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1084 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1084_bind : case3MRow_1084 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1084 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1084_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1084 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1084_ok : checkLimbsB 32 4294967296 1009 1649 1084 0 (spComb 0 case3MRow_1084 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1085 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1085 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1085_bind : case3MRow_1085 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1085 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1085_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1085 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1085_ok : checkLimbsB 32 4294967296 1009 1649 1085 0 (spComb 0 case3MRow_1085 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1086 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1086 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1086_bind : case3MRow_1086 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1086 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1086_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1086 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1086_ok : checkLimbsB 32 4294967296 1009 1649 1086 0 (spComb 0 case3MRow_1086 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1087 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1087 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1087_bind : case3MRow_1087 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1087 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1087_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1087 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1087_ok : checkLimbsB 32 4294967296 1009 1649 1087 0 (spComb 0 case3MRow_1087 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1088 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1088 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1088_bind : case3MRow_1088 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1088 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1088_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1088 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1088_ok : checkLimbsB 32 4294967296 1009 1649 1088 0 (spComb 0 case3MRow_1088 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1089 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1089 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1089_bind : case3MRow_1089 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1089 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1089_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1089 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1089_ok : checkLimbsB 32 4294967296 1009 1649 1089 0 (spComb 0 case3MRow_1089 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1090 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1090 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1090_bind : case3MRow_1090 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1090 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1090_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1090 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1090_ok : checkLimbsB 32 4294967296 1009 1649 1090 0 (spComb 0 case3MRow_1090 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1091 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1091 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1091_bind : case3MRow_1091 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1091 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1091_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1091 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1091_ok : checkLimbsB 32 4294967296 1009 1649 1091 0 (spComb 0 case3MRow_1091 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1092 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1092 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1092_bind : case3MRow_1092 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1092 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1092_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1092 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1092_ok : checkLimbsB 32 4294967296 1009 1649 1092 0 (spComb 0 case3MRow_1092 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_32 : List (List ℕ) := [
  case3MRow_1072, case3MRow_1073, case3MRow_1074, case3MRow_1075, case3MRow_1076, case3MRow_1077, case3MRow_1078, case3MRow_1079,
  case3MRow_1080, case3MRow_1081, case3MRow_1082, case3MRow_1083, case3MRow_1084, case3MRow_1085, case3MRow_1086, case3MRow_1087,
  case3MRow_1088, case3MRow_1089, case3MRow_1090, case3MRow_1091, case3MRow_1092
]
theorem case3MRows_32_len : case3MRows_32.length = 21 := by simp only [case3MRows_32, List.length_cons, List.length_nil]

theorem case3NBound_c32 (i : ℕ) (h1 : 1072 ≤ i) (h2 : i < 1093) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1082
    (Packed53.rangeSplit 1077
      (Packed53.rangeSplit 1074
        (Packed53.rangeSplit 1073
          (Packed53.rangeOne case3NBound_1072_ok)
          (Packed53.rangeOne case3NBound_1073_ok))
        (Packed53.rangeSplit 1075
          (Packed53.rangeOne case3NBound_1074_ok)
          (Packed53.rangeSplit 1076
            (Packed53.rangeOne case3NBound_1075_ok)
            (Packed53.rangeOne case3NBound_1076_ok))))
      (Packed53.rangeSplit 1079
        (Packed53.rangeSplit 1078
          (Packed53.rangeOne case3NBound_1077_ok)
          (Packed53.rangeOne case3NBound_1078_ok))
        (Packed53.rangeSplit 1080
          (Packed53.rangeOne case3NBound_1079_ok)
          (Packed53.rangeSplit 1081
            (Packed53.rangeOne case3NBound_1080_ok)
            (Packed53.rangeOne case3NBound_1081_ok)))))
    (Packed53.rangeSplit 1087
      (Packed53.rangeSplit 1084
        (Packed53.rangeSplit 1083
          (Packed53.rangeOne case3NBound_1082_ok)
          (Packed53.rangeOne case3NBound_1083_ok))
        (Packed53.rangeSplit 1085
          (Packed53.rangeOne case3NBound_1084_ok)
          (Packed53.rangeSplit 1086
            (Packed53.rangeOne case3NBound_1085_ok)
            (Packed53.rangeOne case3NBound_1086_ok))))
      (Packed53.rangeSplit 1090
        (Packed53.rangeSplit 1088
          (Packed53.rangeOne case3NBound_1087_ok)
          (Packed53.rangeSplit 1089
            (Packed53.rangeOne case3NBound_1088_ok)
            (Packed53.rangeOne case3NBound_1089_ok)))
        (Packed53.rangeSplit 1091
          (Packed53.rangeOne case3NBound_1090_ok)
          (Packed53.rangeSplit 1092
            (Packed53.rangeOne case3NBound_1091_ok)
            (Packed53.rangeOne case3NBound_1092_ok))))))

theorem case3MRow_bind_c32 (i : ℕ) (h1 : 1072 ≤ i) (h2 : i < 1093) :
    case3MRows_32.getD (i - 1072) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1082
    (Packed53.rangeSplit 1077
      (Packed53.rangeSplit 1074
        (Packed53.rangeSplit 1073
          (Packed53.rangeOne case3MRow_1072_bind)
          (Packed53.rangeOne case3MRow_1073_bind))
        (Packed53.rangeSplit 1075
          (Packed53.rangeOne case3MRow_1074_bind)
          (Packed53.rangeSplit 1076
            (Packed53.rangeOne case3MRow_1075_bind)
            (Packed53.rangeOne case3MRow_1076_bind))))
      (Packed53.rangeSplit 1079
        (Packed53.rangeSplit 1078
          (Packed53.rangeOne case3MRow_1077_bind)
          (Packed53.rangeOne case3MRow_1078_bind))
        (Packed53.rangeSplit 1080
          (Packed53.rangeOne case3MRow_1079_bind)
          (Packed53.rangeSplit 1081
            (Packed53.rangeOne case3MRow_1080_bind)
            (Packed53.rangeOne case3MRow_1081_bind)))))
    (Packed53.rangeSplit 1087
      (Packed53.rangeSplit 1084
        (Packed53.rangeSplit 1083
          (Packed53.rangeOne case3MRow_1082_bind)
          (Packed53.rangeOne case3MRow_1083_bind))
        (Packed53.rangeSplit 1085
          (Packed53.rangeOne case3MRow_1084_bind)
          (Packed53.rangeSplit 1086
            (Packed53.rangeOne case3MRow_1085_bind)
            (Packed53.rangeOne case3MRow_1086_bind))))
      (Packed53.rangeSplit 1090
        (Packed53.rangeSplit 1088
          (Packed53.rangeOne case3MRow_1087_bind)
          (Packed53.rangeSplit 1089
            (Packed53.rangeOne case3MRow_1088_bind)
            (Packed53.rangeOne case3MRow_1089_bind)))
        (Packed53.rangeSplit 1091
          (Packed53.rangeOne case3MRow_1090_bind)
          (Packed53.rangeSplit 1092
            (Packed53.rangeOne case3MRow_1091_bind)
            (Packed53.rangeOne case3MRow_1092_bind))))))

theorem case3Row_ok_c32 (i : ℕ) (h1 : 1072 ≤ i) (h2 : i < 1093) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_32.getD (i - 1072) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1082
    (Packed53.rangeSplit 1077
      (Packed53.rangeSplit 1074
        (Packed53.rangeSplit 1073
          (Packed53.rangeOne case3Row_1072_ok)
          (Packed53.rangeOne case3Row_1073_ok))
        (Packed53.rangeSplit 1075
          (Packed53.rangeOne case3Row_1074_ok)
          (Packed53.rangeSplit 1076
            (Packed53.rangeOne case3Row_1075_ok)
            (Packed53.rangeOne case3Row_1076_ok))))
      (Packed53.rangeSplit 1079
        (Packed53.rangeSplit 1078
          (Packed53.rangeOne case3Row_1077_ok)
          (Packed53.rangeOne case3Row_1078_ok))
        (Packed53.rangeSplit 1080
          (Packed53.rangeOne case3Row_1079_ok)
          (Packed53.rangeSplit 1081
            (Packed53.rangeOne case3Row_1080_ok)
            (Packed53.rangeOne case3Row_1081_ok)))))
    (Packed53.rangeSplit 1087
      (Packed53.rangeSplit 1084
        (Packed53.rangeSplit 1083
          (Packed53.rangeOne case3Row_1082_ok)
          (Packed53.rangeOne case3Row_1083_ok))
        (Packed53.rangeSplit 1085
          (Packed53.rangeOne case3Row_1084_ok)
          (Packed53.rangeSplit 1086
            (Packed53.rangeOne case3Row_1085_ok)
            (Packed53.rangeOne case3Row_1086_ok))))
      (Packed53.rangeSplit 1090
        (Packed53.rangeSplit 1088
          (Packed53.rangeOne case3Row_1087_ok)
          (Packed53.rangeSplit 1089
            (Packed53.rangeOne case3Row_1088_ok)
            (Packed53.rangeOne case3Row_1089_ok)))
        (Packed53.rangeSplit 1091
          (Packed53.rangeOne case3Row_1090_ok)
          (Packed53.rangeSplit 1092
            (Packed53.rangeOne case3Row_1091_ok)
            (Packed53.rangeOne case3Row_1092_ok))))))

end Conjectures.Erdos.P931
