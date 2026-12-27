module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_1051 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1051 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1051_bind : case3MRow_1051 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1051 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1051_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1051 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1051_ok : checkLimbsB 32 4294967296 1009 1649 1051 0 (spComb 0 case3MRow_1051 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1052 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1052 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1052_bind : case3MRow_1052 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1052 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1052_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1052 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1052_ok : checkLimbsB 32 4294967296 1009 1649 1052 0 (spComb 0 case3MRow_1052 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1053 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1053 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1053_bind : case3MRow_1053 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1053 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1053_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1053 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1053_ok : checkLimbsB 32 4294967296 1009 1649 1053 0 (spComb 0 case3MRow_1053 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1054 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1054 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1054_bind : case3MRow_1054 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1054 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1054_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1054 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1054_ok : checkLimbsB 32 4294967296 1009 1649 1054 0 (spComb 0 case3MRow_1054 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1055 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1055 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1055_bind : case3MRow_1055 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1055 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1055_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1055 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1055_ok : checkLimbsB 32 4294967296 1009 1649 1055 0 (spComb 0 case3MRow_1055 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1056 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1056 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1056_bind : case3MRow_1056 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1056 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1056_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1056 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1056_ok : checkLimbsB 32 4294967296 1009 1649 1056 0 (spComb 0 case3MRow_1056 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1057 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1057 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1057_bind : case3MRow_1057 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1057 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1057_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1057 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1057_ok : checkLimbsB 32 4294967296 1009 1649 1057 0 (spComb 0 case3MRow_1057 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1058 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1058 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1058_bind : case3MRow_1058 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1058 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1058_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1058 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1058_ok : checkLimbsB 32 4294967296 1009 1649 1058 0 (spComb 0 case3MRow_1058 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1059 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1059 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1059_bind : case3MRow_1059 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1059 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1059_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1059 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1059_ok : checkLimbsB 32 4294967296 1009 1649 1059 0 (spComb 0 case3MRow_1059 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1060 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1060 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1060_bind : case3MRow_1060 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1060 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1060_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1060 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1060_ok : checkLimbsB 32 4294967296 1009 1649 1060 0 (spComb 0 case3MRow_1060 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1061 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1061 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1061_bind : case3MRow_1061 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1061 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1061_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1061 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1061_ok : checkLimbsB 32 4294967296 1009 1649 1061 0 (spComb 0 case3MRow_1061 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1062 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1062 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1062_bind : case3MRow_1062 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1062 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1062_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1062 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1062_ok : checkLimbsB 32 4294967296 1009 1649 1062 0 (spComb 0 case3MRow_1062 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1063 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1063 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1063_bind : case3MRow_1063 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1063 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1063_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1063 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1063_ok : checkLimbsB 32 4294967296 1009 1649 1063 0 (spComb 0 case3MRow_1063 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1064 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1064 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1064_bind : case3MRow_1064 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1064 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1064_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1064 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1064_ok : checkLimbsB 32 4294967296 1009 1649 1064 0 (spComb 0 case3MRow_1064 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1065 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1065 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1065_bind : case3MRow_1065 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1065 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1065_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1065 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1065_ok : checkLimbsB 32 4294967296 1009 1649 1065 0 (spComb 0 case3MRow_1065 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1066 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1066 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1066_bind : case3MRow_1066 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1066 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1066_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1066 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1066_ok : checkLimbsB 32 4294967296 1009 1649 1066 0 (spComb 0 case3MRow_1066 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1067 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1067 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1067_bind : case3MRow_1067 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1067 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1067_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1067 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1067_ok : checkLimbsB 32 4294967296 1009 1649 1067 0 (spComb 0 case3MRow_1067 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1068 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1068 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1068_bind : case3MRow_1068 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1068 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1068_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1068 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1068_ok : checkLimbsB 32 4294967296 1009 1649 1068 0 (spComb 0 case3MRow_1068 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1069 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1069 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1069_bind : case3MRow_1069 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1069 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1069_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1069 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1069_ok : checkLimbsB 32 4294967296 1009 1649 1069 0 (spComb 0 case3MRow_1069 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1070 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1070 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1070_bind : case3MRow_1070 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1070 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1070_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1070 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1070_ok : checkLimbsB 32 4294967296 1009 1649 1070 0 (spComb 0 case3MRow_1070 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1071 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1071 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1071_bind : case3MRow_1071 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1071 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1071_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1071 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1071_ok : checkLimbsB 32 4294967296 1009 1649 1071 0 (spComb 0 case3MRow_1071 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_31 : List (List ℕ) := [
  case3MRow_1051, case3MRow_1052, case3MRow_1053, case3MRow_1054, case3MRow_1055, case3MRow_1056, case3MRow_1057, case3MRow_1058,
  case3MRow_1059, case3MRow_1060, case3MRow_1061, case3MRow_1062, case3MRow_1063, case3MRow_1064, case3MRow_1065, case3MRow_1066,
  case3MRow_1067, case3MRow_1068, case3MRow_1069, case3MRow_1070, case3MRow_1071
]
theorem case3MRows_31_len : case3MRows_31.length = 21 := by simp only [case3MRows_31, List.length_cons, List.length_nil]

theorem case3NBound_c31 (i : ℕ) (h1 : 1051 ≤ i) (h2 : i < 1072) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1061
    (Packed53.rangeSplit 1056
      (Packed53.rangeSplit 1053
        (Packed53.rangeSplit 1052
          (Packed53.rangeOne case3NBound_1051_ok)
          (Packed53.rangeOne case3NBound_1052_ok))
        (Packed53.rangeSplit 1054
          (Packed53.rangeOne case3NBound_1053_ok)
          (Packed53.rangeSplit 1055
            (Packed53.rangeOne case3NBound_1054_ok)
            (Packed53.rangeOne case3NBound_1055_ok))))
      (Packed53.rangeSplit 1058
        (Packed53.rangeSplit 1057
          (Packed53.rangeOne case3NBound_1056_ok)
          (Packed53.rangeOne case3NBound_1057_ok))
        (Packed53.rangeSplit 1059
          (Packed53.rangeOne case3NBound_1058_ok)
          (Packed53.rangeSplit 1060
            (Packed53.rangeOne case3NBound_1059_ok)
            (Packed53.rangeOne case3NBound_1060_ok)))))
    (Packed53.rangeSplit 1066
      (Packed53.rangeSplit 1063
        (Packed53.rangeSplit 1062
          (Packed53.rangeOne case3NBound_1061_ok)
          (Packed53.rangeOne case3NBound_1062_ok))
        (Packed53.rangeSplit 1064
          (Packed53.rangeOne case3NBound_1063_ok)
          (Packed53.rangeSplit 1065
            (Packed53.rangeOne case3NBound_1064_ok)
            (Packed53.rangeOne case3NBound_1065_ok))))
      (Packed53.rangeSplit 1069
        (Packed53.rangeSplit 1067
          (Packed53.rangeOne case3NBound_1066_ok)
          (Packed53.rangeSplit 1068
            (Packed53.rangeOne case3NBound_1067_ok)
            (Packed53.rangeOne case3NBound_1068_ok)))
        (Packed53.rangeSplit 1070
          (Packed53.rangeOne case3NBound_1069_ok)
          (Packed53.rangeSplit 1071
            (Packed53.rangeOne case3NBound_1070_ok)
            (Packed53.rangeOne case3NBound_1071_ok))))))

theorem case3MRow_bind_c31 (i : ℕ) (h1 : 1051 ≤ i) (h2 : i < 1072) :
    case3MRows_31.getD (i - 1051) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1061
    (Packed53.rangeSplit 1056
      (Packed53.rangeSplit 1053
        (Packed53.rangeSplit 1052
          (Packed53.rangeOne case3MRow_1051_bind)
          (Packed53.rangeOne case3MRow_1052_bind))
        (Packed53.rangeSplit 1054
          (Packed53.rangeOne case3MRow_1053_bind)
          (Packed53.rangeSplit 1055
            (Packed53.rangeOne case3MRow_1054_bind)
            (Packed53.rangeOne case3MRow_1055_bind))))
      (Packed53.rangeSplit 1058
        (Packed53.rangeSplit 1057
          (Packed53.rangeOne case3MRow_1056_bind)
          (Packed53.rangeOne case3MRow_1057_bind))
        (Packed53.rangeSplit 1059
          (Packed53.rangeOne case3MRow_1058_bind)
          (Packed53.rangeSplit 1060
            (Packed53.rangeOne case3MRow_1059_bind)
            (Packed53.rangeOne case3MRow_1060_bind)))))
    (Packed53.rangeSplit 1066
      (Packed53.rangeSplit 1063
        (Packed53.rangeSplit 1062
          (Packed53.rangeOne case3MRow_1061_bind)
          (Packed53.rangeOne case3MRow_1062_bind))
        (Packed53.rangeSplit 1064
          (Packed53.rangeOne case3MRow_1063_bind)
          (Packed53.rangeSplit 1065
            (Packed53.rangeOne case3MRow_1064_bind)
            (Packed53.rangeOne case3MRow_1065_bind))))
      (Packed53.rangeSplit 1069
        (Packed53.rangeSplit 1067
          (Packed53.rangeOne case3MRow_1066_bind)
          (Packed53.rangeSplit 1068
            (Packed53.rangeOne case3MRow_1067_bind)
            (Packed53.rangeOne case3MRow_1068_bind)))
        (Packed53.rangeSplit 1070
          (Packed53.rangeOne case3MRow_1069_bind)
          (Packed53.rangeSplit 1071
            (Packed53.rangeOne case3MRow_1070_bind)
            (Packed53.rangeOne case3MRow_1071_bind))))))

theorem case3Row_ok_c31 (i : ℕ) (h1 : 1051 ≤ i) (h2 : i < 1072) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_31.getD (i - 1051) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1061
    (Packed53.rangeSplit 1056
      (Packed53.rangeSplit 1053
        (Packed53.rangeSplit 1052
          (Packed53.rangeOne case3Row_1051_ok)
          (Packed53.rangeOne case3Row_1052_ok))
        (Packed53.rangeSplit 1054
          (Packed53.rangeOne case3Row_1053_ok)
          (Packed53.rangeSplit 1055
            (Packed53.rangeOne case3Row_1054_ok)
            (Packed53.rangeOne case3Row_1055_ok))))
      (Packed53.rangeSplit 1058
        (Packed53.rangeSplit 1057
          (Packed53.rangeOne case3Row_1056_ok)
          (Packed53.rangeOne case3Row_1057_ok))
        (Packed53.rangeSplit 1059
          (Packed53.rangeOne case3Row_1058_ok)
          (Packed53.rangeSplit 1060
            (Packed53.rangeOne case3Row_1059_ok)
            (Packed53.rangeOne case3Row_1060_ok)))))
    (Packed53.rangeSplit 1066
      (Packed53.rangeSplit 1063
        (Packed53.rangeSplit 1062
          (Packed53.rangeOne case3Row_1061_ok)
          (Packed53.rangeOne case3Row_1062_ok))
        (Packed53.rangeSplit 1064
          (Packed53.rangeOne case3Row_1063_ok)
          (Packed53.rangeSplit 1065
            (Packed53.rangeOne case3Row_1064_ok)
            (Packed53.rangeOne case3Row_1065_ok))))
      (Packed53.rangeSplit 1069
        (Packed53.rangeSplit 1067
          (Packed53.rangeOne case3Row_1066_ok)
          (Packed53.rangeSplit 1068
            (Packed53.rangeOne case3Row_1067_ok)
            (Packed53.rangeOne case3Row_1068_ok)))
        (Packed53.rangeSplit 1070
          (Packed53.rangeOne case3Row_1069_ok)
          (Packed53.rangeSplit 1071
            (Packed53.rangeOne case3Row_1070_ok)
            (Packed53.rangeOne case3Row_1071_ok))))))

end Conjectures.Erdos.P931
