module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_1034 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1034 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1034_bind : case7MRow_1034 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1034 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1034_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1034 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1034_ok : checkLimbsB 32 4294967296 1009 1601 1034 0 (spComb 0 case7MRow_1034 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1035 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1035 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1035_bind : case7MRow_1035 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1035 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1035_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1035 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1035_ok : checkLimbsB 32 4294967296 1009 1601 1035 0 (spComb 0 case7MRow_1035 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1036 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1036 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1036_bind : case7MRow_1036 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1036 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1036_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1036 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1036_ok : checkLimbsB 32 4294967296 1009 1601 1036 0 (spComb 0 case7MRow_1036 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1037 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1037 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1037_bind : case7MRow_1037 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1037 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1037_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1037 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1037_ok : checkLimbsB 32 4294967296 1009 1601 1037 0 (spComb 0 case7MRow_1037 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1038 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1038 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1038_bind : case7MRow_1038 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1038 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1038_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1038 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1038_ok : checkLimbsB 32 4294967296 1009 1601 1038 0 (spComb 0 case7MRow_1038 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1039 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1039 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1039_bind : case7MRow_1039 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1039 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1039_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1039 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1039_ok : checkLimbsB 32 4294967296 1009 1601 1039 0 (spComb 0 case7MRow_1039 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1040 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1040 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1040_bind : case7MRow_1040 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1040 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1040_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1040 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1040_ok : checkLimbsB 32 4294967296 1009 1601 1040 0 (spComb 0 case7MRow_1040 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1041 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1041 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1041_bind : case7MRow_1041 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1041 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1041_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1041 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1041_ok : checkLimbsB 32 4294967296 1009 1601 1041 0 (spComb 0 case7MRow_1041 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1042 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1042 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1042_bind : case7MRow_1042 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1042 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1042_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1042 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1042_ok : checkLimbsB 32 4294967296 1009 1601 1042 0 (spComb 0 case7MRow_1042 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1043 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1043 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1043_bind : case7MRow_1043 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1043 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1043_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1043 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1043_ok : checkLimbsB 32 4294967296 1009 1601 1043 0 (spComb 0 case7MRow_1043 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1044 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1044 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1044_bind : case7MRow_1044 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1044 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1044_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1044 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1044_ok : checkLimbsB 32 4294967296 1009 1601 1044 0 (spComb 0 case7MRow_1044 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1045 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1045 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1045_bind : case7MRow_1045 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1045 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1045_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1045 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1045_ok : checkLimbsB 32 4294967296 1009 1601 1045 0 (spComb 0 case7MRow_1045 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1046 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1046 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1046_bind : case7MRow_1046 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1046 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1046_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1046 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1046_ok : checkLimbsB 32 4294967296 1009 1601 1046 0 (spComb 0 case7MRow_1046 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1047 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1047 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1047_bind : case7MRow_1047 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1047 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1047_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1047 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1047_ok : checkLimbsB 32 4294967296 1009 1601 1047 0 (spComb 0 case7MRow_1047 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1048 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1048 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1048_bind : case7MRow_1048 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1048 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1048_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1048 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1048_ok : checkLimbsB 32 4294967296 1009 1601 1048 0 (spComb 0 case7MRow_1048 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1049 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1049 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1049_bind : case7MRow_1049 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1049 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1049_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1049 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1049_ok : checkLimbsB 32 4294967296 1009 1601 1049 0 (spComb 0 case7MRow_1049 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1050 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1050 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1050_bind : case7MRow_1050 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1050 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1050_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1050 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1050_ok : checkLimbsB 32 4294967296 1009 1601 1050 0 (spComb 0 case7MRow_1050 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1051 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1051 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1051_bind : case7MRow_1051 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1051 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1051_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1051 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1051_ok : checkLimbsB 32 4294967296 1009 1601 1051 0 (spComb 0 case7MRow_1051 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1052 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1052 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1052_bind : case7MRow_1052 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1052 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1052_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1052 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1052_ok : checkLimbsB 32 4294967296 1009 1601 1052 0 (spComb 0 case7MRow_1052 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1053 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1053 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1053_bind : case7MRow_1053 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1053 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1053_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1053 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1053_ok : checkLimbsB 32 4294967296 1009 1601 1053 0 (spComb 0 case7MRow_1053 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1054 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1054 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1054_bind : case7MRow_1054 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1054 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1054_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1054 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1054_ok : checkLimbsB 32 4294967296 1009 1601 1054 0 (spComb 0 case7MRow_1054 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_29 : List (List ℕ) := [
  case7MRow_1034, case7MRow_1035, case7MRow_1036, case7MRow_1037, case7MRow_1038, case7MRow_1039, case7MRow_1040, case7MRow_1041,
  case7MRow_1042, case7MRow_1043, case7MRow_1044, case7MRow_1045, case7MRow_1046, case7MRow_1047, case7MRow_1048, case7MRow_1049,
  case7MRow_1050, case7MRow_1051, case7MRow_1052, case7MRow_1053, case7MRow_1054
]
theorem case7MRows_29_len : case7MRows_29.length = 21 := by simp only [case7MRows_29, List.length_cons, List.length_nil]

theorem case7NBound_c29 (i : ℕ) (h1 : 1034 ≤ i) (h2 : i < 1055) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1044
    (Packed53.rangeSplit 1039
      (Packed53.rangeSplit 1036
        (Packed53.rangeSplit 1035
          (Packed53.rangeOne case7NBound_1034_ok)
          (Packed53.rangeOne case7NBound_1035_ok))
        (Packed53.rangeSplit 1037
          (Packed53.rangeOne case7NBound_1036_ok)
          (Packed53.rangeSplit 1038
            (Packed53.rangeOne case7NBound_1037_ok)
            (Packed53.rangeOne case7NBound_1038_ok))))
      (Packed53.rangeSplit 1041
        (Packed53.rangeSplit 1040
          (Packed53.rangeOne case7NBound_1039_ok)
          (Packed53.rangeOne case7NBound_1040_ok))
        (Packed53.rangeSplit 1042
          (Packed53.rangeOne case7NBound_1041_ok)
          (Packed53.rangeSplit 1043
            (Packed53.rangeOne case7NBound_1042_ok)
            (Packed53.rangeOne case7NBound_1043_ok)))))
    (Packed53.rangeSplit 1049
      (Packed53.rangeSplit 1046
        (Packed53.rangeSplit 1045
          (Packed53.rangeOne case7NBound_1044_ok)
          (Packed53.rangeOne case7NBound_1045_ok))
        (Packed53.rangeSplit 1047
          (Packed53.rangeOne case7NBound_1046_ok)
          (Packed53.rangeSplit 1048
            (Packed53.rangeOne case7NBound_1047_ok)
            (Packed53.rangeOne case7NBound_1048_ok))))
      (Packed53.rangeSplit 1052
        (Packed53.rangeSplit 1050
          (Packed53.rangeOne case7NBound_1049_ok)
          (Packed53.rangeSplit 1051
            (Packed53.rangeOne case7NBound_1050_ok)
            (Packed53.rangeOne case7NBound_1051_ok)))
        (Packed53.rangeSplit 1053
          (Packed53.rangeOne case7NBound_1052_ok)
          (Packed53.rangeSplit 1054
            (Packed53.rangeOne case7NBound_1053_ok)
            (Packed53.rangeOne case7NBound_1054_ok))))))

theorem case7MRow_bind_c29 (i : ℕ) (h1 : 1034 ≤ i) (h2 : i < 1055) :
    case7MRows_29.getD (i - 1034) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1044
    (Packed53.rangeSplit 1039
      (Packed53.rangeSplit 1036
        (Packed53.rangeSplit 1035
          (Packed53.rangeOne case7MRow_1034_bind)
          (Packed53.rangeOne case7MRow_1035_bind))
        (Packed53.rangeSplit 1037
          (Packed53.rangeOne case7MRow_1036_bind)
          (Packed53.rangeSplit 1038
            (Packed53.rangeOne case7MRow_1037_bind)
            (Packed53.rangeOne case7MRow_1038_bind))))
      (Packed53.rangeSplit 1041
        (Packed53.rangeSplit 1040
          (Packed53.rangeOne case7MRow_1039_bind)
          (Packed53.rangeOne case7MRow_1040_bind))
        (Packed53.rangeSplit 1042
          (Packed53.rangeOne case7MRow_1041_bind)
          (Packed53.rangeSplit 1043
            (Packed53.rangeOne case7MRow_1042_bind)
            (Packed53.rangeOne case7MRow_1043_bind)))))
    (Packed53.rangeSplit 1049
      (Packed53.rangeSplit 1046
        (Packed53.rangeSplit 1045
          (Packed53.rangeOne case7MRow_1044_bind)
          (Packed53.rangeOne case7MRow_1045_bind))
        (Packed53.rangeSplit 1047
          (Packed53.rangeOne case7MRow_1046_bind)
          (Packed53.rangeSplit 1048
            (Packed53.rangeOne case7MRow_1047_bind)
            (Packed53.rangeOne case7MRow_1048_bind))))
      (Packed53.rangeSplit 1052
        (Packed53.rangeSplit 1050
          (Packed53.rangeOne case7MRow_1049_bind)
          (Packed53.rangeSplit 1051
            (Packed53.rangeOne case7MRow_1050_bind)
            (Packed53.rangeOne case7MRow_1051_bind)))
        (Packed53.rangeSplit 1053
          (Packed53.rangeOne case7MRow_1052_bind)
          (Packed53.rangeSplit 1054
            (Packed53.rangeOne case7MRow_1053_bind)
            (Packed53.rangeOne case7MRow_1054_bind))))))

theorem case7Row_ok_c29 (i : ℕ) (h1 : 1034 ≤ i) (h2 : i < 1055) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_29.getD (i - 1034) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1044
    (Packed53.rangeSplit 1039
      (Packed53.rangeSplit 1036
        (Packed53.rangeSplit 1035
          (Packed53.rangeOne case7Row_1034_ok)
          (Packed53.rangeOne case7Row_1035_ok))
        (Packed53.rangeSplit 1037
          (Packed53.rangeOne case7Row_1036_ok)
          (Packed53.rangeSplit 1038
            (Packed53.rangeOne case7Row_1037_ok)
            (Packed53.rangeOne case7Row_1038_ok))))
      (Packed53.rangeSplit 1041
        (Packed53.rangeSplit 1040
          (Packed53.rangeOne case7Row_1039_ok)
          (Packed53.rangeOne case7Row_1040_ok))
        (Packed53.rangeSplit 1042
          (Packed53.rangeOne case7Row_1041_ok)
          (Packed53.rangeSplit 1043
            (Packed53.rangeOne case7Row_1042_ok)
            (Packed53.rangeOne case7Row_1043_ok)))))
    (Packed53.rangeSplit 1049
      (Packed53.rangeSplit 1046
        (Packed53.rangeSplit 1045
          (Packed53.rangeOne case7Row_1044_ok)
          (Packed53.rangeOne case7Row_1045_ok))
        (Packed53.rangeSplit 1047
          (Packed53.rangeOne case7Row_1046_ok)
          (Packed53.rangeSplit 1048
            (Packed53.rangeOne case7Row_1047_ok)
            (Packed53.rangeOne case7Row_1048_ok))))
      (Packed53.rangeSplit 1052
        (Packed53.rangeSplit 1050
          (Packed53.rangeOne case7Row_1049_ok)
          (Packed53.rangeSplit 1051
            (Packed53.rangeOne case7Row_1050_ok)
            (Packed53.rangeOne case7Row_1051_ok)))
        (Packed53.rangeSplit 1053
          (Packed53.rangeOne case7Row_1052_ok)
          (Packed53.rangeSplit 1054
            (Packed53.rangeOne case7Row_1053_ok)
            (Packed53.rangeOne case7Row_1054_ok))))))

end Conjectures.Erdos.P931
