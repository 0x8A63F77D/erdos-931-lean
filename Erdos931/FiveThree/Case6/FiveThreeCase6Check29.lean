module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_1036 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1036 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1036_bind : case6MRow_1036 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1036 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1036_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1036 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1036_ok : checkLimbsB 32 4294967296 1009 1601 1036 0 (spComb 0 case6MRow_1036 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1037 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1037 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1037_bind : case6MRow_1037 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1037 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1037_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1037 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1037_ok : checkLimbsB 32 4294967296 1009 1601 1037 0 (spComb 0 case6MRow_1037 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1038 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1038 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1038_bind : case6MRow_1038 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1038 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1038_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1038 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1038_ok : checkLimbsB 32 4294967296 1009 1601 1038 0 (spComb 0 case6MRow_1038 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1039 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1039 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1039_bind : case6MRow_1039 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1039 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1039_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1039 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1039_ok : checkLimbsB 32 4294967296 1009 1601 1039 0 (spComb 0 case6MRow_1039 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1040 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1040 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1040_bind : case6MRow_1040 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1040 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1040_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1040 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1040_ok : checkLimbsB 32 4294967296 1009 1601 1040 0 (spComb 0 case6MRow_1040 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1041 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1041 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1041_bind : case6MRow_1041 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1041 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1041_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1041 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1041_ok : checkLimbsB 32 4294967296 1009 1601 1041 0 (spComb 0 case6MRow_1041 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1042 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1042 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1042_bind : case6MRow_1042 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1042 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1042_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1042 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1042_ok : checkLimbsB 32 4294967296 1009 1601 1042 0 (spComb 0 case6MRow_1042 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1043 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1043 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1043_bind : case6MRow_1043 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1043 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1043_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1043 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1043_ok : checkLimbsB 32 4294967296 1009 1601 1043 0 (spComb 0 case6MRow_1043 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1044 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1044 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1044_bind : case6MRow_1044 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1044 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1044_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1044 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1044_ok : checkLimbsB 32 4294967296 1009 1601 1044 0 (spComb 0 case6MRow_1044 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1045 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1045 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1045_bind : case6MRow_1045 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1045 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1045_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1045 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1045_ok : checkLimbsB 32 4294967296 1009 1601 1045 0 (spComb 0 case6MRow_1045 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1046 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1046 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1046_bind : case6MRow_1046 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1046 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1046_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1046 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1046_ok : checkLimbsB 32 4294967296 1009 1601 1046 0 (spComb 0 case6MRow_1046 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1047 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1047 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1047_bind : case6MRow_1047 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1047 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1047_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1047 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1047_ok : checkLimbsB 32 4294967296 1009 1601 1047 0 (spComb 0 case6MRow_1047 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1048 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1048 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1048_bind : case6MRow_1048 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1048 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1048_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1048 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1048_ok : checkLimbsB 32 4294967296 1009 1601 1048 0 (spComb 0 case6MRow_1048 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1049 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1049 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1049_bind : case6MRow_1049 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1049 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1049_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1049 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1049_ok : checkLimbsB 32 4294967296 1009 1601 1049 0 (spComb 0 case6MRow_1049 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1050 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1050 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1050_bind : case6MRow_1050 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1050 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1050_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1050 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1050_ok : checkLimbsB 32 4294967296 1009 1601 1050 0 (spComb 0 case6MRow_1050 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1051 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1051 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1051_bind : case6MRow_1051 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1051 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1051_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1051 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1051_ok : checkLimbsB 32 4294967296 1009 1601 1051 0 (spComb 0 case6MRow_1051 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1052 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1052 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1052_bind : case6MRow_1052 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1052 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1052_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1052 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1052_ok : checkLimbsB 32 4294967296 1009 1601 1052 0 (spComb 0 case6MRow_1052 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1053 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1053 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1053_bind : case6MRow_1053 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1053 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1053_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1053 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1053_ok : checkLimbsB 32 4294967296 1009 1601 1053 0 (spComb 0 case6MRow_1053 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1054 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1054 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1054_bind : case6MRow_1054 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1054 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1054_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1054 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1054_ok : checkLimbsB 32 4294967296 1009 1601 1054 0 (spComb 0 case6MRow_1054 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1055 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1055 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1055_bind : case6MRow_1055 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1055 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1055_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1055 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1055_ok : checkLimbsB 32 4294967296 1009 1601 1055 0 (spComb 0 case6MRow_1055 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1056 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1056 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1056_bind : case6MRow_1056 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1056 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1056_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1056 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1056_ok : checkLimbsB 32 4294967296 1009 1601 1056 0 (spComb 0 case6MRow_1056 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_29 : List (List ℕ) := [
  case6MRow_1036, case6MRow_1037, case6MRow_1038, case6MRow_1039, case6MRow_1040, case6MRow_1041, case6MRow_1042, case6MRow_1043,
  case6MRow_1044, case6MRow_1045, case6MRow_1046, case6MRow_1047, case6MRow_1048, case6MRow_1049, case6MRow_1050, case6MRow_1051,
  case6MRow_1052, case6MRow_1053, case6MRow_1054, case6MRow_1055, case6MRow_1056
]
theorem case6MRows_29_len : case6MRows_29.length = 21 := by simp only [case6MRows_29, List.length_cons, List.length_nil]

theorem case6NBound_c29 (i : ℕ) (h1 : 1036 ≤ i) (h2 : i < 1057) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1046
    (Packed53.rangeSplit 1041
      (Packed53.rangeSplit 1038
        (Packed53.rangeSplit 1037
          (Packed53.rangeOne case6NBound_1036_ok)
          (Packed53.rangeOne case6NBound_1037_ok))
        (Packed53.rangeSplit 1039
          (Packed53.rangeOne case6NBound_1038_ok)
          (Packed53.rangeSplit 1040
            (Packed53.rangeOne case6NBound_1039_ok)
            (Packed53.rangeOne case6NBound_1040_ok))))
      (Packed53.rangeSplit 1043
        (Packed53.rangeSplit 1042
          (Packed53.rangeOne case6NBound_1041_ok)
          (Packed53.rangeOne case6NBound_1042_ok))
        (Packed53.rangeSplit 1044
          (Packed53.rangeOne case6NBound_1043_ok)
          (Packed53.rangeSplit 1045
            (Packed53.rangeOne case6NBound_1044_ok)
            (Packed53.rangeOne case6NBound_1045_ok)))))
    (Packed53.rangeSplit 1051
      (Packed53.rangeSplit 1048
        (Packed53.rangeSplit 1047
          (Packed53.rangeOne case6NBound_1046_ok)
          (Packed53.rangeOne case6NBound_1047_ok))
        (Packed53.rangeSplit 1049
          (Packed53.rangeOne case6NBound_1048_ok)
          (Packed53.rangeSplit 1050
            (Packed53.rangeOne case6NBound_1049_ok)
            (Packed53.rangeOne case6NBound_1050_ok))))
      (Packed53.rangeSplit 1054
        (Packed53.rangeSplit 1052
          (Packed53.rangeOne case6NBound_1051_ok)
          (Packed53.rangeSplit 1053
            (Packed53.rangeOne case6NBound_1052_ok)
            (Packed53.rangeOne case6NBound_1053_ok)))
        (Packed53.rangeSplit 1055
          (Packed53.rangeOne case6NBound_1054_ok)
          (Packed53.rangeSplit 1056
            (Packed53.rangeOne case6NBound_1055_ok)
            (Packed53.rangeOne case6NBound_1056_ok))))))

theorem case6MRow_bind_c29 (i : ℕ) (h1 : 1036 ≤ i) (h2 : i < 1057) :
    case6MRows_29.getD (i - 1036) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1046
    (Packed53.rangeSplit 1041
      (Packed53.rangeSplit 1038
        (Packed53.rangeSplit 1037
          (Packed53.rangeOne case6MRow_1036_bind)
          (Packed53.rangeOne case6MRow_1037_bind))
        (Packed53.rangeSplit 1039
          (Packed53.rangeOne case6MRow_1038_bind)
          (Packed53.rangeSplit 1040
            (Packed53.rangeOne case6MRow_1039_bind)
            (Packed53.rangeOne case6MRow_1040_bind))))
      (Packed53.rangeSplit 1043
        (Packed53.rangeSplit 1042
          (Packed53.rangeOne case6MRow_1041_bind)
          (Packed53.rangeOne case6MRow_1042_bind))
        (Packed53.rangeSplit 1044
          (Packed53.rangeOne case6MRow_1043_bind)
          (Packed53.rangeSplit 1045
            (Packed53.rangeOne case6MRow_1044_bind)
            (Packed53.rangeOne case6MRow_1045_bind)))))
    (Packed53.rangeSplit 1051
      (Packed53.rangeSplit 1048
        (Packed53.rangeSplit 1047
          (Packed53.rangeOne case6MRow_1046_bind)
          (Packed53.rangeOne case6MRow_1047_bind))
        (Packed53.rangeSplit 1049
          (Packed53.rangeOne case6MRow_1048_bind)
          (Packed53.rangeSplit 1050
            (Packed53.rangeOne case6MRow_1049_bind)
            (Packed53.rangeOne case6MRow_1050_bind))))
      (Packed53.rangeSplit 1054
        (Packed53.rangeSplit 1052
          (Packed53.rangeOne case6MRow_1051_bind)
          (Packed53.rangeSplit 1053
            (Packed53.rangeOne case6MRow_1052_bind)
            (Packed53.rangeOne case6MRow_1053_bind)))
        (Packed53.rangeSplit 1055
          (Packed53.rangeOne case6MRow_1054_bind)
          (Packed53.rangeSplit 1056
            (Packed53.rangeOne case6MRow_1055_bind)
            (Packed53.rangeOne case6MRow_1056_bind))))))

theorem case6Row_ok_c29 (i : ℕ) (h1 : 1036 ≤ i) (h2 : i < 1057) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_29.getD (i - 1036) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1046
    (Packed53.rangeSplit 1041
      (Packed53.rangeSplit 1038
        (Packed53.rangeSplit 1037
          (Packed53.rangeOne case6Row_1036_ok)
          (Packed53.rangeOne case6Row_1037_ok))
        (Packed53.rangeSplit 1039
          (Packed53.rangeOne case6Row_1038_ok)
          (Packed53.rangeSplit 1040
            (Packed53.rangeOne case6Row_1039_ok)
            (Packed53.rangeOne case6Row_1040_ok))))
      (Packed53.rangeSplit 1043
        (Packed53.rangeSplit 1042
          (Packed53.rangeOne case6Row_1041_ok)
          (Packed53.rangeOne case6Row_1042_ok))
        (Packed53.rangeSplit 1044
          (Packed53.rangeOne case6Row_1043_ok)
          (Packed53.rangeSplit 1045
            (Packed53.rangeOne case6Row_1044_ok)
            (Packed53.rangeOne case6Row_1045_ok)))))
    (Packed53.rangeSplit 1051
      (Packed53.rangeSplit 1048
        (Packed53.rangeSplit 1047
          (Packed53.rangeOne case6Row_1046_ok)
          (Packed53.rangeOne case6Row_1047_ok))
        (Packed53.rangeSplit 1049
          (Packed53.rangeOne case6Row_1048_ok)
          (Packed53.rangeSplit 1050
            (Packed53.rangeOne case6Row_1049_ok)
            (Packed53.rangeOne case6Row_1050_ok))))
      (Packed53.rangeSplit 1054
        (Packed53.rangeSplit 1052
          (Packed53.rangeOne case6Row_1051_ok)
          (Packed53.rangeSplit 1053
            (Packed53.rangeOne case6Row_1052_ok)
            (Packed53.rangeOne case6Row_1053_ok)))
        (Packed53.rangeSplit 1055
          (Packed53.rangeOne case6Row_1054_ok)
          (Packed53.rangeSplit 1056
            (Packed53.rangeOne case6Row_1055_ok)
            (Packed53.rangeOne case6Row_1056_ok))))))

end Conjectures.Erdos.P931
