module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_1012 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1012 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1012_bind : case6MRow_1012 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1012 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1012_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1012 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1012_ok : checkLimbsB 32 4294967296 1009 1601 1012 0 (spComb 0 case6MRow_1012 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1013 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1013 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1013_bind : case6MRow_1013 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1013 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1013_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1013 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1013_ok : checkLimbsB 32 4294967296 1009 1601 1013 0 (spComb 0 case6MRow_1013 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1014 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1014 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1014_bind : case6MRow_1014 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1014 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1014_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1014 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1014_ok : checkLimbsB 32 4294967296 1009 1601 1014 0 (spComb 0 case6MRow_1014 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1015 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1015 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1015_bind : case6MRow_1015 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1015 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1015_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1015 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1015_ok : checkLimbsB 32 4294967296 1009 1601 1015 0 (spComb 0 case6MRow_1015 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1016 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1016 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1016_bind : case6MRow_1016 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1016 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1016_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1016 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1016_ok : checkLimbsB 32 4294967296 1009 1601 1016 0 (spComb 0 case6MRow_1016 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1017 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1017 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1017_bind : case6MRow_1017 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1017 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1017_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1017 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1017_ok : checkLimbsB 32 4294967296 1009 1601 1017 0 (spComb 0 case6MRow_1017 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1018 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1018 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1018_bind : case6MRow_1018 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1018 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1018_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1018 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1018_ok : checkLimbsB 32 4294967296 1009 1601 1018 0 (spComb 0 case6MRow_1018 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1019 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1019 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1019_bind : case6MRow_1019 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1019 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1019_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1019 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1019_ok : checkLimbsB 32 4294967296 1009 1601 1019 0 (spComb 0 case6MRow_1019 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1020 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1020 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1020_bind : case6MRow_1020 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1020 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1020_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1020 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1020_ok : checkLimbsB 32 4294967296 1009 1601 1020 0 (spComb 0 case6MRow_1020 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1021 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1021 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1021_bind : case6MRow_1021 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1021 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1021_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1021 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1021_ok : checkLimbsB 32 4294967296 1009 1601 1021 0 (spComb 0 case6MRow_1021 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1022 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1022 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1022_bind : case6MRow_1022 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1022 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1022_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1022 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1022_ok : checkLimbsB 32 4294967296 1009 1601 1022 0 (spComb 0 case6MRow_1022 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1023 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1023 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1023_bind : case6MRow_1023 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1023 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1023_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1023 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1023_ok : checkLimbsB 32 4294967296 1009 1601 1023 0 (spComb 0 case6MRow_1023 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1024 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1024 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1024_bind : case6MRow_1024 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1024 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1024_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1024 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1024_ok : checkLimbsB 32 4294967296 1009 1601 1024 0 (spComb 0 case6MRow_1024 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1025 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1025 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1025_bind : case6MRow_1025 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1025 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1025_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1025 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1025_ok : checkLimbsB 32 4294967296 1009 1601 1025 0 (spComb 0 case6MRow_1025 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1026 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1026 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1026_bind : case6MRow_1026 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1026 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1026_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1026 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1026_ok : checkLimbsB 32 4294967296 1009 1601 1026 0 (spComb 0 case6MRow_1026 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1027 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1027 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1027_bind : case6MRow_1027 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1027 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1027_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1027 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1027_ok : checkLimbsB 32 4294967296 1009 1601 1027 0 (spComb 0 case6MRow_1027 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1028 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1028 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1028_bind : case6MRow_1028 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1028 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1028_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1028 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1028_ok : checkLimbsB 32 4294967296 1009 1601 1028 0 (spComb 0 case6MRow_1028 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1029 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1029 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1029_bind : case6MRow_1029 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1029 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1029_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1029 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1029_ok : checkLimbsB 32 4294967296 1009 1601 1029 0 (spComb 0 case6MRow_1029 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1030 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1030 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1030_bind : case6MRow_1030 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1030 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1030_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1030 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1030_ok : checkLimbsB 32 4294967296 1009 1601 1030 0 (spComb 0 case6MRow_1030 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1031 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1031 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1031_bind : case6MRow_1031 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1031 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1031_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1031 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1031_ok : checkLimbsB 32 4294967296 1009 1601 1031 0 (spComb 0 case6MRow_1031 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1032 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1032 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1032_bind : case6MRow_1032 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1032 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1032_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1032 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1032_ok : checkLimbsB 32 4294967296 1009 1601 1032 0 (spComb 0 case6MRow_1032 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1033 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1033 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1033_bind : case6MRow_1033 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1033 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1033_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1033 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1033_ok : checkLimbsB 32 4294967296 1009 1601 1033 0 (spComb 0 case6MRow_1033 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1034 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1034 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1034_bind : case6MRow_1034 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1034 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1034_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1034 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1034_ok : checkLimbsB 32 4294967296 1009 1601 1034 0 (spComb 0 case6MRow_1034 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1035 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1035 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1035_bind : case6MRow_1035 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1035 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1035_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1035 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1035_ok : checkLimbsB 32 4294967296 1009 1601 1035 0 (spComb 0 case6MRow_1035 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_28 : List (List ℕ) := [
  case6MRow_1012, case6MRow_1013, case6MRow_1014, case6MRow_1015, case6MRow_1016, case6MRow_1017, case6MRow_1018, case6MRow_1019,
  case6MRow_1020, case6MRow_1021, case6MRow_1022, case6MRow_1023, case6MRow_1024, case6MRow_1025, case6MRow_1026, case6MRow_1027,
  case6MRow_1028, case6MRow_1029, case6MRow_1030, case6MRow_1031, case6MRow_1032, case6MRow_1033, case6MRow_1034, case6MRow_1035
]
theorem case6MRows_28_len : case6MRows_28.length = 24 := by simp only [case6MRows_28, List.length_cons, List.length_nil]

theorem case6NBound_c28 (i : ℕ) (h1 : 1012 ≤ i) (h2 : i < 1036) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1024
    (Packed53.rangeSplit 1018
      (Packed53.rangeSplit 1015
        (Packed53.rangeSplit 1013
          (Packed53.rangeOne case6NBound_1012_ok)
          (Packed53.rangeSplit 1014
            (Packed53.rangeOne case6NBound_1013_ok)
            (Packed53.rangeOne case6NBound_1014_ok)))
        (Packed53.rangeSplit 1016
          (Packed53.rangeOne case6NBound_1015_ok)
          (Packed53.rangeSplit 1017
            (Packed53.rangeOne case6NBound_1016_ok)
            (Packed53.rangeOne case6NBound_1017_ok))))
      (Packed53.rangeSplit 1021
        (Packed53.rangeSplit 1019
          (Packed53.rangeOne case6NBound_1018_ok)
          (Packed53.rangeSplit 1020
            (Packed53.rangeOne case6NBound_1019_ok)
            (Packed53.rangeOne case6NBound_1020_ok)))
        (Packed53.rangeSplit 1022
          (Packed53.rangeOne case6NBound_1021_ok)
          (Packed53.rangeSplit 1023
            (Packed53.rangeOne case6NBound_1022_ok)
            (Packed53.rangeOne case6NBound_1023_ok)))))
    (Packed53.rangeSplit 1030
      (Packed53.rangeSplit 1027
        (Packed53.rangeSplit 1025
          (Packed53.rangeOne case6NBound_1024_ok)
          (Packed53.rangeSplit 1026
            (Packed53.rangeOne case6NBound_1025_ok)
            (Packed53.rangeOne case6NBound_1026_ok)))
        (Packed53.rangeSplit 1028
          (Packed53.rangeOne case6NBound_1027_ok)
          (Packed53.rangeSplit 1029
            (Packed53.rangeOne case6NBound_1028_ok)
            (Packed53.rangeOne case6NBound_1029_ok))))
      (Packed53.rangeSplit 1033
        (Packed53.rangeSplit 1031
          (Packed53.rangeOne case6NBound_1030_ok)
          (Packed53.rangeSplit 1032
            (Packed53.rangeOne case6NBound_1031_ok)
            (Packed53.rangeOne case6NBound_1032_ok)))
        (Packed53.rangeSplit 1034
          (Packed53.rangeOne case6NBound_1033_ok)
          (Packed53.rangeSplit 1035
            (Packed53.rangeOne case6NBound_1034_ok)
            (Packed53.rangeOne case6NBound_1035_ok))))))

theorem case6MRow_bind_c28 (i : ℕ) (h1 : 1012 ≤ i) (h2 : i < 1036) :
    case6MRows_28.getD (i - 1012) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1024
    (Packed53.rangeSplit 1018
      (Packed53.rangeSplit 1015
        (Packed53.rangeSplit 1013
          (Packed53.rangeOne case6MRow_1012_bind)
          (Packed53.rangeSplit 1014
            (Packed53.rangeOne case6MRow_1013_bind)
            (Packed53.rangeOne case6MRow_1014_bind)))
        (Packed53.rangeSplit 1016
          (Packed53.rangeOne case6MRow_1015_bind)
          (Packed53.rangeSplit 1017
            (Packed53.rangeOne case6MRow_1016_bind)
            (Packed53.rangeOne case6MRow_1017_bind))))
      (Packed53.rangeSplit 1021
        (Packed53.rangeSplit 1019
          (Packed53.rangeOne case6MRow_1018_bind)
          (Packed53.rangeSplit 1020
            (Packed53.rangeOne case6MRow_1019_bind)
            (Packed53.rangeOne case6MRow_1020_bind)))
        (Packed53.rangeSplit 1022
          (Packed53.rangeOne case6MRow_1021_bind)
          (Packed53.rangeSplit 1023
            (Packed53.rangeOne case6MRow_1022_bind)
            (Packed53.rangeOne case6MRow_1023_bind)))))
    (Packed53.rangeSplit 1030
      (Packed53.rangeSplit 1027
        (Packed53.rangeSplit 1025
          (Packed53.rangeOne case6MRow_1024_bind)
          (Packed53.rangeSplit 1026
            (Packed53.rangeOne case6MRow_1025_bind)
            (Packed53.rangeOne case6MRow_1026_bind)))
        (Packed53.rangeSplit 1028
          (Packed53.rangeOne case6MRow_1027_bind)
          (Packed53.rangeSplit 1029
            (Packed53.rangeOne case6MRow_1028_bind)
            (Packed53.rangeOne case6MRow_1029_bind))))
      (Packed53.rangeSplit 1033
        (Packed53.rangeSplit 1031
          (Packed53.rangeOne case6MRow_1030_bind)
          (Packed53.rangeSplit 1032
            (Packed53.rangeOne case6MRow_1031_bind)
            (Packed53.rangeOne case6MRow_1032_bind)))
        (Packed53.rangeSplit 1034
          (Packed53.rangeOne case6MRow_1033_bind)
          (Packed53.rangeSplit 1035
            (Packed53.rangeOne case6MRow_1034_bind)
            (Packed53.rangeOne case6MRow_1035_bind))))))

theorem case6Row_ok_c28 (i : ℕ) (h1 : 1012 ≤ i) (h2 : i < 1036) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_28.getD (i - 1012) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1024
    (Packed53.rangeSplit 1018
      (Packed53.rangeSplit 1015
        (Packed53.rangeSplit 1013
          (Packed53.rangeOne case6Row_1012_ok)
          (Packed53.rangeSplit 1014
            (Packed53.rangeOne case6Row_1013_ok)
            (Packed53.rangeOne case6Row_1014_ok)))
        (Packed53.rangeSplit 1016
          (Packed53.rangeOne case6Row_1015_ok)
          (Packed53.rangeSplit 1017
            (Packed53.rangeOne case6Row_1016_ok)
            (Packed53.rangeOne case6Row_1017_ok))))
      (Packed53.rangeSplit 1021
        (Packed53.rangeSplit 1019
          (Packed53.rangeOne case6Row_1018_ok)
          (Packed53.rangeSplit 1020
            (Packed53.rangeOne case6Row_1019_ok)
            (Packed53.rangeOne case6Row_1020_ok)))
        (Packed53.rangeSplit 1022
          (Packed53.rangeOne case6Row_1021_ok)
          (Packed53.rangeSplit 1023
            (Packed53.rangeOne case6Row_1022_ok)
            (Packed53.rangeOne case6Row_1023_ok)))))
    (Packed53.rangeSplit 1030
      (Packed53.rangeSplit 1027
        (Packed53.rangeSplit 1025
          (Packed53.rangeOne case6Row_1024_ok)
          (Packed53.rangeSplit 1026
            (Packed53.rangeOne case6Row_1025_ok)
            (Packed53.rangeOne case6Row_1026_ok)))
        (Packed53.rangeSplit 1028
          (Packed53.rangeOne case6Row_1027_ok)
          (Packed53.rangeSplit 1029
            (Packed53.rangeOne case6Row_1028_ok)
            (Packed53.rangeOne case6Row_1029_ok))))
      (Packed53.rangeSplit 1033
        (Packed53.rangeSplit 1031
          (Packed53.rangeOne case6Row_1030_ok)
          (Packed53.rangeSplit 1032
            (Packed53.rangeOne case6Row_1031_ok)
            (Packed53.rangeOne case6Row_1032_ok)))
        (Packed53.rangeSplit 1034
          (Packed53.rangeOne case6Row_1033_ok)
          (Packed53.rangeSplit 1035
            (Packed53.rangeOne case6Row_1034_ok)
            (Packed53.rangeOne case6Row_1035_ok))))))

end Conjectures.Erdos.P931
