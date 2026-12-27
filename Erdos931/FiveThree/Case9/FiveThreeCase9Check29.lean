module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1014 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1014 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1014_bind : case9MRow_1014 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1014 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1014_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1014 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1014_ok : checkLimbsB 32 4294967296 1009 1919 1014 0 (spComb 0 case9MRow_1014 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1015 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1015 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1015_bind : case9MRow_1015 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1015 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1015_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1015 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1015_ok : checkLimbsB 32 4294967296 1009 1919 1015 0 (spComb 0 case9MRow_1015 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1016 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1016 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1016_bind : case9MRow_1016 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1016 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1016_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1016 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1016_ok : checkLimbsB 32 4294967296 1009 1919 1016 0 (spComb 0 case9MRow_1016 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1017 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1017 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1017_bind : case9MRow_1017 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1017 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1017_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1017 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1017_ok : checkLimbsB 32 4294967296 1009 1919 1017 0 (spComb 0 case9MRow_1017 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1018 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1018 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1018_bind : case9MRow_1018 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1018 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1018_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1018 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1018_ok : checkLimbsB 32 4294967296 1009 1919 1018 0 (spComb 0 case9MRow_1018 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1019 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1019 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1019_bind : case9MRow_1019 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1019 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1019_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1019 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1019_ok : checkLimbsB 32 4294967296 1009 1919 1019 0 (spComb 0 case9MRow_1019 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1020 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1020 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1020_bind : case9MRow_1020 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1020 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1020_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1020 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1020_ok : checkLimbsB 32 4294967296 1009 1919 1020 0 (spComb 0 case9MRow_1020 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1021 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1021 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1021_bind : case9MRow_1021 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1021 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1021_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1021 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1021_ok : checkLimbsB 32 4294967296 1009 1919 1021 0 (spComb 0 case9MRow_1021 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1022 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1022 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1022_bind : case9MRow_1022 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1022 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1022_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1022 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1022_ok : checkLimbsB 32 4294967296 1009 1919 1022 0 (spComb 0 case9MRow_1022 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1023 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1023 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1023_bind : case9MRow_1023 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1023 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1023_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1023 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1023_ok : checkLimbsB 32 4294967296 1009 1919 1023 0 (spComb 0 case9MRow_1023 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1024 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1024 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1024_bind : case9MRow_1024 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1024 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1024_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1024 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1024_ok : checkLimbsB 32 4294967296 1009 1919 1024 0 (spComb 0 case9MRow_1024 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1025 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1025 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1025_bind : case9MRow_1025 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1025 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1025_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1025 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1025_ok : checkLimbsB 32 4294967296 1009 1919 1025 0 (spComb 0 case9MRow_1025 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1026 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1026 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1026_bind : case9MRow_1026 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1026 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1026_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1026 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1026_ok : checkLimbsB 32 4294967296 1009 1919 1026 0 (spComb 0 case9MRow_1026 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1027 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1027 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1027_bind : case9MRow_1027 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1027 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1027_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1027 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1027_ok : checkLimbsB 32 4294967296 1009 1919 1027 0 (spComb 0 case9MRow_1027 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1028 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1028 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1028_bind : case9MRow_1028 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1028 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1028_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1028 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1028_ok : checkLimbsB 32 4294967296 1009 1919 1028 0 (spComb 0 case9MRow_1028 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1029 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1029 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1029_bind : case9MRow_1029 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1029 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1029_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1029 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1029_ok : checkLimbsB 32 4294967296 1009 1919 1029 0 (spComb 0 case9MRow_1029 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1030 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1030 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1030_bind : case9MRow_1030 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1030 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1030_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1030 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1030_ok : checkLimbsB 32 4294967296 1009 1919 1030 0 (spComb 0 case9MRow_1030 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1031 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1031 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1031_bind : case9MRow_1031 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1031 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1031_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1031 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1031_ok : checkLimbsB 32 4294967296 1009 1919 1031 0 (spComb 0 case9MRow_1031 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1032 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1032 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1032_bind : case9MRow_1032 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1032 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1032_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1032 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1032_ok : checkLimbsB 32 4294967296 1009 1919 1032 0 (spComb 0 case9MRow_1032 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1033 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1033 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1033_bind : case9MRow_1033 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1033 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1033_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1033 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1033_ok : checkLimbsB 32 4294967296 1009 1919 1033 0 (spComb 0 case9MRow_1033 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1034 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1034 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1034_bind : case9MRow_1034 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1034 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1034_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1034 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1034_ok : checkLimbsB 32 4294967296 1009 1919 1034 0 (spComb 0 case9MRow_1034 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1035 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1035 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1035_bind : case9MRow_1035 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1035 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1035_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1035 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1035_ok : checkLimbsB 32 4294967296 1009 1919 1035 0 (spComb 0 case9MRow_1035 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1036 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1036 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1036_bind : case9MRow_1036 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1036 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1036_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1036 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1036_ok : checkLimbsB 32 4294967296 1009 1919 1036 0 (spComb 0 case9MRow_1036 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1037 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1037 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1037_bind : case9MRow_1037 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1037 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1037_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1037 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1037_ok : checkLimbsB 32 4294967296 1009 1919 1037 0 (spComb 0 case9MRow_1037 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1038 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1038 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1038_bind : case9MRow_1038 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1038 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1038_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1038 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1038_ok : checkLimbsB 32 4294967296 1009 1919 1038 0 (spComb 0 case9MRow_1038 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1039 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1039 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1039_bind : case9MRow_1039 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1039 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1039_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1039 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1039_ok : checkLimbsB 32 4294967296 1009 1919 1039 0 (spComb 0 case9MRow_1039 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1040 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1040 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1040_bind : case9MRow_1040 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1040 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1040_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1040 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1040_ok : checkLimbsB 32 4294967296 1009 1919 1040 0 (spComb 0 case9MRow_1040 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1041 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1041 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1041_bind : case9MRow_1041 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1041 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1041_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1041 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1041_ok : checkLimbsB 32 4294967296 1009 1919 1041 0 (spComb 0 case9MRow_1041 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1042 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1042 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1042_bind : case9MRow_1042 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1042 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1042_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1042 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1042_ok : checkLimbsB 32 4294967296 1009 1919 1042 0 (spComb 0 case9MRow_1042 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1043 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1043 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1043_bind : case9MRow_1043 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1043 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1043_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1043 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1043_ok : checkLimbsB 32 4294967296 1009 1919 1043 0 (spComb 0 case9MRow_1043 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1044 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1044 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1044_bind : case9MRow_1044 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1044 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1044_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1044 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1044_ok : checkLimbsB 32 4294967296 1009 1919 1044 0 (spComb 0 case9MRow_1044 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1045 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1045 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1045_bind : case9MRow_1045 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1045 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1045_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1045 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1045_ok : checkLimbsB 32 4294967296 1009 1919 1045 0 (spComb 0 case9MRow_1045 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1046 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1046 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1046_bind : case9MRow_1046 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1046 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1046_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1046 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1046_ok : checkLimbsB 32 4294967296 1009 1919 1046 0 (spComb 0 case9MRow_1046 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
