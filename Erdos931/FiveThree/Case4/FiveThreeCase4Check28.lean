module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_1014 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1014 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1014_bind : case4MRow_1014 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1014 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1014_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1014 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1014_ok : checkLimbsB 32 4294967296 1009 1664 1014 0 (spComb 0 case4MRow_1014 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1015 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1015 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1015_bind : case4MRow_1015 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1015 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1015_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1015 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1015_ok : checkLimbsB 32 4294967296 1009 1664 1015 0 (spComb 0 case4MRow_1015 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1016 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1016 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1016_bind : case4MRow_1016 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1016 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1016_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1016 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1016_ok : checkLimbsB 32 4294967296 1009 1664 1016 0 (spComb 0 case4MRow_1016 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1017 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1017 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1017_bind : case4MRow_1017 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1017 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1017_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1017 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1017_ok : checkLimbsB 32 4294967296 1009 1664 1017 0 (spComb 0 case4MRow_1017 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1018 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1018 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1018_bind : case4MRow_1018 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1018 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1018_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1018 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1018_ok : checkLimbsB 32 4294967296 1009 1664 1018 0 (spComb 0 case4MRow_1018 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1019 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1019 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1019_bind : case4MRow_1019 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1019 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1019_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1019 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1019_ok : checkLimbsB 32 4294967296 1009 1664 1019 0 (spComb 0 case4MRow_1019 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1020 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1020 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1020_bind : case4MRow_1020 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1020 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1020_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1020 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1020_ok : checkLimbsB 32 4294967296 1009 1664 1020 0 (spComb 0 case4MRow_1020 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1021 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1021 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1021_bind : case4MRow_1021 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1021 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1021_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1021 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1021_ok : checkLimbsB 32 4294967296 1009 1664 1021 0 (spComb 0 case4MRow_1021 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1022 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1022 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1022_bind : case4MRow_1022 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1022 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1022_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1022 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1022_ok : checkLimbsB 32 4294967296 1009 1664 1022 0 (spComb 0 case4MRow_1022 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1023 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1023 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1023_bind : case4MRow_1023 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1023 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1023_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1023 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1023_ok : checkLimbsB 32 4294967296 1009 1664 1023 0 (spComb 0 case4MRow_1023 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1024 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1024 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1024_bind : case4MRow_1024 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1024 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1024_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1024 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1024_ok : checkLimbsB 32 4294967296 1009 1664 1024 0 (spComb 0 case4MRow_1024 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1025 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1025 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1025_bind : case4MRow_1025 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1025 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1025_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1025 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1025_ok : checkLimbsB 32 4294967296 1009 1664 1025 0 (spComb 0 case4MRow_1025 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1026 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1026 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1026_bind : case4MRow_1026 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1026 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1026_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1026 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1026_ok : checkLimbsB 32 4294967296 1009 1664 1026 0 (spComb 0 case4MRow_1026 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1027 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1027 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1027_bind : case4MRow_1027 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1027 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1027_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1027 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1027_ok : checkLimbsB 32 4294967296 1009 1664 1027 0 (spComb 0 case4MRow_1027 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1028 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1028 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1028_bind : case4MRow_1028 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1028 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1028_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1028 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1028_ok : checkLimbsB 32 4294967296 1009 1664 1028 0 (spComb 0 case4MRow_1028 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1029 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1029 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1029_bind : case4MRow_1029 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1029 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1029_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1029 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1029_ok : checkLimbsB 32 4294967296 1009 1664 1029 0 (spComb 0 case4MRow_1029 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1030 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1030 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1030_bind : case4MRow_1030 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1030 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1030_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1030 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1030_ok : checkLimbsB 32 4294967296 1009 1664 1030 0 (spComb 0 case4MRow_1030 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1031 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1031 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1031_bind : case4MRow_1031 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1031 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1031_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1031 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1031_ok : checkLimbsB 32 4294967296 1009 1664 1031 0 (spComb 0 case4MRow_1031 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1032 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1032 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1032_bind : case4MRow_1032 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1032 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1032_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1032 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1032_ok : checkLimbsB 32 4294967296 1009 1664 1032 0 (spComb 0 case4MRow_1032 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1033 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1033 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1033_bind : case4MRow_1033 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1033 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1033_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1033 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1033_ok : checkLimbsB 32 4294967296 1009 1664 1033 0 (spComb 0 case4MRow_1033 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1034 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1034 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1034_bind : case4MRow_1034 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1034 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1034_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1034 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1034_ok : checkLimbsB 32 4294967296 1009 1664 1034 0 (spComb 0 case4MRow_1034 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1035 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1035 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1035_bind : case4MRow_1035 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1035 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1035_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1035 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1035_ok : checkLimbsB 32 4294967296 1009 1664 1035 0 (spComb 0 case4MRow_1035 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1036 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1036 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1036_bind : case4MRow_1036 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1036 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1036_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1036 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1036_ok : checkLimbsB 32 4294967296 1009 1664 1036 0 (spComb 0 case4MRow_1036 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1037 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1037 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1037_bind : case4MRow_1037 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1037 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1037_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1037 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1037_ok : checkLimbsB 32 4294967296 1009 1664 1037 0 (spComb 0 case4MRow_1037 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1038 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1038 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1038_bind : case4MRow_1038 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1038 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1038_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1038 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1038_ok : checkLimbsB 32 4294967296 1009 1664 1038 0 (spComb 0 case4MRow_1038 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1039 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1039 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1039_bind : case4MRow_1039 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1039 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1039_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1039 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1039_ok : checkLimbsB 32 4294967296 1009 1664 1039 0 (spComb 0 case4MRow_1039 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1040 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1040 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1040_bind : case4MRow_1040 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1040 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1040_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1040 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1040_ok : checkLimbsB 32 4294967296 1009 1664 1040 0 (spComb 0 case4MRow_1040 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1041 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1041 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1041_bind : case4MRow_1041 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1041 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1041_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1041 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1041_ok : checkLimbsB 32 4294967296 1009 1664 1041 0 (spComb 0 case4MRow_1041 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1042 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1042 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1042_bind : case4MRow_1042 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1042 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1042_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1042 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1042_ok : checkLimbsB 32 4294967296 1009 1664 1042 0 (spComb 0 case4MRow_1042 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1043 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1043 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1043_bind : case4MRow_1043 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1043 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1043_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1043 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1043_ok : checkLimbsB 32 4294967296 1009 1664 1043 0 (spComb 0 case4MRow_1043 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1044 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1044 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1044_bind : case4MRow_1044 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1044 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1044_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1044 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1044_ok : checkLimbsB 32 4294967296 1009 1664 1044 0 (spComb 0 case4MRow_1044 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1045 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1045 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1045_bind : case4MRow_1045 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1045 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1045_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1045 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1045_ok : checkLimbsB 32 4294967296 1009 1664 1045 0 (spComb 0 case4MRow_1045 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1046 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1046 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1046_bind : case4MRow_1046 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1046 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1046_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1046 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1046_ok : checkLimbsB 32 4294967296 1009 1664 1046 0 (spComb 0 case4MRow_1046 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1047 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1047 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1047_bind : case4MRow_1047 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1047 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1047_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1047 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1047_ok : checkLimbsB 32 4294967296 1009 1664 1047 0 (spComb 0 case4MRow_1047 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1048 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1048 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1048_bind : case4MRow_1048 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1048 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1048_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1048 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1048_ok : checkLimbsB 32 4294967296 1009 1664 1048 0 (spComb 0 case4MRow_1048 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1049 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1049 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1049_bind : case4MRow_1049 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1049 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1049_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1049 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1049_ok : checkLimbsB 32 4294967296 1009 1664 1049 0 (spComb 0 case4MRow_1049 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1050 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1050 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1050_bind : case4MRow_1050 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1050 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1050_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1050 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1050_ok : checkLimbsB 32 4294967296 1009 1664 1050 0 (spComb 0 case4MRow_1050 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1051 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1051 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1051_bind : case4MRow_1051 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1051 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1051_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1051 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1051_ok : checkLimbsB 32 4294967296 1009 1664 1051 0 (spComb 0 case4MRow_1051 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1052 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1052 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1052_bind : case4MRow_1052 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1052 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1052_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1052 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1052_ok : checkLimbsB 32 4294967296 1009 1664 1052 0 (spComb 0 case4MRow_1052 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1053 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1053 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1053_bind : case4MRow_1053 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1053 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1053_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1053 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1053_ok : checkLimbsB 32 4294967296 1009 1664 1053 0 (spComb 0 case4MRow_1053 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1054 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1054 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1054_bind : case4MRow_1054 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1054 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1054_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1054 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1054_ok : checkLimbsB 32 4294967296 1009 1664 1054 0 (spComb 0 case4MRow_1054 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1055 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1055 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1055_bind : case4MRow_1055 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1055 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1055_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1055 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1055_ok : checkLimbsB 32 4294967296 1009 1664 1055 0 (spComb 0 case4MRow_1055 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1056 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1056 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1056_bind : case4MRow_1056 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1056 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1056_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1056 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1056_ok : checkLimbsB 32 4294967296 1009 1664 1056 0 (spComb 0 case4MRow_1056 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1057 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1057 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1057_bind : case4MRow_1057 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1057 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1057_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1057 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1057_ok : checkLimbsB 32 4294967296 1009 1664 1057 0 (spComb 0 case4MRow_1057 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1058 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1058 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1058_bind : case4MRow_1058 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1058 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1058_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1058 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1058_ok : checkLimbsB 32 4294967296 1009 1664 1058 0 (spComb 0 case4MRow_1058 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_28 : List (List ℕ) := [
  case4MRow_1014, case4MRow_1015, case4MRow_1016, case4MRow_1017, case4MRow_1018, case4MRow_1019, case4MRow_1020, case4MRow_1021,
  case4MRow_1022, case4MRow_1023, case4MRow_1024, case4MRow_1025, case4MRow_1026, case4MRow_1027, case4MRow_1028, case4MRow_1029,
  case4MRow_1030, case4MRow_1031, case4MRow_1032, case4MRow_1033, case4MRow_1034, case4MRow_1035, case4MRow_1036, case4MRow_1037,
  case4MRow_1038, case4MRow_1039, case4MRow_1040, case4MRow_1041, case4MRow_1042, case4MRow_1043, case4MRow_1044, case4MRow_1045,
  case4MRow_1046, case4MRow_1047, case4MRow_1048, case4MRow_1049, case4MRow_1050, case4MRow_1051, case4MRow_1052, case4MRow_1053,
  case4MRow_1054, case4MRow_1055, case4MRow_1056, case4MRow_1057, case4MRow_1058
]
theorem case4MRows_28_len : case4MRows_28.length = 45 := by simp only [case4MRows_28, List.length_cons, List.length_nil]

theorem case4NBound_c28 (i : ℕ) (h1 : 1014 ≤ i) (h2 : i < 1059) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1036
    (Packed53.rangeSplit 1025
      (Packed53.rangeSplit 1019
        (Packed53.rangeSplit 1016
          (Packed53.rangeSplit 1015
            (Packed53.rangeOne case4NBound_1014_ok)
            (Packed53.rangeOne case4NBound_1015_ok))
          (Packed53.rangeSplit 1017
            (Packed53.rangeOne case4NBound_1016_ok)
            (Packed53.rangeSplit 1018
              (Packed53.rangeOne case4NBound_1017_ok)
              (Packed53.rangeOne case4NBound_1018_ok))))
        (Packed53.rangeSplit 1022
          (Packed53.rangeSplit 1020
            (Packed53.rangeOne case4NBound_1019_ok)
            (Packed53.rangeSplit 1021
              (Packed53.rangeOne case4NBound_1020_ok)
              (Packed53.rangeOne case4NBound_1021_ok)))
          (Packed53.rangeSplit 1023
            (Packed53.rangeOne case4NBound_1022_ok)
            (Packed53.rangeSplit 1024
              (Packed53.rangeOne case4NBound_1023_ok)
              (Packed53.rangeOne case4NBound_1024_ok)))))
      (Packed53.rangeSplit 1030
        (Packed53.rangeSplit 1027
          (Packed53.rangeSplit 1026
            (Packed53.rangeOne case4NBound_1025_ok)
            (Packed53.rangeOne case4NBound_1026_ok))
          (Packed53.rangeSplit 1028
            (Packed53.rangeOne case4NBound_1027_ok)
            (Packed53.rangeSplit 1029
              (Packed53.rangeOne case4NBound_1028_ok)
              (Packed53.rangeOne case4NBound_1029_ok))))
        (Packed53.rangeSplit 1033
          (Packed53.rangeSplit 1031
            (Packed53.rangeOne case4NBound_1030_ok)
            (Packed53.rangeSplit 1032
              (Packed53.rangeOne case4NBound_1031_ok)
              (Packed53.rangeOne case4NBound_1032_ok)))
          (Packed53.rangeSplit 1034
            (Packed53.rangeOne case4NBound_1033_ok)
            (Packed53.rangeSplit 1035
              (Packed53.rangeOne case4NBound_1034_ok)
              (Packed53.rangeOne case4NBound_1035_ok))))))
    (Packed53.rangeSplit 1047
      (Packed53.rangeSplit 1041
        (Packed53.rangeSplit 1038
          (Packed53.rangeSplit 1037
            (Packed53.rangeOne case4NBound_1036_ok)
            (Packed53.rangeOne case4NBound_1037_ok))
          (Packed53.rangeSplit 1039
            (Packed53.rangeOne case4NBound_1038_ok)
            (Packed53.rangeSplit 1040
              (Packed53.rangeOne case4NBound_1039_ok)
              (Packed53.rangeOne case4NBound_1040_ok))))
        (Packed53.rangeSplit 1044
          (Packed53.rangeSplit 1042
            (Packed53.rangeOne case4NBound_1041_ok)
            (Packed53.rangeSplit 1043
              (Packed53.rangeOne case4NBound_1042_ok)
              (Packed53.rangeOne case4NBound_1043_ok)))
          (Packed53.rangeSplit 1045
            (Packed53.rangeOne case4NBound_1044_ok)
            (Packed53.rangeSplit 1046
              (Packed53.rangeOne case4NBound_1045_ok)
              (Packed53.rangeOne case4NBound_1046_ok)))))
      (Packed53.rangeSplit 1053
        (Packed53.rangeSplit 1050
          (Packed53.rangeSplit 1048
            (Packed53.rangeOne case4NBound_1047_ok)
            (Packed53.rangeSplit 1049
              (Packed53.rangeOne case4NBound_1048_ok)
              (Packed53.rangeOne case4NBound_1049_ok)))
          (Packed53.rangeSplit 1051
            (Packed53.rangeOne case4NBound_1050_ok)
            (Packed53.rangeSplit 1052
              (Packed53.rangeOne case4NBound_1051_ok)
              (Packed53.rangeOne case4NBound_1052_ok))))
        (Packed53.rangeSplit 1056
          (Packed53.rangeSplit 1054
            (Packed53.rangeOne case4NBound_1053_ok)
            (Packed53.rangeSplit 1055
              (Packed53.rangeOne case4NBound_1054_ok)
              (Packed53.rangeOne case4NBound_1055_ok)))
          (Packed53.rangeSplit 1057
            (Packed53.rangeOne case4NBound_1056_ok)
            (Packed53.rangeSplit 1058
              (Packed53.rangeOne case4NBound_1057_ok)
              (Packed53.rangeOne case4NBound_1058_ok)))))))

theorem case4MRow_bind_c28 (i : ℕ) (h1 : 1014 ≤ i) (h2 : i < 1059) :
    case4MRows_28.getD (i - 1014) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1036
    (Packed53.rangeSplit 1025
      (Packed53.rangeSplit 1019
        (Packed53.rangeSplit 1016
          (Packed53.rangeSplit 1015
            (Packed53.rangeOne case4MRow_1014_bind)
            (Packed53.rangeOne case4MRow_1015_bind))
          (Packed53.rangeSplit 1017
            (Packed53.rangeOne case4MRow_1016_bind)
            (Packed53.rangeSplit 1018
              (Packed53.rangeOne case4MRow_1017_bind)
              (Packed53.rangeOne case4MRow_1018_bind))))
        (Packed53.rangeSplit 1022
          (Packed53.rangeSplit 1020
            (Packed53.rangeOne case4MRow_1019_bind)
            (Packed53.rangeSplit 1021
              (Packed53.rangeOne case4MRow_1020_bind)
              (Packed53.rangeOne case4MRow_1021_bind)))
          (Packed53.rangeSplit 1023
            (Packed53.rangeOne case4MRow_1022_bind)
            (Packed53.rangeSplit 1024
              (Packed53.rangeOne case4MRow_1023_bind)
              (Packed53.rangeOne case4MRow_1024_bind)))))
      (Packed53.rangeSplit 1030
        (Packed53.rangeSplit 1027
          (Packed53.rangeSplit 1026
            (Packed53.rangeOne case4MRow_1025_bind)
            (Packed53.rangeOne case4MRow_1026_bind))
          (Packed53.rangeSplit 1028
            (Packed53.rangeOne case4MRow_1027_bind)
            (Packed53.rangeSplit 1029
              (Packed53.rangeOne case4MRow_1028_bind)
              (Packed53.rangeOne case4MRow_1029_bind))))
        (Packed53.rangeSplit 1033
          (Packed53.rangeSplit 1031
            (Packed53.rangeOne case4MRow_1030_bind)
            (Packed53.rangeSplit 1032
              (Packed53.rangeOne case4MRow_1031_bind)
              (Packed53.rangeOne case4MRow_1032_bind)))
          (Packed53.rangeSplit 1034
            (Packed53.rangeOne case4MRow_1033_bind)
            (Packed53.rangeSplit 1035
              (Packed53.rangeOne case4MRow_1034_bind)
              (Packed53.rangeOne case4MRow_1035_bind))))))
    (Packed53.rangeSplit 1047
      (Packed53.rangeSplit 1041
        (Packed53.rangeSplit 1038
          (Packed53.rangeSplit 1037
            (Packed53.rangeOne case4MRow_1036_bind)
            (Packed53.rangeOne case4MRow_1037_bind))
          (Packed53.rangeSplit 1039
            (Packed53.rangeOne case4MRow_1038_bind)
            (Packed53.rangeSplit 1040
              (Packed53.rangeOne case4MRow_1039_bind)
              (Packed53.rangeOne case4MRow_1040_bind))))
        (Packed53.rangeSplit 1044
          (Packed53.rangeSplit 1042
            (Packed53.rangeOne case4MRow_1041_bind)
            (Packed53.rangeSplit 1043
              (Packed53.rangeOne case4MRow_1042_bind)
              (Packed53.rangeOne case4MRow_1043_bind)))
          (Packed53.rangeSplit 1045
            (Packed53.rangeOne case4MRow_1044_bind)
            (Packed53.rangeSplit 1046
              (Packed53.rangeOne case4MRow_1045_bind)
              (Packed53.rangeOne case4MRow_1046_bind)))))
      (Packed53.rangeSplit 1053
        (Packed53.rangeSplit 1050
          (Packed53.rangeSplit 1048
            (Packed53.rangeOne case4MRow_1047_bind)
            (Packed53.rangeSplit 1049
              (Packed53.rangeOne case4MRow_1048_bind)
              (Packed53.rangeOne case4MRow_1049_bind)))
          (Packed53.rangeSplit 1051
            (Packed53.rangeOne case4MRow_1050_bind)
            (Packed53.rangeSplit 1052
              (Packed53.rangeOne case4MRow_1051_bind)
              (Packed53.rangeOne case4MRow_1052_bind))))
        (Packed53.rangeSplit 1056
          (Packed53.rangeSplit 1054
            (Packed53.rangeOne case4MRow_1053_bind)
            (Packed53.rangeSplit 1055
              (Packed53.rangeOne case4MRow_1054_bind)
              (Packed53.rangeOne case4MRow_1055_bind)))
          (Packed53.rangeSplit 1057
            (Packed53.rangeOne case4MRow_1056_bind)
            (Packed53.rangeSplit 1058
              (Packed53.rangeOne case4MRow_1057_bind)
              (Packed53.rangeOne case4MRow_1058_bind)))))))

theorem case4Row_ok_c28 (i : ℕ) (h1 : 1014 ≤ i) (h2 : i < 1059) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_28.getD (i - 1014) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1036
    (Packed53.rangeSplit 1025
      (Packed53.rangeSplit 1019
        (Packed53.rangeSplit 1016
          (Packed53.rangeSplit 1015
            (Packed53.rangeOne case4Row_1014_ok)
            (Packed53.rangeOne case4Row_1015_ok))
          (Packed53.rangeSplit 1017
            (Packed53.rangeOne case4Row_1016_ok)
            (Packed53.rangeSplit 1018
              (Packed53.rangeOne case4Row_1017_ok)
              (Packed53.rangeOne case4Row_1018_ok))))
        (Packed53.rangeSplit 1022
          (Packed53.rangeSplit 1020
            (Packed53.rangeOne case4Row_1019_ok)
            (Packed53.rangeSplit 1021
              (Packed53.rangeOne case4Row_1020_ok)
              (Packed53.rangeOne case4Row_1021_ok)))
          (Packed53.rangeSplit 1023
            (Packed53.rangeOne case4Row_1022_ok)
            (Packed53.rangeSplit 1024
              (Packed53.rangeOne case4Row_1023_ok)
              (Packed53.rangeOne case4Row_1024_ok)))))
      (Packed53.rangeSplit 1030
        (Packed53.rangeSplit 1027
          (Packed53.rangeSplit 1026
            (Packed53.rangeOne case4Row_1025_ok)
            (Packed53.rangeOne case4Row_1026_ok))
          (Packed53.rangeSplit 1028
            (Packed53.rangeOne case4Row_1027_ok)
            (Packed53.rangeSplit 1029
              (Packed53.rangeOne case4Row_1028_ok)
              (Packed53.rangeOne case4Row_1029_ok))))
        (Packed53.rangeSplit 1033
          (Packed53.rangeSplit 1031
            (Packed53.rangeOne case4Row_1030_ok)
            (Packed53.rangeSplit 1032
              (Packed53.rangeOne case4Row_1031_ok)
              (Packed53.rangeOne case4Row_1032_ok)))
          (Packed53.rangeSplit 1034
            (Packed53.rangeOne case4Row_1033_ok)
            (Packed53.rangeSplit 1035
              (Packed53.rangeOne case4Row_1034_ok)
              (Packed53.rangeOne case4Row_1035_ok))))))
    (Packed53.rangeSplit 1047
      (Packed53.rangeSplit 1041
        (Packed53.rangeSplit 1038
          (Packed53.rangeSplit 1037
            (Packed53.rangeOne case4Row_1036_ok)
            (Packed53.rangeOne case4Row_1037_ok))
          (Packed53.rangeSplit 1039
            (Packed53.rangeOne case4Row_1038_ok)
            (Packed53.rangeSplit 1040
              (Packed53.rangeOne case4Row_1039_ok)
              (Packed53.rangeOne case4Row_1040_ok))))
        (Packed53.rangeSplit 1044
          (Packed53.rangeSplit 1042
            (Packed53.rangeOne case4Row_1041_ok)
            (Packed53.rangeSplit 1043
              (Packed53.rangeOne case4Row_1042_ok)
              (Packed53.rangeOne case4Row_1043_ok)))
          (Packed53.rangeSplit 1045
            (Packed53.rangeOne case4Row_1044_ok)
            (Packed53.rangeSplit 1046
              (Packed53.rangeOne case4Row_1045_ok)
              (Packed53.rangeOne case4Row_1046_ok)))))
      (Packed53.rangeSplit 1053
        (Packed53.rangeSplit 1050
          (Packed53.rangeSplit 1048
            (Packed53.rangeOne case4Row_1047_ok)
            (Packed53.rangeSplit 1049
              (Packed53.rangeOne case4Row_1048_ok)
              (Packed53.rangeOne case4Row_1049_ok)))
          (Packed53.rangeSplit 1051
            (Packed53.rangeOne case4Row_1050_ok)
            (Packed53.rangeSplit 1052
              (Packed53.rangeOne case4Row_1051_ok)
              (Packed53.rangeOne case4Row_1052_ok))))
        (Packed53.rangeSplit 1056
          (Packed53.rangeSplit 1054
            (Packed53.rangeOne case4Row_1053_ok)
            (Packed53.rangeSplit 1055
              (Packed53.rangeOne case4Row_1054_ok)
              (Packed53.rangeOne case4Row_1055_ok)))
          (Packed53.rangeSplit 1057
            (Packed53.rangeOne case4Row_1056_ok)
            (Packed53.rangeSplit 1058
              (Packed53.rangeOne case4Row_1057_ok)
              (Packed53.rangeOne case4Row_1058_ok)))))))

end Conjectures.Erdos.P931
