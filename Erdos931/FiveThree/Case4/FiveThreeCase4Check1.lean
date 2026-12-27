module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_45 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 45 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_45_bind : case4MRow_45 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 45 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_45_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 45 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_45_ok : checkLimbsB 32 4294967296 1009 1664 45 0 (spComb 0 case4MRow_45 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_46 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 46 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_46_bind : case4MRow_46 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 46 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_46_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 46 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_46_ok : checkLimbsB 32 4294967296 1009 1664 46 0 (spComb 0 case4MRow_46 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_47 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 47 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_47_bind : case4MRow_47 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 47 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_47_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 47 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_47_ok : checkLimbsB 32 4294967296 1009 1664 47 0 (spComb 0 case4MRow_47 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_48 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 48 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_48_bind : case4MRow_48 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 48 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_48_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 48 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_48_ok : checkLimbsB 32 4294967296 1009 1664 48 0 (spComb 0 case4MRow_48 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_49 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 49 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_49_bind : case4MRow_49 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 49 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_49_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 49 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_49_ok : checkLimbsB 32 4294967296 1009 1664 49 0 (spComb 0 case4MRow_49 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_50 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 50 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_50_bind : case4MRow_50 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 50 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_50_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 50 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_50_ok : checkLimbsB 32 4294967296 1009 1664 50 0 (spComb 0 case4MRow_50 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_51 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 51 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_51_bind : case4MRow_51 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 51 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_51_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 51 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_51_ok : checkLimbsB 32 4294967296 1009 1664 51 0 (spComb 0 case4MRow_51 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_52 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 52 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_52_bind : case4MRow_52 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 52 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_52_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 52 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_52_ok : checkLimbsB 32 4294967296 1009 1664 52 0 (spComb 0 case4MRow_52 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_53 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 53 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_53_bind : case4MRow_53 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 53 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_53_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 53 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_53_ok : checkLimbsB 32 4294967296 1009 1664 53 0 (spComb 0 case4MRow_53 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_54 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 54 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_54_bind : case4MRow_54 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 54 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_54_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 54 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_54_ok : checkLimbsB 32 4294967296 1009 1664 54 0 (spComb 0 case4MRow_54 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_55 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 55 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_55_bind : case4MRow_55 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 55 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_55_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 55 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_55_ok : checkLimbsB 32 4294967296 1009 1664 55 0 (spComb 0 case4MRow_55 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_56 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 56 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_56_bind : case4MRow_56 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 56 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_56_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 56 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_56_ok : checkLimbsB 32 4294967296 1009 1664 56 0 (spComb 0 case4MRow_56 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_57 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 57 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_57_bind : case4MRow_57 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 57 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_57_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 57 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_57_ok : checkLimbsB 32 4294967296 1009 1664 57 0 (spComb 0 case4MRow_57 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_58 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 58 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_58_bind : case4MRow_58 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 58 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_58_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 58 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_58_ok : checkLimbsB 32 4294967296 1009 1664 58 0 (spComb 0 case4MRow_58 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_59 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 59 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_59_bind : case4MRow_59 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 59 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_59_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 59 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_59_ok : checkLimbsB 32 4294967296 1009 1664 59 0 (spComb 0 case4MRow_59 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_60 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 60 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_60_bind : case4MRow_60 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 60 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_60_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 60 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_60_ok : checkLimbsB 32 4294967296 1009 1664 60 0 (spComb 0 case4MRow_60 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_61 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 61 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_61_bind : case4MRow_61 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 61 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_61_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 61 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_61_ok : checkLimbsB 32 4294967296 1009 1664 61 0 (spComb 0 case4MRow_61 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_62 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 62 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_62_bind : case4MRow_62 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 62 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_62_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 62 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_62_ok : checkLimbsB 32 4294967296 1009 1664 62 0 (spComb 0 case4MRow_62 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_63 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 63 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_63_bind : case4MRow_63 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 63 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_63_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 63 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_63_ok : checkLimbsB 32 4294967296 1009 1664 63 0 (spComb 0 case4MRow_63 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_64 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 64 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_64_bind : case4MRow_64 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 64 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_64_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 64 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_64_ok : checkLimbsB 32 4294967296 1009 1664 64 0 (spComb 0 case4MRow_64 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_65 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 65 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_65_bind : case4MRow_65 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 65 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_65_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 65 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_65_ok : checkLimbsB 32 4294967296 1009 1664 65 0 (spComb 0 case4MRow_65 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_66 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 66 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_66_bind : case4MRow_66 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 66 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_66_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 66 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_66_ok : checkLimbsB 32 4294967296 1009 1664 66 0 (spComb 0 case4MRow_66 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_67 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 67 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_67_bind : case4MRow_67 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 67 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_67_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 67 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_67_ok : checkLimbsB 32 4294967296 1009 1664 67 0 (spComb 0 case4MRow_67 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_68 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 68 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_68_bind : case4MRow_68 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 68 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_68_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 68 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_68_ok : checkLimbsB 32 4294967296 1009 1664 68 0 (spComb 0 case4MRow_68 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_69 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 69 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_69_bind : case4MRow_69 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 69 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_69_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 69 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_69_ok : checkLimbsB 32 4294967296 1009 1664 69 0 (spComb 0 case4MRow_69 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_70 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 70 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_70_bind : case4MRow_70 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 70 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_70_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 70 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_70_ok : checkLimbsB 32 4294967296 1009 1664 70 0 (spComb 0 case4MRow_70 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_71 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 71 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_71_bind : case4MRow_71 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 71 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_71_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 71 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_71_ok : checkLimbsB 32 4294967296 1009 1664 71 0 (spComb 0 case4MRow_71 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_72 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 72 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_72_bind : case4MRow_72 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 72 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_72_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 72 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_72_ok : checkLimbsB 32 4294967296 1009 1664 72 0 (spComb 0 case4MRow_72 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_73 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 73 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_73_bind : case4MRow_73 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 73 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_73_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 73 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_73_ok : checkLimbsB 32 4294967296 1009 1664 73 0 (spComb 0 case4MRow_73 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_74 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 74 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_74_bind : case4MRow_74 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 74 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_74_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 74 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_74_ok : checkLimbsB 32 4294967296 1009 1664 74 0 (spComb 0 case4MRow_74 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_75 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 75 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_75_bind : case4MRow_75 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 75 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_75_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 75 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_75_ok : checkLimbsB 32 4294967296 1009 1664 75 0 (spComb 0 case4MRow_75 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_76 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 76 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_76_bind : case4MRow_76 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 76 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_76_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 76 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_76_ok : checkLimbsB 32 4294967296 1009 1664 76 0 (spComb 0 case4MRow_76 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_77 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 77 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_77_bind : case4MRow_77 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 77 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_77_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 77 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_77_ok : checkLimbsB 32 4294967296 1009 1664 77 0 (spComb 0 case4MRow_77 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_78 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 78 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_78_bind : case4MRow_78 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 78 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_78_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 78 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_78_ok : checkLimbsB 32 4294967296 1009 1664 78 0 (spComb 0 case4MRow_78 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_79 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 79 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_79_bind : case4MRow_79 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 79 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_79_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 79 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_79_ok : checkLimbsB 32 4294967296 1009 1664 79 0 (spComb 0 case4MRow_79 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_80 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 80 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_80_bind : case4MRow_80 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 80 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_80_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 80 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_80_ok : checkLimbsB 32 4294967296 1009 1664 80 0 (spComb 0 case4MRow_80 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_81 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 81 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_81_bind : case4MRow_81 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 81 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_81_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 81 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_81_ok : checkLimbsB 32 4294967296 1009 1664 81 0 (spComb 0 case4MRow_81 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_82 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 82 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_82_bind : case4MRow_82 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 82 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_82_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 82 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_82_ok : checkLimbsB 32 4294967296 1009 1664 82 0 (spComb 0 case4MRow_82 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_83 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 83 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_83_bind : case4MRow_83 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 83 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_83_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 83 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_83_ok : checkLimbsB 32 4294967296 1009 1664 83 0 (spComb 0 case4MRow_83 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_84 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 84 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_84_bind : case4MRow_84 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 84 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_84_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 84 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_84_ok : checkLimbsB 32 4294967296 1009 1664 84 0 (spComb 0 case4MRow_84 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_85 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 85 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_85_bind : case4MRow_85 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 85 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_85_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 85 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_85_ok : checkLimbsB 32 4294967296 1009 1664 85 0 (spComb 0 case4MRow_85 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_86 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 86 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_86_bind : case4MRow_86 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 86 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_86_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 86 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_86_ok : checkLimbsB 32 4294967296 1009 1664 86 0 (spComb 0 case4MRow_86 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_87 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 87 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_87_bind : case4MRow_87 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 87 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_87_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 87 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_87_ok : checkLimbsB 32 4294967296 1009 1664 87 0 (spComb 0 case4MRow_87 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_88 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 88 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_88_bind : case4MRow_88 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 88 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_88_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 88 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_88_ok : checkLimbsB 32 4294967296 1009 1664 88 0 (spComb 0 case4MRow_88 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_89 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 89 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_89_bind : case4MRow_89 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 89 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_89_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 89 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_89_ok : checkLimbsB 32 4294967296 1009 1664 89 0 (spComb 0 case4MRow_89 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_1 : List (List ℕ) := [
  case4MRow_45, case4MRow_46, case4MRow_47, case4MRow_48, case4MRow_49, case4MRow_50, case4MRow_51, case4MRow_52,
  case4MRow_53, case4MRow_54, case4MRow_55, case4MRow_56, case4MRow_57, case4MRow_58, case4MRow_59, case4MRow_60,
  case4MRow_61, case4MRow_62, case4MRow_63, case4MRow_64, case4MRow_65, case4MRow_66, case4MRow_67, case4MRow_68,
  case4MRow_69, case4MRow_70, case4MRow_71, case4MRow_72, case4MRow_73, case4MRow_74, case4MRow_75, case4MRow_76,
  case4MRow_77, case4MRow_78, case4MRow_79, case4MRow_80, case4MRow_81, case4MRow_82, case4MRow_83, case4MRow_84,
  case4MRow_85, case4MRow_86, case4MRow_87, case4MRow_88, case4MRow_89
]
theorem case4MRows_1_len : case4MRows_1.length = 45 := by simp only [case4MRows_1, List.length_cons, List.length_nil]

theorem case4NBound_c1 (i : ℕ) (h1 : 45 ≤ i) (h2 : i < 90) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 67
    (Packed53.rangeSplit 56
      (Packed53.rangeSplit 50
        (Packed53.rangeSplit 47
          (Packed53.rangeSplit 46
            (Packed53.rangeOne case4NBound_45_ok)
            (Packed53.rangeOne case4NBound_46_ok))
          (Packed53.rangeSplit 48
            (Packed53.rangeOne case4NBound_47_ok)
            (Packed53.rangeSplit 49
              (Packed53.rangeOne case4NBound_48_ok)
              (Packed53.rangeOne case4NBound_49_ok))))
        (Packed53.rangeSplit 53
          (Packed53.rangeSplit 51
            (Packed53.rangeOne case4NBound_50_ok)
            (Packed53.rangeSplit 52
              (Packed53.rangeOne case4NBound_51_ok)
              (Packed53.rangeOne case4NBound_52_ok)))
          (Packed53.rangeSplit 54
            (Packed53.rangeOne case4NBound_53_ok)
            (Packed53.rangeSplit 55
              (Packed53.rangeOne case4NBound_54_ok)
              (Packed53.rangeOne case4NBound_55_ok)))))
      (Packed53.rangeSplit 61
        (Packed53.rangeSplit 58
          (Packed53.rangeSplit 57
            (Packed53.rangeOne case4NBound_56_ok)
            (Packed53.rangeOne case4NBound_57_ok))
          (Packed53.rangeSplit 59
            (Packed53.rangeOne case4NBound_58_ok)
            (Packed53.rangeSplit 60
              (Packed53.rangeOne case4NBound_59_ok)
              (Packed53.rangeOne case4NBound_60_ok))))
        (Packed53.rangeSplit 64
          (Packed53.rangeSplit 62
            (Packed53.rangeOne case4NBound_61_ok)
            (Packed53.rangeSplit 63
              (Packed53.rangeOne case4NBound_62_ok)
              (Packed53.rangeOne case4NBound_63_ok)))
          (Packed53.rangeSplit 65
            (Packed53.rangeOne case4NBound_64_ok)
            (Packed53.rangeSplit 66
              (Packed53.rangeOne case4NBound_65_ok)
              (Packed53.rangeOne case4NBound_66_ok))))))
    (Packed53.rangeSplit 78
      (Packed53.rangeSplit 72
        (Packed53.rangeSplit 69
          (Packed53.rangeSplit 68
            (Packed53.rangeOne case4NBound_67_ok)
            (Packed53.rangeOne case4NBound_68_ok))
          (Packed53.rangeSplit 70
            (Packed53.rangeOne case4NBound_69_ok)
            (Packed53.rangeSplit 71
              (Packed53.rangeOne case4NBound_70_ok)
              (Packed53.rangeOne case4NBound_71_ok))))
        (Packed53.rangeSplit 75
          (Packed53.rangeSplit 73
            (Packed53.rangeOne case4NBound_72_ok)
            (Packed53.rangeSplit 74
              (Packed53.rangeOne case4NBound_73_ok)
              (Packed53.rangeOne case4NBound_74_ok)))
          (Packed53.rangeSplit 76
            (Packed53.rangeOne case4NBound_75_ok)
            (Packed53.rangeSplit 77
              (Packed53.rangeOne case4NBound_76_ok)
              (Packed53.rangeOne case4NBound_77_ok)))))
      (Packed53.rangeSplit 84
        (Packed53.rangeSplit 81
          (Packed53.rangeSplit 79
            (Packed53.rangeOne case4NBound_78_ok)
            (Packed53.rangeSplit 80
              (Packed53.rangeOne case4NBound_79_ok)
              (Packed53.rangeOne case4NBound_80_ok)))
          (Packed53.rangeSplit 82
            (Packed53.rangeOne case4NBound_81_ok)
            (Packed53.rangeSplit 83
              (Packed53.rangeOne case4NBound_82_ok)
              (Packed53.rangeOne case4NBound_83_ok))))
        (Packed53.rangeSplit 87
          (Packed53.rangeSplit 85
            (Packed53.rangeOne case4NBound_84_ok)
            (Packed53.rangeSplit 86
              (Packed53.rangeOne case4NBound_85_ok)
              (Packed53.rangeOne case4NBound_86_ok)))
          (Packed53.rangeSplit 88
            (Packed53.rangeOne case4NBound_87_ok)
            (Packed53.rangeSplit 89
              (Packed53.rangeOne case4NBound_88_ok)
              (Packed53.rangeOne case4NBound_89_ok)))))))

theorem case4MRow_bind_c1 (i : ℕ) (h1 : 45 ≤ i) (h2 : i < 90) :
    case4MRows_1.getD (i - 45) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 67
    (Packed53.rangeSplit 56
      (Packed53.rangeSplit 50
        (Packed53.rangeSplit 47
          (Packed53.rangeSplit 46
            (Packed53.rangeOne case4MRow_45_bind)
            (Packed53.rangeOne case4MRow_46_bind))
          (Packed53.rangeSplit 48
            (Packed53.rangeOne case4MRow_47_bind)
            (Packed53.rangeSplit 49
              (Packed53.rangeOne case4MRow_48_bind)
              (Packed53.rangeOne case4MRow_49_bind))))
        (Packed53.rangeSplit 53
          (Packed53.rangeSplit 51
            (Packed53.rangeOne case4MRow_50_bind)
            (Packed53.rangeSplit 52
              (Packed53.rangeOne case4MRow_51_bind)
              (Packed53.rangeOne case4MRow_52_bind)))
          (Packed53.rangeSplit 54
            (Packed53.rangeOne case4MRow_53_bind)
            (Packed53.rangeSplit 55
              (Packed53.rangeOne case4MRow_54_bind)
              (Packed53.rangeOne case4MRow_55_bind)))))
      (Packed53.rangeSplit 61
        (Packed53.rangeSplit 58
          (Packed53.rangeSplit 57
            (Packed53.rangeOne case4MRow_56_bind)
            (Packed53.rangeOne case4MRow_57_bind))
          (Packed53.rangeSplit 59
            (Packed53.rangeOne case4MRow_58_bind)
            (Packed53.rangeSplit 60
              (Packed53.rangeOne case4MRow_59_bind)
              (Packed53.rangeOne case4MRow_60_bind))))
        (Packed53.rangeSplit 64
          (Packed53.rangeSplit 62
            (Packed53.rangeOne case4MRow_61_bind)
            (Packed53.rangeSplit 63
              (Packed53.rangeOne case4MRow_62_bind)
              (Packed53.rangeOne case4MRow_63_bind)))
          (Packed53.rangeSplit 65
            (Packed53.rangeOne case4MRow_64_bind)
            (Packed53.rangeSplit 66
              (Packed53.rangeOne case4MRow_65_bind)
              (Packed53.rangeOne case4MRow_66_bind))))))
    (Packed53.rangeSplit 78
      (Packed53.rangeSplit 72
        (Packed53.rangeSplit 69
          (Packed53.rangeSplit 68
            (Packed53.rangeOne case4MRow_67_bind)
            (Packed53.rangeOne case4MRow_68_bind))
          (Packed53.rangeSplit 70
            (Packed53.rangeOne case4MRow_69_bind)
            (Packed53.rangeSplit 71
              (Packed53.rangeOne case4MRow_70_bind)
              (Packed53.rangeOne case4MRow_71_bind))))
        (Packed53.rangeSplit 75
          (Packed53.rangeSplit 73
            (Packed53.rangeOne case4MRow_72_bind)
            (Packed53.rangeSplit 74
              (Packed53.rangeOne case4MRow_73_bind)
              (Packed53.rangeOne case4MRow_74_bind)))
          (Packed53.rangeSplit 76
            (Packed53.rangeOne case4MRow_75_bind)
            (Packed53.rangeSplit 77
              (Packed53.rangeOne case4MRow_76_bind)
              (Packed53.rangeOne case4MRow_77_bind)))))
      (Packed53.rangeSplit 84
        (Packed53.rangeSplit 81
          (Packed53.rangeSplit 79
            (Packed53.rangeOne case4MRow_78_bind)
            (Packed53.rangeSplit 80
              (Packed53.rangeOne case4MRow_79_bind)
              (Packed53.rangeOne case4MRow_80_bind)))
          (Packed53.rangeSplit 82
            (Packed53.rangeOne case4MRow_81_bind)
            (Packed53.rangeSplit 83
              (Packed53.rangeOne case4MRow_82_bind)
              (Packed53.rangeOne case4MRow_83_bind))))
        (Packed53.rangeSplit 87
          (Packed53.rangeSplit 85
            (Packed53.rangeOne case4MRow_84_bind)
            (Packed53.rangeSplit 86
              (Packed53.rangeOne case4MRow_85_bind)
              (Packed53.rangeOne case4MRow_86_bind)))
          (Packed53.rangeSplit 88
            (Packed53.rangeOne case4MRow_87_bind)
            (Packed53.rangeSplit 89
              (Packed53.rangeOne case4MRow_88_bind)
              (Packed53.rangeOne case4MRow_89_bind)))))))

theorem case4Row_ok_c1 (i : ℕ) (h1 : 45 ≤ i) (h2 : i < 90) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_1.getD (i - 45) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 67
    (Packed53.rangeSplit 56
      (Packed53.rangeSplit 50
        (Packed53.rangeSplit 47
          (Packed53.rangeSplit 46
            (Packed53.rangeOne case4Row_45_ok)
            (Packed53.rangeOne case4Row_46_ok))
          (Packed53.rangeSplit 48
            (Packed53.rangeOne case4Row_47_ok)
            (Packed53.rangeSplit 49
              (Packed53.rangeOne case4Row_48_ok)
              (Packed53.rangeOne case4Row_49_ok))))
        (Packed53.rangeSplit 53
          (Packed53.rangeSplit 51
            (Packed53.rangeOne case4Row_50_ok)
            (Packed53.rangeSplit 52
              (Packed53.rangeOne case4Row_51_ok)
              (Packed53.rangeOne case4Row_52_ok)))
          (Packed53.rangeSplit 54
            (Packed53.rangeOne case4Row_53_ok)
            (Packed53.rangeSplit 55
              (Packed53.rangeOne case4Row_54_ok)
              (Packed53.rangeOne case4Row_55_ok)))))
      (Packed53.rangeSplit 61
        (Packed53.rangeSplit 58
          (Packed53.rangeSplit 57
            (Packed53.rangeOne case4Row_56_ok)
            (Packed53.rangeOne case4Row_57_ok))
          (Packed53.rangeSplit 59
            (Packed53.rangeOne case4Row_58_ok)
            (Packed53.rangeSplit 60
              (Packed53.rangeOne case4Row_59_ok)
              (Packed53.rangeOne case4Row_60_ok))))
        (Packed53.rangeSplit 64
          (Packed53.rangeSplit 62
            (Packed53.rangeOne case4Row_61_ok)
            (Packed53.rangeSplit 63
              (Packed53.rangeOne case4Row_62_ok)
              (Packed53.rangeOne case4Row_63_ok)))
          (Packed53.rangeSplit 65
            (Packed53.rangeOne case4Row_64_ok)
            (Packed53.rangeSplit 66
              (Packed53.rangeOne case4Row_65_ok)
              (Packed53.rangeOne case4Row_66_ok))))))
    (Packed53.rangeSplit 78
      (Packed53.rangeSplit 72
        (Packed53.rangeSplit 69
          (Packed53.rangeSplit 68
            (Packed53.rangeOne case4Row_67_ok)
            (Packed53.rangeOne case4Row_68_ok))
          (Packed53.rangeSplit 70
            (Packed53.rangeOne case4Row_69_ok)
            (Packed53.rangeSplit 71
              (Packed53.rangeOne case4Row_70_ok)
              (Packed53.rangeOne case4Row_71_ok))))
        (Packed53.rangeSplit 75
          (Packed53.rangeSplit 73
            (Packed53.rangeOne case4Row_72_ok)
            (Packed53.rangeSplit 74
              (Packed53.rangeOne case4Row_73_ok)
              (Packed53.rangeOne case4Row_74_ok)))
          (Packed53.rangeSplit 76
            (Packed53.rangeOne case4Row_75_ok)
            (Packed53.rangeSplit 77
              (Packed53.rangeOne case4Row_76_ok)
              (Packed53.rangeOne case4Row_77_ok)))))
      (Packed53.rangeSplit 84
        (Packed53.rangeSplit 81
          (Packed53.rangeSplit 79
            (Packed53.rangeOne case4Row_78_ok)
            (Packed53.rangeSplit 80
              (Packed53.rangeOne case4Row_79_ok)
              (Packed53.rangeOne case4Row_80_ok)))
          (Packed53.rangeSplit 82
            (Packed53.rangeOne case4Row_81_ok)
            (Packed53.rangeSplit 83
              (Packed53.rangeOne case4Row_82_ok)
              (Packed53.rangeOne case4Row_83_ok))))
        (Packed53.rangeSplit 87
          (Packed53.rangeSplit 85
            (Packed53.rangeOne case4Row_84_ok)
            (Packed53.rangeSplit 86
              (Packed53.rangeOne case4Row_85_ok)
              (Packed53.rangeOne case4Row_86_ok)))
          (Packed53.rangeSplit 88
            (Packed53.rangeOne case4Row_87_ok)
            (Packed53.rangeSplit 89
              (Packed53.rangeOne case4Row_88_ok)
              (Packed53.rangeOne case4Row_89_ok)))))))

end Conjectures.Erdos.P931
