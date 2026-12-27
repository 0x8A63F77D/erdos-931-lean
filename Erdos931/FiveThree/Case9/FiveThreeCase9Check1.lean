module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_45 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 45 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_45_bind : case9MRow_45 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 45 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_45_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 45 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_45_ok : checkLimbsB 32 4294967296 1009 1919 45 0 (spComb 0 case9MRow_45 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_46 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 46 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_46_bind : case9MRow_46 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 46 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_46_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 46 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_46_ok : checkLimbsB 32 4294967296 1009 1919 46 0 (spComb 0 case9MRow_46 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_47 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 47 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_47_bind : case9MRow_47 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 47 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_47_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 47 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_47_ok : checkLimbsB 32 4294967296 1009 1919 47 0 (spComb 0 case9MRow_47 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_48 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 48 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_48_bind : case9MRow_48 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 48 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_48_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 48 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_48_ok : checkLimbsB 32 4294967296 1009 1919 48 0 (spComb 0 case9MRow_48 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_49 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 49 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_49_bind : case9MRow_49 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 49 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_49_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 49 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_49_ok : checkLimbsB 32 4294967296 1009 1919 49 0 (spComb 0 case9MRow_49 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_50 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 50 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_50_bind : case9MRow_50 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 50 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_50_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 50 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_50_ok : checkLimbsB 32 4294967296 1009 1919 50 0 (spComb 0 case9MRow_50 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_51 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 51 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_51_bind : case9MRow_51 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 51 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_51_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 51 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_51_ok : checkLimbsB 32 4294967296 1009 1919 51 0 (spComb 0 case9MRow_51 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_52 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 52 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_52_bind : case9MRow_52 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 52 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_52_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 52 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_52_ok : checkLimbsB 32 4294967296 1009 1919 52 0 (spComb 0 case9MRow_52 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_53 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 53 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_53_bind : case9MRow_53 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 53 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_53_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 53 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_53_ok : checkLimbsB 32 4294967296 1009 1919 53 0 (spComb 0 case9MRow_53 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_54 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 54 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_54_bind : case9MRow_54 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 54 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_54_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 54 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_54_ok : checkLimbsB 32 4294967296 1009 1919 54 0 (spComb 0 case9MRow_54 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_55 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 55 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_55_bind : case9MRow_55 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 55 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_55_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 55 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_55_ok : checkLimbsB 32 4294967296 1009 1919 55 0 (spComb 0 case9MRow_55 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_56 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 56 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_56_bind : case9MRow_56 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 56 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_56_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 56 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_56_ok : checkLimbsB 32 4294967296 1009 1919 56 0 (spComb 0 case9MRow_56 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_57 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 57 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_57_bind : case9MRow_57 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 57 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_57_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 57 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_57_ok : checkLimbsB 32 4294967296 1009 1919 57 0 (spComb 0 case9MRow_57 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_58 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 58 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_58_bind : case9MRow_58 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 58 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_58_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 58 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_58_ok : checkLimbsB 32 4294967296 1009 1919 58 0 (spComb 0 case9MRow_58 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_59 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 59 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_59_bind : case9MRow_59 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 59 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_59_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 59 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_59_ok : checkLimbsB 32 4294967296 1009 1919 59 0 (spComb 0 case9MRow_59 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_60 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 60 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_60_bind : case9MRow_60 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 60 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_60_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 60 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_60_ok : checkLimbsB 32 4294967296 1009 1919 60 0 (spComb 0 case9MRow_60 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_61 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 61 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_61_bind : case9MRow_61 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 61 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_61_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 61 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_61_ok : checkLimbsB 32 4294967296 1009 1919 61 0 (spComb 0 case9MRow_61 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_62 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 62 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_62_bind : case9MRow_62 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 62 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_62_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 62 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_62_ok : checkLimbsB 32 4294967296 1009 1919 62 0 (spComb 0 case9MRow_62 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_63 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 63 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_63_bind : case9MRow_63 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 63 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_63_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 63 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_63_ok : checkLimbsB 32 4294967296 1009 1919 63 0 (spComb 0 case9MRow_63 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_64 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 64 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_64_bind : case9MRow_64 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 64 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_64_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 64 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_64_ok : checkLimbsB 32 4294967296 1009 1919 64 0 (spComb 0 case9MRow_64 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_65 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 65 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_65_bind : case9MRow_65 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 65 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_65_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 65 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_65_ok : checkLimbsB 32 4294967296 1009 1919 65 0 (spComb 0 case9MRow_65 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_66 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 66 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_66_bind : case9MRow_66 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 66 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_66_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 66 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_66_ok : checkLimbsB 32 4294967296 1009 1919 66 0 (spComb 0 case9MRow_66 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_67 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 67 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_67_bind : case9MRow_67 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 67 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_67_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 67 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_67_ok : checkLimbsB 32 4294967296 1009 1919 67 0 (spComb 0 case9MRow_67 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_68 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 68 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_68_bind : case9MRow_68 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 68 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_68_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 68 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_68_ok : checkLimbsB 32 4294967296 1009 1919 68 0 (spComb 0 case9MRow_68 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_69 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 69 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_69_bind : case9MRow_69 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 69 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_69_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 69 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_69_ok : checkLimbsB 32 4294967296 1009 1919 69 0 (spComb 0 case9MRow_69 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_70 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 70 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_70_bind : case9MRow_70 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 70 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_70_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 70 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_70_ok : checkLimbsB 32 4294967296 1009 1919 70 0 (spComb 0 case9MRow_70 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_71 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 71 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_71_bind : case9MRow_71 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 71 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_71_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 71 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_71_ok : checkLimbsB 32 4294967296 1009 1919 71 0 (spComb 0 case9MRow_71 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_72 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 72 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_72_bind : case9MRow_72 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 72 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_72_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 72 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_72_ok : checkLimbsB 32 4294967296 1009 1919 72 0 (spComb 0 case9MRow_72 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_73 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 73 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_73_bind : case9MRow_73 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 73 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_73_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 73 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_73_ok : checkLimbsB 32 4294967296 1009 1919 73 0 (spComb 0 case9MRow_73 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_74 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 74 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_74_bind : case9MRow_74 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 74 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_74_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 74 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_74_ok : checkLimbsB 32 4294967296 1009 1919 74 0 (spComb 0 case9MRow_74 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_75 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 75 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_75_bind : case9MRow_75 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 75 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_75_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 75 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_75_ok : checkLimbsB 32 4294967296 1009 1919 75 0 (spComb 0 case9MRow_75 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_76 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 76 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_76_bind : case9MRow_76 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 76 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_76_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 76 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_76_ok : checkLimbsB 32 4294967296 1009 1919 76 0 (spComb 0 case9MRow_76 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_77 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 77 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_77_bind : case9MRow_77 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 77 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_77_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 77 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_77_ok : checkLimbsB 32 4294967296 1009 1919 77 0 (spComb 0 case9MRow_77 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_78 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 78 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_78_bind : case9MRow_78 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 78 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_78_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 78 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_78_ok : checkLimbsB 32 4294967296 1009 1919 78 0 (spComb 0 case9MRow_78 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_79 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 79 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_79_bind : case9MRow_79 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 79 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_79_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 79 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_79_ok : checkLimbsB 32 4294967296 1009 1919 79 0 (spComb 0 case9MRow_79 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_80 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 80 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_80_bind : case9MRow_80 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 80 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_80_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 80 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_80_ok : checkLimbsB 32 4294967296 1009 1919 80 0 (spComb 0 case9MRow_80 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_81 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 81 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_81_bind : case9MRow_81 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 81 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_81_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 81 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_81_ok : checkLimbsB 32 4294967296 1009 1919 81 0 (spComb 0 case9MRow_81 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_82 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 82 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_82_bind : case9MRow_82 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 82 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_82_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 82 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_82_ok : checkLimbsB 32 4294967296 1009 1919 82 0 (spComb 0 case9MRow_82 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_83 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 83 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_83_bind : case9MRow_83 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 83 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_83_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 83 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_83_ok : checkLimbsB 32 4294967296 1009 1919 83 0 (spComb 0 case9MRow_83 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_84 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 84 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_84_bind : case9MRow_84 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 84 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_84_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 84 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_84_ok : checkLimbsB 32 4294967296 1009 1919 84 0 (spComb 0 case9MRow_84 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_85 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 85 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_85_bind : case9MRow_85 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 85 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_85_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 85 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_85_ok : checkLimbsB 32 4294967296 1009 1919 85 0 (spComb 0 case9MRow_85 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_86 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 86 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_86_bind : case9MRow_86 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 86 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_86_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 86 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_86_ok : checkLimbsB 32 4294967296 1009 1919 86 0 (spComb 0 case9MRow_86 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_87 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 87 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_87_bind : case9MRow_87 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 87 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_87_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 87 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_87_ok : checkLimbsB 32 4294967296 1009 1919 87 0 (spComb 0 case9MRow_87 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_88 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 88 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_88_bind : case9MRow_88 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 88 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_88_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 88 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_88_ok : checkLimbsB 32 4294967296 1009 1919 88 0 (spComb 0 case9MRow_88 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_89 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 89 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_89_bind : case9MRow_89 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 89 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_89_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 89 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_89_ok : checkLimbsB 32 4294967296 1009 1919 89 0 (spComb 0 case9MRow_89 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
