module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_45 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 45 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_45_bind : case6MRow_45 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 45 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_45_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 45 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_45_ok : checkLimbsB 32 4294967296 1009 1601 45 0 (spComb 0 case6MRow_45 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_46 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 46 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_46_bind : case6MRow_46 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 46 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_46_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 46 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_46_ok : checkLimbsB 32 4294967296 1009 1601 46 0 (spComb 0 case6MRow_46 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_47 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 47 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_47_bind : case6MRow_47 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 47 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_47_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 47 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_47_ok : checkLimbsB 32 4294967296 1009 1601 47 0 (spComb 0 case6MRow_47 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_48 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 48 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_48_bind : case6MRow_48 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 48 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_48_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 48 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_48_ok : checkLimbsB 32 4294967296 1009 1601 48 0 (spComb 0 case6MRow_48 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_49 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 49 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_49_bind : case6MRow_49 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 49 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_49_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 49 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_49_ok : checkLimbsB 32 4294967296 1009 1601 49 0 (spComb 0 case6MRow_49 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_50 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 50 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_50_bind : case6MRow_50 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 50 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_50_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 50 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_50_ok : checkLimbsB 32 4294967296 1009 1601 50 0 (spComb 0 case6MRow_50 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_51 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 51 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_51_bind : case6MRow_51 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 51 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_51_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 51 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_51_ok : checkLimbsB 32 4294967296 1009 1601 51 0 (spComb 0 case6MRow_51 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_52 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 52 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_52_bind : case6MRow_52 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 52 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_52_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 52 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_52_ok : checkLimbsB 32 4294967296 1009 1601 52 0 (spComb 0 case6MRow_52 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_53 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 53 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_53_bind : case6MRow_53 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 53 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_53_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 53 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_53_ok : checkLimbsB 32 4294967296 1009 1601 53 0 (spComb 0 case6MRow_53 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_54 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 54 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_54_bind : case6MRow_54 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 54 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_54_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 54 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_54_ok : checkLimbsB 32 4294967296 1009 1601 54 0 (spComb 0 case6MRow_54 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_55 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 55 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_55_bind : case6MRow_55 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 55 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_55_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 55 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_55_ok : checkLimbsB 32 4294967296 1009 1601 55 0 (spComb 0 case6MRow_55 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_56 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 56 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_56_bind : case6MRow_56 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 56 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_56_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 56 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_56_ok : checkLimbsB 32 4294967296 1009 1601 56 0 (spComb 0 case6MRow_56 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_57 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 57 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_57_bind : case6MRow_57 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 57 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_57_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 57 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_57_ok : checkLimbsB 32 4294967296 1009 1601 57 0 (spComb 0 case6MRow_57 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_58 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 58 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_58_bind : case6MRow_58 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 58 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_58_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 58 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_58_ok : checkLimbsB 32 4294967296 1009 1601 58 0 (spComb 0 case6MRow_58 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_59 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 59 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_59_bind : case6MRow_59 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 59 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_59_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 59 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_59_ok : checkLimbsB 32 4294967296 1009 1601 59 0 (spComb 0 case6MRow_59 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_60 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 60 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_60_bind : case6MRow_60 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 60 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_60_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 60 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_60_ok : checkLimbsB 32 4294967296 1009 1601 60 0 (spComb 0 case6MRow_60 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_61 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 61 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_61_bind : case6MRow_61 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 61 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_61_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 61 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_61_ok : checkLimbsB 32 4294967296 1009 1601 61 0 (spComb 0 case6MRow_61 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_62 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 62 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_62_bind : case6MRow_62 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 62 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_62_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 62 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_62_ok : checkLimbsB 32 4294967296 1009 1601 62 0 (spComb 0 case6MRow_62 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_63 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 63 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_63_bind : case6MRow_63 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 63 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_63_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 63 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_63_ok : checkLimbsB 32 4294967296 1009 1601 63 0 (spComb 0 case6MRow_63 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_64 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 64 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_64_bind : case6MRow_64 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 64 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_64_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 64 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_64_ok : checkLimbsB 32 4294967296 1009 1601 64 0 (spComb 0 case6MRow_64 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_65 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 65 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_65_bind : case6MRow_65 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 65 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_65_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 65 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_65_ok : checkLimbsB 32 4294967296 1009 1601 65 0 (spComb 0 case6MRow_65 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_66 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 66 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_66_bind : case6MRow_66 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 66 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_66_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 66 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_66_ok : checkLimbsB 32 4294967296 1009 1601 66 0 (spComb 0 case6MRow_66 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_67 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 67 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_67_bind : case6MRow_67 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 67 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_67_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 67 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_67_ok : checkLimbsB 32 4294967296 1009 1601 67 0 (spComb 0 case6MRow_67 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_68 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 68 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_68_bind : case6MRow_68 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 68 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_68_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 68 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_68_ok : checkLimbsB 32 4294967296 1009 1601 68 0 (spComb 0 case6MRow_68 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_69 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 69 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_69_bind : case6MRow_69 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 69 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_69_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 69 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_69_ok : checkLimbsB 32 4294967296 1009 1601 69 0 (spComb 0 case6MRow_69 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_70 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 70 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_70_bind : case6MRow_70 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 70 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_70_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 70 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_70_ok : checkLimbsB 32 4294967296 1009 1601 70 0 (spComb 0 case6MRow_70 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_71 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 71 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_71_bind : case6MRow_71 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 71 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_71_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 71 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_71_ok : checkLimbsB 32 4294967296 1009 1601 71 0 (spComb 0 case6MRow_71 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_72 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 72 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_72_bind : case6MRow_72 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 72 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_72_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 72 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_72_ok : checkLimbsB 32 4294967296 1009 1601 72 0 (spComb 0 case6MRow_72 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_73 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 73 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_73_bind : case6MRow_73 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 73 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_73_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 73 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_73_ok : checkLimbsB 32 4294967296 1009 1601 73 0 (spComb 0 case6MRow_73 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_74 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 74 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_74_bind : case6MRow_74 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 74 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_74_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 74 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_74_ok : checkLimbsB 32 4294967296 1009 1601 74 0 (spComb 0 case6MRow_74 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_75 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 75 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_75_bind : case6MRow_75 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 75 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_75_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 75 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_75_ok : checkLimbsB 32 4294967296 1009 1601 75 0 (spComb 0 case6MRow_75 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_76 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 76 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_76_bind : case6MRow_76 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 76 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_76_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 76 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_76_ok : checkLimbsB 32 4294967296 1009 1601 76 0 (spComb 0 case6MRow_76 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_77 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 77 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_77_bind : case6MRow_77 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 77 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_77_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 77 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_77_ok : checkLimbsB 32 4294967296 1009 1601 77 0 (spComb 0 case6MRow_77 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_78 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 78 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_78_bind : case6MRow_78 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 78 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_78_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 78 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_78_ok : checkLimbsB 32 4294967296 1009 1601 78 0 (spComb 0 case6MRow_78 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_79 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 79 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_79_bind : case6MRow_79 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 79 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_79_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 79 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_79_ok : checkLimbsB 32 4294967296 1009 1601 79 0 (spComb 0 case6MRow_79 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_80 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 80 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_80_bind : case6MRow_80 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 80 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_80_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 80 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_80_ok : checkLimbsB 32 4294967296 1009 1601 80 0 (spComb 0 case6MRow_80 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_81 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 81 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_81_bind : case6MRow_81 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 81 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_81_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 81 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_81_ok : checkLimbsB 32 4294967296 1009 1601 81 0 (spComb 0 case6MRow_81 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_82 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 82 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_82_bind : case6MRow_82 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 82 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_82_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 82 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_82_ok : checkLimbsB 32 4294967296 1009 1601 82 0 (spComb 0 case6MRow_82 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_83 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 83 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_83_bind : case6MRow_83 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 83 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_83_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 83 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_83_ok : checkLimbsB 32 4294967296 1009 1601 83 0 (spComb 0 case6MRow_83 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_84 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 84 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_84_bind : case6MRow_84 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 84 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_84_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 84 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_84_ok : checkLimbsB 32 4294967296 1009 1601 84 0 (spComb 0 case6MRow_84 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_85 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 85 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_85_bind : case6MRow_85 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 85 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_85_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 85 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_85_ok : checkLimbsB 32 4294967296 1009 1601 85 0 (spComb 0 case6MRow_85 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_86 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 86 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_86_bind : case6MRow_86 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 86 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_86_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 86 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_86_ok : checkLimbsB 32 4294967296 1009 1601 86 0 (spComb 0 case6MRow_86 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_87 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 87 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_87_bind : case6MRow_87 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 87 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_87_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 87 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_87_ok : checkLimbsB 32 4294967296 1009 1601 87 0 (spComb 0 case6MRow_87 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_88 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 88 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_88_bind : case6MRow_88 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 88 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_88_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 88 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_88_ok : checkLimbsB 32 4294967296 1009 1601 88 0 (spComb 0 case6MRow_88 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_89 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 89 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_89_bind : case6MRow_89 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 89 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_89_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 89 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_89_ok : checkLimbsB 32 4294967296 1009 1601 89 0 (spComb 0 case6MRow_89 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_1 : List (List ℕ) := [
  case6MRow_45, case6MRow_46, case6MRow_47, case6MRow_48, case6MRow_49, case6MRow_50, case6MRow_51, case6MRow_52,
  case6MRow_53, case6MRow_54, case6MRow_55, case6MRow_56, case6MRow_57, case6MRow_58, case6MRow_59, case6MRow_60,
  case6MRow_61, case6MRow_62, case6MRow_63, case6MRow_64, case6MRow_65, case6MRow_66, case6MRow_67, case6MRow_68,
  case6MRow_69, case6MRow_70, case6MRow_71, case6MRow_72, case6MRow_73, case6MRow_74, case6MRow_75, case6MRow_76,
  case6MRow_77, case6MRow_78, case6MRow_79, case6MRow_80, case6MRow_81, case6MRow_82, case6MRow_83, case6MRow_84,
  case6MRow_85, case6MRow_86, case6MRow_87, case6MRow_88, case6MRow_89
]
theorem case6MRows_1_len : case6MRows_1.length = 45 := by simp only [case6MRows_1, List.length_cons, List.length_nil]

theorem case6NBound_c1 (i : ℕ) (h1 : 45 ≤ i) (h2 : i < 90) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 67
    (Packed53.rangeSplit 56
      (Packed53.rangeSplit 50
        (Packed53.rangeSplit 47
          (Packed53.rangeSplit 46
            (Packed53.rangeOne case6NBound_45_ok)
            (Packed53.rangeOne case6NBound_46_ok))
          (Packed53.rangeSplit 48
            (Packed53.rangeOne case6NBound_47_ok)
            (Packed53.rangeSplit 49
              (Packed53.rangeOne case6NBound_48_ok)
              (Packed53.rangeOne case6NBound_49_ok))))
        (Packed53.rangeSplit 53
          (Packed53.rangeSplit 51
            (Packed53.rangeOne case6NBound_50_ok)
            (Packed53.rangeSplit 52
              (Packed53.rangeOne case6NBound_51_ok)
              (Packed53.rangeOne case6NBound_52_ok)))
          (Packed53.rangeSplit 54
            (Packed53.rangeOne case6NBound_53_ok)
            (Packed53.rangeSplit 55
              (Packed53.rangeOne case6NBound_54_ok)
              (Packed53.rangeOne case6NBound_55_ok)))))
      (Packed53.rangeSplit 61
        (Packed53.rangeSplit 58
          (Packed53.rangeSplit 57
            (Packed53.rangeOne case6NBound_56_ok)
            (Packed53.rangeOne case6NBound_57_ok))
          (Packed53.rangeSplit 59
            (Packed53.rangeOne case6NBound_58_ok)
            (Packed53.rangeSplit 60
              (Packed53.rangeOne case6NBound_59_ok)
              (Packed53.rangeOne case6NBound_60_ok))))
        (Packed53.rangeSplit 64
          (Packed53.rangeSplit 62
            (Packed53.rangeOne case6NBound_61_ok)
            (Packed53.rangeSplit 63
              (Packed53.rangeOne case6NBound_62_ok)
              (Packed53.rangeOne case6NBound_63_ok)))
          (Packed53.rangeSplit 65
            (Packed53.rangeOne case6NBound_64_ok)
            (Packed53.rangeSplit 66
              (Packed53.rangeOne case6NBound_65_ok)
              (Packed53.rangeOne case6NBound_66_ok))))))
    (Packed53.rangeSplit 78
      (Packed53.rangeSplit 72
        (Packed53.rangeSplit 69
          (Packed53.rangeSplit 68
            (Packed53.rangeOne case6NBound_67_ok)
            (Packed53.rangeOne case6NBound_68_ok))
          (Packed53.rangeSplit 70
            (Packed53.rangeOne case6NBound_69_ok)
            (Packed53.rangeSplit 71
              (Packed53.rangeOne case6NBound_70_ok)
              (Packed53.rangeOne case6NBound_71_ok))))
        (Packed53.rangeSplit 75
          (Packed53.rangeSplit 73
            (Packed53.rangeOne case6NBound_72_ok)
            (Packed53.rangeSplit 74
              (Packed53.rangeOne case6NBound_73_ok)
              (Packed53.rangeOne case6NBound_74_ok)))
          (Packed53.rangeSplit 76
            (Packed53.rangeOne case6NBound_75_ok)
            (Packed53.rangeSplit 77
              (Packed53.rangeOne case6NBound_76_ok)
              (Packed53.rangeOne case6NBound_77_ok)))))
      (Packed53.rangeSplit 84
        (Packed53.rangeSplit 81
          (Packed53.rangeSplit 79
            (Packed53.rangeOne case6NBound_78_ok)
            (Packed53.rangeSplit 80
              (Packed53.rangeOne case6NBound_79_ok)
              (Packed53.rangeOne case6NBound_80_ok)))
          (Packed53.rangeSplit 82
            (Packed53.rangeOne case6NBound_81_ok)
            (Packed53.rangeSplit 83
              (Packed53.rangeOne case6NBound_82_ok)
              (Packed53.rangeOne case6NBound_83_ok))))
        (Packed53.rangeSplit 87
          (Packed53.rangeSplit 85
            (Packed53.rangeOne case6NBound_84_ok)
            (Packed53.rangeSplit 86
              (Packed53.rangeOne case6NBound_85_ok)
              (Packed53.rangeOne case6NBound_86_ok)))
          (Packed53.rangeSplit 88
            (Packed53.rangeOne case6NBound_87_ok)
            (Packed53.rangeSplit 89
              (Packed53.rangeOne case6NBound_88_ok)
              (Packed53.rangeOne case6NBound_89_ok)))))))

theorem case6MRow_bind_c1 (i : ℕ) (h1 : 45 ≤ i) (h2 : i < 90) :
    case6MRows_1.getD (i - 45) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 67
    (Packed53.rangeSplit 56
      (Packed53.rangeSplit 50
        (Packed53.rangeSplit 47
          (Packed53.rangeSplit 46
            (Packed53.rangeOne case6MRow_45_bind)
            (Packed53.rangeOne case6MRow_46_bind))
          (Packed53.rangeSplit 48
            (Packed53.rangeOne case6MRow_47_bind)
            (Packed53.rangeSplit 49
              (Packed53.rangeOne case6MRow_48_bind)
              (Packed53.rangeOne case6MRow_49_bind))))
        (Packed53.rangeSplit 53
          (Packed53.rangeSplit 51
            (Packed53.rangeOne case6MRow_50_bind)
            (Packed53.rangeSplit 52
              (Packed53.rangeOne case6MRow_51_bind)
              (Packed53.rangeOne case6MRow_52_bind)))
          (Packed53.rangeSplit 54
            (Packed53.rangeOne case6MRow_53_bind)
            (Packed53.rangeSplit 55
              (Packed53.rangeOne case6MRow_54_bind)
              (Packed53.rangeOne case6MRow_55_bind)))))
      (Packed53.rangeSplit 61
        (Packed53.rangeSplit 58
          (Packed53.rangeSplit 57
            (Packed53.rangeOne case6MRow_56_bind)
            (Packed53.rangeOne case6MRow_57_bind))
          (Packed53.rangeSplit 59
            (Packed53.rangeOne case6MRow_58_bind)
            (Packed53.rangeSplit 60
              (Packed53.rangeOne case6MRow_59_bind)
              (Packed53.rangeOne case6MRow_60_bind))))
        (Packed53.rangeSplit 64
          (Packed53.rangeSplit 62
            (Packed53.rangeOne case6MRow_61_bind)
            (Packed53.rangeSplit 63
              (Packed53.rangeOne case6MRow_62_bind)
              (Packed53.rangeOne case6MRow_63_bind)))
          (Packed53.rangeSplit 65
            (Packed53.rangeOne case6MRow_64_bind)
            (Packed53.rangeSplit 66
              (Packed53.rangeOne case6MRow_65_bind)
              (Packed53.rangeOne case6MRow_66_bind))))))
    (Packed53.rangeSplit 78
      (Packed53.rangeSplit 72
        (Packed53.rangeSplit 69
          (Packed53.rangeSplit 68
            (Packed53.rangeOne case6MRow_67_bind)
            (Packed53.rangeOne case6MRow_68_bind))
          (Packed53.rangeSplit 70
            (Packed53.rangeOne case6MRow_69_bind)
            (Packed53.rangeSplit 71
              (Packed53.rangeOne case6MRow_70_bind)
              (Packed53.rangeOne case6MRow_71_bind))))
        (Packed53.rangeSplit 75
          (Packed53.rangeSplit 73
            (Packed53.rangeOne case6MRow_72_bind)
            (Packed53.rangeSplit 74
              (Packed53.rangeOne case6MRow_73_bind)
              (Packed53.rangeOne case6MRow_74_bind)))
          (Packed53.rangeSplit 76
            (Packed53.rangeOne case6MRow_75_bind)
            (Packed53.rangeSplit 77
              (Packed53.rangeOne case6MRow_76_bind)
              (Packed53.rangeOne case6MRow_77_bind)))))
      (Packed53.rangeSplit 84
        (Packed53.rangeSplit 81
          (Packed53.rangeSplit 79
            (Packed53.rangeOne case6MRow_78_bind)
            (Packed53.rangeSplit 80
              (Packed53.rangeOne case6MRow_79_bind)
              (Packed53.rangeOne case6MRow_80_bind)))
          (Packed53.rangeSplit 82
            (Packed53.rangeOne case6MRow_81_bind)
            (Packed53.rangeSplit 83
              (Packed53.rangeOne case6MRow_82_bind)
              (Packed53.rangeOne case6MRow_83_bind))))
        (Packed53.rangeSplit 87
          (Packed53.rangeSplit 85
            (Packed53.rangeOne case6MRow_84_bind)
            (Packed53.rangeSplit 86
              (Packed53.rangeOne case6MRow_85_bind)
              (Packed53.rangeOne case6MRow_86_bind)))
          (Packed53.rangeSplit 88
            (Packed53.rangeOne case6MRow_87_bind)
            (Packed53.rangeSplit 89
              (Packed53.rangeOne case6MRow_88_bind)
              (Packed53.rangeOne case6MRow_89_bind)))))))

theorem case6Row_ok_c1 (i : ℕ) (h1 : 45 ≤ i) (h2 : i < 90) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_1.getD (i - 45) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 67
    (Packed53.rangeSplit 56
      (Packed53.rangeSplit 50
        (Packed53.rangeSplit 47
          (Packed53.rangeSplit 46
            (Packed53.rangeOne case6Row_45_ok)
            (Packed53.rangeOne case6Row_46_ok))
          (Packed53.rangeSplit 48
            (Packed53.rangeOne case6Row_47_ok)
            (Packed53.rangeSplit 49
              (Packed53.rangeOne case6Row_48_ok)
              (Packed53.rangeOne case6Row_49_ok))))
        (Packed53.rangeSplit 53
          (Packed53.rangeSplit 51
            (Packed53.rangeOne case6Row_50_ok)
            (Packed53.rangeSplit 52
              (Packed53.rangeOne case6Row_51_ok)
              (Packed53.rangeOne case6Row_52_ok)))
          (Packed53.rangeSplit 54
            (Packed53.rangeOne case6Row_53_ok)
            (Packed53.rangeSplit 55
              (Packed53.rangeOne case6Row_54_ok)
              (Packed53.rangeOne case6Row_55_ok)))))
      (Packed53.rangeSplit 61
        (Packed53.rangeSplit 58
          (Packed53.rangeSplit 57
            (Packed53.rangeOne case6Row_56_ok)
            (Packed53.rangeOne case6Row_57_ok))
          (Packed53.rangeSplit 59
            (Packed53.rangeOne case6Row_58_ok)
            (Packed53.rangeSplit 60
              (Packed53.rangeOne case6Row_59_ok)
              (Packed53.rangeOne case6Row_60_ok))))
        (Packed53.rangeSplit 64
          (Packed53.rangeSplit 62
            (Packed53.rangeOne case6Row_61_ok)
            (Packed53.rangeSplit 63
              (Packed53.rangeOne case6Row_62_ok)
              (Packed53.rangeOne case6Row_63_ok)))
          (Packed53.rangeSplit 65
            (Packed53.rangeOne case6Row_64_ok)
            (Packed53.rangeSplit 66
              (Packed53.rangeOne case6Row_65_ok)
              (Packed53.rangeOne case6Row_66_ok))))))
    (Packed53.rangeSplit 78
      (Packed53.rangeSplit 72
        (Packed53.rangeSplit 69
          (Packed53.rangeSplit 68
            (Packed53.rangeOne case6Row_67_ok)
            (Packed53.rangeOne case6Row_68_ok))
          (Packed53.rangeSplit 70
            (Packed53.rangeOne case6Row_69_ok)
            (Packed53.rangeSplit 71
              (Packed53.rangeOne case6Row_70_ok)
              (Packed53.rangeOne case6Row_71_ok))))
        (Packed53.rangeSplit 75
          (Packed53.rangeSplit 73
            (Packed53.rangeOne case6Row_72_ok)
            (Packed53.rangeSplit 74
              (Packed53.rangeOne case6Row_73_ok)
              (Packed53.rangeOne case6Row_74_ok)))
          (Packed53.rangeSplit 76
            (Packed53.rangeOne case6Row_75_ok)
            (Packed53.rangeSplit 77
              (Packed53.rangeOne case6Row_76_ok)
              (Packed53.rangeOne case6Row_77_ok)))))
      (Packed53.rangeSplit 84
        (Packed53.rangeSplit 81
          (Packed53.rangeSplit 79
            (Packed53.rangeOne case6Row_78_ok)
            (Packed53.rangeSplit 80
              (Packed53.rangeOne case6Row_79_ok)
              (Packed53.rangeOne case6Row_80_ok)))
          (Packed53.rangeSplit 82
            (Packed53.rangeOne case6Row_81_ok)
            (Packed53.rangeSplit 83
              (Packed53.rangeOne case6Row_82_ok)
              (Packed53.rangeOne case6Row_83_ok))))
        (Packed53.rangeSplit 87
          (Packed53.rangeSplit 85
            (Packed53.rangeOne case6Row_84_ok)
            (Packed53.rangeSplit 86
              (Packed53.rangeOne case6Row_85_ok)
              (Packed53.rangeOne case6Row_86_ok)))
          (Packed53.rangeSplit 88
            (Packed53.rangeOne case6Row_87_ok)
            (Packed53.rangeSplit 89
              (Packed53.rangeOne case6Row_88_ok)
              (Packed53.rangeOne case6Row_89_ok)))))))

end Conjectures.Erdos.P931
