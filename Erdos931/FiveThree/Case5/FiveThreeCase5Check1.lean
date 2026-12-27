module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case5.FiveThreeCase5NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case5MRow_50 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 50 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_50_bind : case5MRow_50 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 50 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_50_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 50 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_50_ok : checkLimbsB 32 4294967296 1009 1397 50 0 (spComb 0 case5MRow_50 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_51 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 51 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_51_bind : case5MRow_51 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 51 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_51_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 51 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_51_ok : checkLimbsB 32 4294967296 1009 1397 51 0 (spComb 0 case5MRow_51 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_52 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 52 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_52_bind : case5MRow_52 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 52 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_52_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 52 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_52_ok : checkLimbsB 32 4294967296 1009 1397 52 0 (spComb 0 case5MRow_52 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_53 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 53 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_53_bind : case5MRow_53 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 53 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_53_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 53 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_53_ok : checkLimbsB 32 4294967296 1009 1397 53 0 (spComb 0 case5MRow_53 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_54 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 54 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_54_bind : case5MRow_54 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 54 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_54_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 54 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_54_ok : checkLimbsB 32 4294967296 1009 1397 54 0 (spComb 0 case5MRow_54 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_55 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 55 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_55_bind : case5MRow_55 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 55 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_55_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 55 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_55_ok : checkLimbsB 32 4294967296 1009 1397 55 0 (spComb 0 case5MRow_55 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_56 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 56 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_56_bind : case5MRow_56 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 56 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_56_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 56 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_56_ok : checkLimbsB 32 4294967296 1009 1397 56 0 (spComb 0 case5MRow_56 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_57 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 57 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_57_bind : case5MRow_57 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 57 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_57_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 57 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_57_ok : checkLimbsB 32 4294967296 1009 1397 57 0 (spComb 0 case5MRow_57 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_58 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 58 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_58_bind : case5MRow_58 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 58 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_58_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 58 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_58_ok : checkLimbsB 32 4294967296 1009 1397 58 0 (spComb 0 case5MRow_58 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_59 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 59 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_59_bind : case5MRow_59 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 59 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_59_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 59 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_59_ok : checkLimbsB 32 4294967296 1009 1397 59 0 (spComb 0 case5MRow_59 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_60 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 60 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_60_bind : case5MRow_60 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 60 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_60_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 60 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_60_ok : checkLimbsB 32 4294967296 1009 1397 60 0 (spComb 0 case5MRow_60 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_61 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 61 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_61_bind : case5MRow_61 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 61 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_61_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 61 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_61_ok : checkLimbsB 32 4294967296 1009 1397 61 0 (spComb 0 case5MRow_61 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_62 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 62 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_62_bind : case5MRow_62 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 62 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_62_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 62 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_62_ok : checkLimbsB 32 4294967296 1009 1397 62 0 (spComb 0 case5MRow_62 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_63 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 63 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_63_bind : case5MRow_63 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 63 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_63_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 63 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_63_ok : checkLimbsB 32 4294967296 1009 1397 63 0 (spComb 0 case5MRow_63 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_64 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 64 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_64_bind : case5MRow_64 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 64 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_64_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 64 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_64_ok : checkLimbsB 32 4294967296 1009 1397 64 0 (spComb 0 case5MRow_64 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_65 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 65 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_65_bind : case5MRow_65 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 65 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_65_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 65 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_65_ok : checkLimbsB 32 4294967296 1009 1397 65 0 (spComb 0 case5MRow_65 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_66 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 66 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_66_bind : case5MRow_66 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 66 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_66_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 66 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_66_ok : checkLimbsB 32 4294967296 1009 1397 66 0 (spComb 0 case5MRow_66 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_67 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 67 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_67_bind : case5MRow_67 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 67 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_67_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 67 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_67_ok : checkLimbsB 32 4294967296 1009 1397 67 0 (spComb 0 case5MRow_67 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_68 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 68 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_68_bind : case5MRow_68 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 68 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_68_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 68 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_68_ok : checkLimbsB 32 4294967296 1009 1397 68 0 (spComb 0 case5MRow_68 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_69 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 69 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_69_bind : case5MRow_69 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 69 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_69_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 69 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_69_ok : checkLimbsB 32 4294967296 1009 1397 69 0 (spComb 0 case5MRow_69 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_70 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 70 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_70_bind : case5MRow_70 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 70 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_70_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 70 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_70_ok : checkLimbsB 32 4294967296 1009 1397 70 0 (spComb 0 case5MRow_70 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_71 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 71 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_71_bind : case5MRow_71 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 71 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_71_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 71 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_71_ok : checkLimbsB 32 4294967296 1009 1397 71 0 (spComb 0 case5MRow_71 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_72 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 72 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_72_bind : case5MRow_72 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 72 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_72_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 72 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_72_ok : checkLimbsB 32 4294967296 1009 1397 72 0 (spComb 0 case5MRow_72 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_73 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 73 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_73_bind : case5MRow_73 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 73 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_73_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 73 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_73_ok : checkLimbsB 32 4294967296 1009 1397 73 0 (spComb 0 case5MRow_73 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_74 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 74 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_74_bind : case5MRow_74 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 74 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_74_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 74 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_74_ok : checkLimbsB 32 4294967296 1009 1397 74 0 (spComb 0 case5MRow_74 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_75 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 75 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_75_bind : case5MRow_75 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 75 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_75_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 75 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_75_ok : checkLimbsB 32 4294967296 1009 1397 75 0 (spComb 0 case5MRow_75 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_76 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 76 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_76_bind : case5MRow_76 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 76 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_76_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 76 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_76_ok : checkLimbsB 32 4294967296 1009 1397 76 0 (spComb 0 case5MRow_76 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_77 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 77 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_77_bind : case5MRow_77 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 77 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_77_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 77 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_77_ok : checkLimbsB 32 4294967296 1009 1397 77 0 (spComb 0 case5MRow_77 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_78 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 78 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_78_bind : case5MRow_78 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 78 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_78_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 78 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_78_ok : checkLimbsB 32 4294967296 1009 1397 78 0 (spComb 0 case5MRow_78 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_79 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 79 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_79_bind : case5MRow_79 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 79 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_79_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 79 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_79_ok : checkLimbsB 32 4294967296 1009 1397 79 0 (spComb 0 case5MRow_79 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_80 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 80 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_80_bind : case5MRow_80 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 80 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_80_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 80 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_80_ok : checkLimbsB 32 4294967296 1009 1397 80 0 (spComb 0 case5MRow_80 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_81 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 81 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_81_bind : case5MRow_81 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 81 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_81_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 81 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_81_ok : checkLimbsB 32 4294967296 1009 1397 81 0 (spComb 0 case5MRow_81 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_82 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 82 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_82_bind : case5MRow_82 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 82 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_82_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 82 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_82_ok : checkLimbsB 32 4294967296 1009 1397 82 0 (spComb 0 case5MRow_82 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_83 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 83 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_83_bind : case5MRow_83 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 83 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_83_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 83 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_83_ok : checkLimbsB 32 4294967296 1009 1397 83 0 (spComb 0 case5MRow_83 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_84 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 84 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_84_bind : case5MRow_84 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 84 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_84_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 84 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_84_ok : checkLimbsB 32 4294967296 1009 1397 84 0 (spComb 0 case5MRow_84 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_85 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 85 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_85_bind : case5MRow_85 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 85 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_85_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 85 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_85_ok : checkLimbsB 32 4294967296 1009 1397 85 0 (spComb 0 case5MRow_85 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_86 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 86 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_86_bind : case5MRow_86 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 86 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_86_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 86 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_86_ok : checkLimbsB 32 4294967296 1009 1397 86 0 (spComb 0 case5MRow_86 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_87 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 87 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_87_bind : case5MRow_87 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 87 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_87_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 87 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_87_ok : checkLimbsB 32 4294967296 1009 1397 87 0 (spComb 0 case5MRow_87 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_88 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 88 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_88_bind : case5MRow_88 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 88 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_88_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 88 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_88_ok : checkLimbsB 32 4294967296 1009 1397 88 0 (spComb 0 case5MRow_88 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_89 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 89 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_89_bind : case5MRow_89 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 89 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_89_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 89 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_89_ok : checkLimbsB 32 4294967296 1009 1397 89 0 (spComb 0 case5MRow_89 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_90 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 90 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_90_bind : case5MRow_90 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 90 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_90_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 90 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_90_ok : checkLimbsB 32 4294967296 1009 1397 90 0 (spComb 0 case5MRow_90 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_91 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 91 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_91_bind : case5MRow_91 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 91 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_91_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 91 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_91_ok : checkLimbsB 32 4294967296 1009 1397 91 0 (spComb 0 case5MRow_91 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_92 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 92 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_92_bind : case5MRow_92 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 92 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_92_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 92 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_92_ok : checkLimbsB 32 4294967296 1009 1397 92 0 (spComb 0 case5MRow_92 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_93 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 93 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_93_bind : case5MRow_93 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 93 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_93_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 93 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_93_ok : checkLimbsB 32 4294967296 1009 1397 93 0 (spComb 0 case5MRow_93 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_94 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 94 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_94_bind : case5MRow_94 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 94 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_94_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 94 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_94_ok : checkLimbsB 32 4294967296 1009 1397 94 0 (spComb 0 case5MRow_94 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_95 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 95 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_95_bind : case5MRow_95 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 95 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_95_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 95 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_95_ok : checkLimbsB 32 4294967296 1009 1397 95 0 (spComb 0 case5MRow_95 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_96 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 96 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_96_bind : case5MRow_96 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 96 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_96_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 96 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_96_ok : checkLimbsB 32 4294967296 1009 1397 96 0 (spComb 0 case5MRow_96 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_97 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 97 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_97_bind : case5MRow_97 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 97 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_97_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 97 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_97_ok : checkLimbsB 32 4294967296 1009 1397 97 0 (spComb 0 case5MRow_97 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_98 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 98 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_98_bind : case5MRow_98 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 98 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_98_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 98 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_98_ok : checkLimbsB 32 4294967296 1009 1397 98 0 (spComb 0 case5MRow_98 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_99 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 99 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_99_bind : case5MRow_99 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 99 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_99_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 99 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_99_ok : checkLimbsB 32 4294967296 1009 1397 99 0 (spComb 0 case5MRow_99 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRows_1 : List (List ℕ) := [
  case5MRow_50, case5MRow_51, case5MRow_52, case5MRow_53, case5MRow_54, case5MRow_55, case5MRow_56, case5MRow_57,
  case5MRow_58, case5MRow_59, case5MRow_60, case5MRow_61, case5MRow_62, case5MRow_63, case5MRow_64, case5MRow_65,
  case5MRow_66, case5MRow_67, case5MRow_68, case5MRow_69, case5MRow_70, case5MRow_71, case5MRow_72, case5MRow_73,
  case5MRow_74, case5MRow_75, case5MRow_76, case5MRow_77, case5MRow_78, case5MRow_79, case5MRow_80, case5MRow_81,
  case5MRow_82, case5MRow_83, case5MRow_84, case5MRow_85, case5MRow_86, case5MRow_87, case5MRow_88, case5MRow_89,
  case5MRow_90, case5MRow_91, case5MRow_92, case5MRow_93, case5MRow_94, case5MRow_95, case5MRow_96, case5MRow_97,
  case5MRow_98, case5MRow_99
]
theorem case5MRows_1_len : case5MRows_1.length = 50 := by simp only [case5MRows_1, List.length_cons, List.length_nil]

theorem case5NBound_c1 (i : ℕ) (h1 : 50 ≤ i) (h2 : i < 100) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 75
    (Packed53.rangeSplit 62
      (Packed53.rangeSplit 56
        (Packed53.rangeSplit 53
          (Packed53.rangeSplit 51
            (Packed53.rangeOne case5NBound_50_ok)
            (Packed53.rangeSplit 52
              (Packed53.rangeOne case5NBound_51_ok)
              (Packed53.rangeOne case5NBound_52_ok)))
          (Packed53.rangeSplit 54
            (Packed53.rangeOne case5NBound_53_ok)
            (Packed53.rangeSplit 55
              (Packed53.rangeOne case5NBound_54_ok)
              (Packed53.rangeOne case5NBound_55_ok))))
        (Packed53.rangeSplit 59
          (Packed53.rangeSplit 57
            (Packed53.rangeOne case5NBound_56_ok)
            (Packed53.rangeSplit 58
              (Packed53.rangeOne case5NBound_57_ok)
              (Packed53.rangeOne case5NBound_58_ok)))
          (Packed53.rangeSplit 60
            (Packed53.rangeOne case5NBound_59_ok)
            (Packed53.rangeSplit 61
              (Packed53.rangeOne case5NBound_60_ok)
              (Packed53.rangeOne case5NBound_61_ok)))))
      (Packed53.rangeSplit 68
        (Packed53.rangeSplit 65
          (Packed53.rangeSplit 63
            (Packed53.rangeOne case5NBound_62_ok)
            (Packed53.rangeSplit 64
              (Packed53.rangeOne case5NBound_63_ok)
              (Packed53.rangeOne case5NBound_64_ok)))
          (Packed53.rangeSplit 66
            (Packed53.rangeOne case5NBound_65_ok)
            (Packed53.rangeSplit 67
              (Packed53.rangeOne case5NBound_66_ok)
              (Packed53.rangeOne case5NBound_67_ok))))
        (Packed53.rangeSplit 71
          (Packed53.rangeSplit 69
            (Packed53.rangeOne case5NBound_68_ok)
            (Packed53.rangeSplit 70
              (Packed53.rangeOne case5NBound_69_ok)
              (Packed53.rangeOne case5NBound_70_ok)))
          (Packed53.rangeSplit 73
            (Packed53.rangeSplit 72
              (Packed53.rangeOne case5NBound_71_ok)
              (Packed53.rangeOne case5NBound_72_ok))
            (Packed53.rangeSplit 74
              (Packed53.rangeOne case5NBound_73_ok)
              (Packed53.rangeOne case5NBound_74_ok))))))
    (Packed53.rangeSplit 87
      (Packed53.rangeSplit 81
        (Packed53.rangeSplit 78
          (Packed53.rangeSplit 76
            (Packed53.rangeOne case5NBound_75_ok)
            (Packed53.rangeSplit 77
              (Packed53.rangeOne case5NBound_76_ok)
              (Packed53.rangeOne case5NBound_77_ok)))
          (Packed53.rangeSplit 79
            (Packed53.rangeOne case5NBound_78_ok)
            (Packed53.rangeSplit 80
              (Packed53.rangeOne case5NBound_79_ok)
              (Packed53.rangeOne case5NBound_80_ok))))
        (Packed53.rangeSplit 84
          (Packed53.rangeSplit 82
            (Packed53.rangeOne case5NBound_81_ok)
            (Packed53.rangeSplit 83
              (Packed53.rangeOne case5NBound_82_ok)
              (Packed53.rangeOne case5NBound_83_ok)))
          (Packed53.rangeSplit 85
            (Packed53.rangeOne case5NBound_84_ok)
            (Packed53.rangeSplit 86
              (Packed53.rangeOne case5NBound_85_ok)
              (Packed53.rangeOne case5NBound_86_ok)))))
      (Packed53.rangeSplit 93
        (Packed53.rangeSplit 90
          (Packed53.rangeSplit 88
            (Packed53.rangeOne case5NBound_87_ok)
            (Packed53.rangeSplit 89
              (Packed53.rangeOne case5NBound_88_ok)
              (Packed53.rangeOne case5NBound_89_ok)))
          (Packed53.rangeSplit 91
            (Packed53.rangeOne case5NBound_90_ok)
            (Packed53.rangeSplit 92
              (Packed53.rangeOne case5NBound_91_ok)
              (Packed53.rangeOne case5NBound_92_ok))))
        (Packed53.rangeSplit 96
          (Packed53.rangeSplit 94
            (Packed53.rangeOne case5NBound_93_ok)
            (Packed53.rangeSplit 95
              (Packed53.rangeOne case5NBound_94_ok)
              (Packed53.rangeOne case5NBound_95_ok)))
          (Packed53.rangeSplit 98
            (Packed53.rangeSplit 97
              (Packed53.rangeOne case5NBound_96_ok)
              (Packed53.rangeOne case5NBound_97_ok))
            (Packed53.rangeSplit 99
              (Packed53.rangeOne case5NBound_98_ok)
              (Packed53.rangeOne case5NBound_99_ok)))))))

theorem case5MRow_bind_c1 (i : ℕ) (h1 : 50 ≤ i) (h2 : i < 100) :
    case5MRows_1.getD (i - 50) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 75
    (Packed53.rangeSplit 62
      (Packed53.rangeSplit 56
        (Packed53.rangeSplit 53
          (Packed53.rangeSplit 51
            (Packed53.rangeOne case5MRow_50_bind)
            (Packed53.rangeSplit 52
              (Packed53.rangeOne case5MRow_51_bind)
              (Packed53.rangeOne case5MRow_52_bind)))
          (Packed53.rangeSplit 54
            (Packed53.rangeOne case5MRow_53_bind)
            (Packed53.rangeSplit 55
              (Packed53.rangeOne case5MRow_54_bind)
              (Packed53.rangeOne case5MRow_55_bind))))
        (Packed53.rangeSplit 59
          (Packed53.rangeSplit 57
            (Packed53.rangeOne case5MRow_56_bind)
            (Packed53.rangeSplit 58
              (Packed53.rangeOne case5MRow_57_bind)
              (Packed53.rangeOne case5MRow_58_bind)))
          (Packed53.rangeSplit 60
            (Packed53.rangeOne case5MRow_59_bind)
            (Packed53.rangeSplit 61
              (Packed53.rangeOne case5MRow_60_bind)
              (Packed53.rangeOne case5MRow_61_bind)))))
      (Packed53.rangeSplit 68
        (Packed53.rangeSplit 65
          (Packed53.rangeSplit 63
            (Packed53.rangeOne case5MRow_62_bind)
            (Packed53.rangeSplit 64
              (Packed53.rangeOne case5MRow_63_bind)
              (Packed53.rangeOne case5MRow_64_bind)))
          (Packed53.rangeSplit 66
            (Packed53.rangeOne case5MRow_65_bind)
            (Packed53.rangeSplit 67
              (Packed53.rangeOne case5MRow_66_bind)
              (Packed53.rangeOne case5MRow_67_bind))))
        (Packed53.rangeSplit 71
          (Packed53.rangeSplit 69
            (Packed53.rangeOne case5MRow_68_bind)
            (Packed53.rangeSplit 70
              (Packed53.rangeOne case5MRow_69_bind)
              (Packed53.rangeOne case5MRow_70_bind)))
          (Packed53.rangeSplit 73
            (Packed53.rangeSplit 72
              (Packed53.rangeOne case5MRow_71_bind)
              (Packed53.rangeOne case5MRow_72_bind))
            (Packed53.rangeSplit 74
              (Packed53.rangeOne case5MRow_73_bind)
              (Packed53.rangeOne case5MRow_74_bind))))))
    (Packed53.rangeSplit 87
      (Packed53.rangeSplit 81
        (Packed53.rangeSplit 78
          (Packed53.rangeSplit 76
            (Packed53.rangeOne case5MRow_75_bind)
            (Packed53.rangeSplit 77
              (Packed53.rangeOne case5MRow_76_bind)
              (Packed53.rangeOne case5MRow_77_bind)))
          (Packed53.rangeSplit 79
            (Packed53.rangeOne case5MRow_78_bind)
            (Packed53.rangeSplit 80
              (Packed53.rangeOne case5MRow_79_bind)
              (Packed53.rangeOne case5MRow_80_bind))))
        (Packed53.rangeSplit 84
          (Packed53.rangeSplit 82
            (Packed53.rangeOne case5MRow_81_bind)
            (Packed53.rangeSplit 83
              (Packed53.rangeOne case5MRow_82_bind)
              (Packed53.rangeOne case5MRow_83_bind)))
          (Packed53.rangeSplit 85
            (Packed53.rangeOne case5MRow_84_bind)
            (Packed53.rangeSplit 86
              (Packed53.rangeOne case5MRow_85_bind)
              (Packed53.rangeOne case5MRow_86_bind)))))
      (Packed53.rangeSplit 93
        (Packed53.rangeSplit 90
          (Packed53.rangeSplit 88
            (Packed53.rangeOne case5MRow_87_bind)
            (Packed53.rangeSplit 89
              (Packed53.rangeOne case5MRow_88_bind)
              (Packed53.rangeOne case5MRow_89_bind)))
          (Packed53.rangeSplit 91
            (Packed53.rangeOne case5MRow_90_bind)
            (Packed53.rangeSplit 92
              (Packed53.rangeOne case5MRow_91_bind)
              (Packed53.rangeOne case5MRow_92_bind))))
        (Packed53.rangeSplit 96
          (Packed53.rangeSplit 94
            (Packed53.rangeOne case5MRow_93_bind)
            (Packed53.rangeSplit 95
              (Packed53.rangeOne case5MRow_94_bind)
              (Packed53.rangeOne case5MRow_95_bind)))
          (Packed53.rangeSplit 98
            (Packed53.rangeSplit 97
              (Packed53.rangeOne case5MRow_96_bind)
              (Packed53.rangeOne case5MRow_97_bind))
            (Packed53.rangeSplit 99
              (Packed53.rangeOne case5MRow_98_bind)
              (Packed53.rangeOne case5MRow_99_bind)))))))

theorem case5Row_ok_c1 (i : ℕ) (h1 : 50 ≤ i) (h2 : i < 100) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MRows_1.getD (i - 50) []) case5NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 75
    (Packed53.rangeSplit 62
      (Packed53.rangeSplit 56
        (Packed53.rangeSplit 53
          (Packed53.rangeSplit 51
            (Packed53.rangeOne case5Row_50_ok)
            (Packed53.rangeSplit 52
              (Packed53.rangeOne case5Row_51_ok)
              (Packed53.rangeOne case5Row_52_ok)))
          (Packed53.rangeSplit 54
            (Packed53.rangeOne case5Row_53_ok)
            (Packed53.rangeSplit 55
              (Packed53.rangeOne case5Row_54_ok)
              (Packed53.rangeOne case5Row_55_ok))))
        (Packed53.rangeSplit 59
          (Packed53.rangeSplit 57
            (Packed53.rangeOne case5Row_56_ok)
            (Packed53.rangeSplit 58
              (Packed53.rangeOne case5Row_57_ok)
              (Packed53.rangeOne case5Row_58_ok)))
          (Packed53.rangeSplit 60
            (Packed53.rangeOne case5Row_59_ok)
            (Packed53.rangeSplit 61
              (Packed53.rangeOne case5Row_60_ok)
              (Packed53.rangeOne case5Row_61_ok)))))
      (Packed53.rangeSplit 68
        (Packed53.rangeSplit 65
          (Packed53.rangeSplit 63
            (Packed53.rangeOne case5Row_62_ok)
            (Packed53.rangeSplit 64
              (Packed53.rangeOne case5Row_63_ok)
              (Packed53.rangeOne case5Row_64_ok)))
          (Packed53.rangeSplit 66
            (Packed53.rangeOne case5Row_65_ok)
            (Packed53.rangeSplit 67
              (Packed53.rangeOne case5Row_66_ok)
              (Packed53.rangeOne case5Row_67_ok))))
        (Packed53.rangeSplit 71
          (Packed53.rangeSplit 69
            (Packed53.rangeOne case5Row_68_ok)
            (Packed53.rangeSplit 70
              (Packed53.rangeOne case5Row_69_ok)
              (Packed53.rangeOne case5Row_70_ok)))
          (Packed53.rangeSplit 73
            (Packed53.rangeSplit 72
              (Packed53.rangeOne case5Row_71_ok)
              (Packed53.rangeOne case5Row_72_ok))
            (Packed53.rangeSplit 74
              (Packed53.rangeOne case5Row_73_ok)
              (Packed53.rangeOne case5Row_74_ok))))))
    (Packed53.rangeSplit 87
      (Packed53.rangeSplit 81
        (Packed53.rangeSplit 78
          (Packed53.rangeSplit 76
            (Packed53.rangeOne case5Row_75_ok)
            (Packed53.rangeSplit 77
              (Packed53.rangeOne case5Row_76_ok)
              (Packed53.rangeOne case5Row_77_ok)))
          (Packed53.rangeSplit 79
            (Packed53.rangeOne case5Row_78_ok)
            (Packed53.rangeSplit 80
              (Packed53.rangeOne case5Row_79_ok)
              (Packed53.rangeOne case5Row_80_ok))))
        (Packed53.rangeSplit 84
          (Packed53.rangeSplit 82
            (Packed53.rangeOne case5Row_81_ok)
            (Packed53.rangeSplit 83
              (Packed53.rangeOne case5Row_82_ok)
              (Packed53.rangeOne case5Row_83_ok)))
          (Packed53.rangeSplit 85
            (Packed53.rangeOne case5Row_84_ok)
            (Packed53.rangeSplit 86
              (Packed53.rangeOne case5Row_85_ok)
              (Packed53.rangeOne case5Row_86_ok)))))
      (Packed53.rangeSplit 93
        (Packed53.rangeSplit 90
          (Packed53.rangeSplit 88
            (Packed53.rangeOne case5Row_87_ok)
            (Packed53.rangeSplit 89
              (Packed53.rangeOne case5Row_88_ok)
              (Packed53.rangeOne case5Row_89_ok)))
          (Packed53.rangeSplit 91
            (Packed53.rangeOne case5Row_90_ok)
            (Packed53.rangeSplit 92
              (Packed53.rangeOne case5Row_91_ok)
              (Packed53.rangeOne case5Row_92_ok))))
        (Packed53.rangeSplit 96
          (Packed53.rangeSplit 94
            (Packed53.rangeOne case5Row_93_ok)
            (Packed53.rangeSplit 95
              (Packed53.rangeOne case5Row_94_ok)
              (Packed53.rangeOne case5Row_95_ok)))
          (Packed53.rangeSplit 98
            (Packed53.rangeSplit 97
              (Packed53.rangeOne case5Row_96_ok)
              (Packed53.rangeOne case5Row_97_ok))
            (Packed53.rangeSplit 99
              (Packed53.rangeOne case5Row_98_ok)
              (Packed53.rangeOne case5Row_99_ok)))))))

end Conjectures.Erdos.P931
