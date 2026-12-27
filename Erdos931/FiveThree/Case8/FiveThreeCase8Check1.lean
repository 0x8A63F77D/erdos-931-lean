module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case8.FiveThreeCase8NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case8MRow_50 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 50 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_50_bind : case8MRow_50 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 50 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_50_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 50 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_50_ok : checkLimbsB 32 4294967296 1009 1286 50 0 (spComb 0 case8MRow_50 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_51 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 51 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_51_bind : case8MRow_51 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 51 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_51_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 51 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_51_ok : checkLimbsB 32 4294967296 1009 1286 51 0 (spComb 0 case8MRow_51 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_52 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 52 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_52_bind : case8MRow_52 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 52 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_52_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 52 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_52_ok : checkLimbsB 32 4294967296 1009 1286 52 0 (spComb 0 case8MRow_52 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_53 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 53 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_53_bind : case8MRow_53 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 53 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_53_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 53 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_53_ok : checkLimbsB 32 4294967296 1009 1286 53 0 (spComb 0 case8MRow_53 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_54 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 54 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_54_bind : case8MRow_54 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 54 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_54_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 54 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_54_ok : checkLimbsB 32 4294967296 1009 1286 54 0 (spComb 0 case8MRow_54 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_55 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 55 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_55_bind : case8MRow_55 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 55 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_55_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 55 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_55_ok : checkLimbsB 32 4294967296 1009 1286 55 0 (spComb 0 case8MRow_55 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_56 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 56 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_56_bind : case8MRow_56 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 56 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_56_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 56 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_56_ok : checkLimbsB 32 4294967296 1009 1286 56 0 (spComb 0 case8MRow_56 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_57 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 57 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_57_bind : case8MRow_57 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 57 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_57_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 57 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_57_ok : checkLimbsB 32 4294967296 1009 1286 57 0 (spComb 0 case8MRow_57 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_58 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 58 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_58_bind : case8MRow_58 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 58 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_58_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 58 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_58_ok : checkLimbsB 32 4294967296 1009 1286 58 0 (spComb 0 case8MRow_58 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_59 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 59 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_59_bind : case8MRow_59 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 59 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_59_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 59 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_59_ok : checkLimbsB 32 4294967296 1009 1286 59 0 (spComb 0 case8MRow_59 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_60 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 60 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_60_bind : case8MRow_60 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 60 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_60_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 60 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_60_ok : checkLimbsB 32 4294967296 1009 1286 60 0 (spComb 0 case8MRow_60 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_61 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 61 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_61_bind : case8MRow_61 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 61 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_61_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 61 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_61_ok : checkLimbsB 32 4294967296 1009 1286 61 0 (spComb 0 case8MRow_61 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_62 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 62 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_62_bind : case8MRow_62 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 62 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_62_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 62 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_62_ok : checkLimbsB 32 4294967296 1009 1286 62 0 (spComb 0 case8MRow_62 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_63 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 63 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_63_bind : case8MRow_63 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 63 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_63_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 63 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_63_ok : checkLimbsB 32 4294967296 1009 1286 63 0 (spComb 0 case8MRow_63 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_64 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 64 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_64_bind : case8MRow_64 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 64 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_64_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 64 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_64_ok : checkLimbsB 32 4294967296 1009 1286 64 0 (spComb 0 case8MRow_64 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_65 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 65 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_65_bind : case8MRow_65 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 65 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_65_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 65 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_65_ok : checkLimbsB 32 4294967296 1009 1286 65 0 (spComb 0 case8MRow_65 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_66 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 66 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_66_bind : case8MRow_66 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 66 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_66_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 66 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_66_ok : checkLimbsB 32 4294967296 1009 1286 66 0 (spComb 0 case8MRow_66 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_67 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 67 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_67_bind : case8MRow_67 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 67 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_67_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 67 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_67_ok : checkLimbsB 32 4294967296 1009 1286 67 0 (spComb 0 case8MRow_67 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_68 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 68 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_68_bind : case8MRow_68 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 68 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_68_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 68 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_68_ok : checkLimbsB 32 4294967296 1009 1286 68 0 (spComb 0 case8MRow_68 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_69 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 69 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_69_bind : case8MRow_69 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 69 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_69_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 69 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_69_ok : checkLimbsB 32 4294967296 1009 1286 69 0 (spComb 0 case8MRow_69 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_70 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 70 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_70_bind : case8MRow_70 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 70 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_70_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 70 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_70_ok : checkLimbsB 32 4294967296 1009 1286 70 0 (spComb 0 case8MRow_70 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_71 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 71 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_71_bind : case8MRow_71 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 71 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_71_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 71 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_71_ok : checkLimbsB 32 4294967296 1009 1286 71 0 (spComb 0 case8MRow_71 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_72 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 72 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_72_bind : case8MRow_72 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 72 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_72_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 72 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_72_ok : checkLimbsB 32 4294967296 1009 1286 72 0 (spComb 0 case8MRow_72 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_73 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 73 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_73_bind : case8MRow_73 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 73 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_73_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 73 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_73_ok : checkLimbsB 32 4294967296 1009 1286 73 0 (spComb 0 case8MRow_73 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_74 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 74 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_74_bind : case8MRow_74 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 74 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_74_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 74 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_74_ok : checkLimbsB 32 4294967296 1009 1286 74 0 (spComb 0 case8MRow_74 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_75 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 75 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_75_bind : case8MRow_75 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 75 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_75_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 75 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_75_ok : checkLimbsB 32 4294967296 1009 1286 75 0 (spComb 0 case8MRow_75 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_76 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 76 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_76_bind : case8MRow_76 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 76 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_76_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 76 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_76_ok : checkLimbsB 32 4294967296 1009 1286 76 0 (spComb 0 case8MRow_76 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_77 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 77 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_77_bind : case8MRow_77 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 77 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_77_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 77 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_77_ok : checkLimbsB 32 4294967296 1009 1286 77 0 (spComb 0 case8MRow_77 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_78 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 78 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_78_bind : case8MRow_78 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 78 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_78_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 78 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_78_ok : checkLimbsB 32 4294967296 1009 1286 78 0 (spComb 0 case8MRow_78 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_79 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 79 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_79_bind : case8MRow_79 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 79 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_79_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 79 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_79_ok : checkLimbsB 32 4294967296 1009 1286 79 0 (spComb 0 case8MRow_79 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_80 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 80 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_80_bind : case8MRow_80 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 80 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_80_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 80 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_80_ok : checkLimbsB 32 4294967296 1009 1286 80 0 (spComb 0 case8MRow_80 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_81 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 81 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_81_bind : case8MRow_81 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 81 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_81_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 81 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_81_ok : checkLimbsB 32 4294967296 1009 1286 81 0 (spComb 0 case8MRow_81 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_82 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 82 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_82_bind : case8MRow_82 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 82 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_82_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 82 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_82_ok : checkLimbsB 32 4294967296 1009 1286 82 0 (spComb 0 case8MRow_82 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_83 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 83 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_83_bind : case8MRow_83 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 83 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_83_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 83 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_83_ok : checkLimbsB 32 4294967296 1009 1286 83 0 (spComb 0 case8MRow_83 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_84 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 84 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_84_bind : case8MRow_84 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 84 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_84_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 84 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_84_ok : checkLimbsB 32 4294967296 1009 1286 84 0 (spComb 0 case8MRow_84 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_85 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 85 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_85_bind : case8MRow_85 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 85 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_85_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 85 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_85_ok : checkLimbsB 32 4294967296 1009 1286 85 0 (spComb 0 case8MRow_85 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_86 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 86 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_86_bind : case8MRow_86 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 86 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_86_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 86 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_86_ok : checkLimbsB 32 4294967296 1009 1286 86 0 (spComb 0 case8MRow_86 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_87 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 87 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_87_bind : case8MRow_87 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 87 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_87_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 87 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_87_ok : checkLimbsB 32 4294967296 1009 1286 87 0 (spComb 0 case8MRow_87 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_88 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 88 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_88_bind : case8MRow_88 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 88 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_88_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 88 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_88_ok : checkLimbsB 32 4294967296 1009 1286 88 0 (spComb 0 case8MRow_88 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_89 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 89 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_89_bind : case8MRow_89 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 89 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_89_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 89 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_89_ok : checkLimbsB 32 4294967296 1009 1286 89 0 (spComb 0 case8MRow_89 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_90 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 90 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_90_bind : case8MRow_90 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 90 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_90_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 90 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_90_ok : checkLimbsB 32 4294967296 1009 1286 90 0 (spComb 0 case8MRow_90 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_91 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 91 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_91_bind : case8MRow_91 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 91 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_91_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 91 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_91_ok : checkLimbsB 32 4294967296 1009 1286 91 0 (spComb 0 case8MRow_91 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_92 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 92 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_92_bind : case8MRow_92 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 92 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_92_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 92 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_92_ok : checkLimbsB 32 4294967296 1009 1286 92 0 (spComb 0 case8MRow_92 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_93 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 93 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_93_bind : case8MRow_93 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 93 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_93_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 93 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_93_ok : checkLimbsB 32 4294967296 1009 1286 93 0 (spComb 0 case8MRow_93 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_94 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 94 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_94_bind : case8MRow_94 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 94 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_94_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 94 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_94_ok : checkLimbsB 32 4294967296 1009 1286 94 0 (spComb 0 case8MRow_94 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_95 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 95 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_95_bind : case8MRow_95 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 95 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_95_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 95 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_95_ok : checkLimbsB 32 4294967296 1009 1286 95 0 (spComb 0 case8MRow_95 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_96 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 96 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_96_bind : case8MRow_96 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 96 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_96_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 96 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_96_ok : checkLimbsB 32 4294967296 1009 1286 96 0 (spComb 0 case8MRow_96 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_97 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 97 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_97_bind : case8MRow_97 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 97 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_97_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 97 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_97_ok : checkLimbsB 32 4294967296 1009 1286 97 0 (spComb 0 case8MRow_97 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_98 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 98 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_98_bind : case8MRow_98 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 98 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_98_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 98 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_98_ok : checkLimbsB 32 4294967296 1009 1286 98 0 (spComb 0 case8MRow_98 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_99 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 99 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_99_bind : case8MRow_99 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 99 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_99_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 99 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_99_ok : checkLimbsB 32 4294967296 1009 1286 99 0 (spComb 0 case8MRow_99 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRows_1 : List (List ℕ) := [
  case8MRow_50, case8MRow_51, case8MRow_52, case8MRow_53, case8MRow_54, case8MRow_55, case8MRow_56, case8MRow_57,
  case8MRow_58, case8MRow_59, case8MRow_60, case8MRow_61, case8MRow_62, case8MRow_63, case8MRow_64, case8MRow_65,
  case8MRow_66, case8MRow_67, case8MRow_68, case8MRow_69, case8MRow_70, case8MRow_71, case8MRow_72, case8MRow_73,
  case8MRow_74, case8MRow_75, case8MRow_76, case8MRow_77, case8MRow_78, case8MRow_79, case8MRow_80, case8MRow_81,
  case8MRow_82, case8MRow_83, case8MRow_84, case8MRow_85, case8MRow_86, case8MRow_87, case8MRow_88, case8MRow_89,
  case8MRow_90, case8MRow_91, case8MRow_92, case8MRow_93, case8MRow_94, case8MRow_95, case8MRow_96, case8MRow_97,
  case8MRow_98, case8MRow_99
]
theorem case8MRows_1_len : case8MRows_1.length = 50 := by simp only [case8MRows_1, List.length_cons, List.length_nil]

theorem case8NBound_c1 (i : ℕ) (h1 : 50 ≤ i) (h2 : i < 100) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 75
    (Packed53.rangeSplit 62
      (Packed53.rangeSplit 56
        (Packed53.rangeSplit 53
          (Packed53.rangeSplit 51
            (Packed53.rangeOne case8NBound_50_ok)
            (Packed53.rangeSplit 52
              (Packed53.rangeOne case8NBound_51_ok)
              (Packed53.rangeOne case8NBound_52_ok)))
          (Packed53.rangeSplit 54
            (Packed53.rangeOne case8NBound_53_ok)
            (Packed53.rangeSplit 55
              (Packed53.rangeOne case8NBound_54_ok)
              (Packed53.rangeOne case8NBound_55_ok))))
        (Packed53.rangeSplit 59
          (Packed53.rangeSplit 57
            (Packed53.rangeOne case8NBound_56_ok)
            (Packed53.rangeSplit 58
              (Packed53.rangeOne case8NBound_57_ok)
              (Packed53.rangeOne case8NBound_58_ok)))
          (Packed53.rangeSplit 60
            (Packed53.rangeOne case8NBound_59_ok)
            (Packed53.rangeSplit 61
              (Packed53.rangeOne case8NBound_60_ok)
              (Packed53.rangeOne case8NBound_61_ok)))))
      (Packed53.rangeSplit 68
        (Packed53.rangeSplit 65
          (Packed53.rangeSplit 63
            (Packed53.rangeOne case8NBound_62_ok)
            (Packed53.rangeSplit 64
              (Packed53.rangeOne case8NBound_63_ok)
              (Packed53.rangeOne case8NBound_64_ok)))
          (Packed53.rangeSplit 66
            (Packed53.rangeOne case8NBound_65_ok)
            (Packed53.rangeSplit 67
              (Packed53.rangeOne case8NBound_66_ok)
              (Packed53.rangeOne case8NBound_67_ok))))
        (Packed53.rangeSplit 71
          (Packed53.rangeSplit 69
            (Packed53.rangeOne case8NBound_68_ok)
            (Packed53.rangeSplit 70
              (Packed53.rangeOne case8NBound_69_ok)
              (Packed53.rangeOne case8NBound_70_ok)))
          (Packed53.rangeSplit 73
            (Packed53.rangeSplit 72
              (Packed53.rangeOne case8NBound_71_ok)
              (Packed53.rangeOne case8NBound_72_ok))
            (Packed53.rangeSplit 74
              (Packed53.rangeOne case8NBound_73_ok)
              (Packed53.rangeOne case8NBound_74_ok))))))
    (Packed53.rangeSplit 87
      (Packed53.rangeSplit 81
        (Packed53.rangeSplit 78
          (Packed53.rangeSplit 76
            (Packed53.rangeOne case8NBound_75_ok)
            (Packed53.rangeSplit 77
              (Packed53.rangeOne case8NBound_76_ok)
              (Packed53.rangeOne case8NBound_77_ok)))
          (Packed53.rangeSplit 79
            (Packed53.rangeOne case8NBound_78_ok)
            (Packed53.rangeSplit 80
              (Packed53.rangeOne case8NBound_79_ok)
              (Packed53.rangeOne case8NBound_80_ok))))
        (Packed53.rangeSplit 84
          (Packed53.rangeSplit 82
            (Packed53.rangeOne case8NBound_81_ok)
            (Packed53.rangeSplit 83
              (Packed53.rangeOne case8NBound_82_ok)
              (Packed53.rangeOne case8NBound_83_ok)))
          (Packed53.rangeSplit 85
            (Packed53.rangeOne case8NBound_84_ok)
            (Packed53.rangeSplit 86
              (Packed53.rangeOne case8NBound_85_ok)
              (Packed53.rangeOne case8NBound_86_ok)))))
      (Packed53.rangeSplit 93
        (Packed53.rangeSplit 90
          (Packed53.rangeSplit 88
            (Packed53.rangeOne case8NBound_87_ok)
            (Packed53.rangeSplit 89
              (Packed53.rangeOne case8NBound_88_ok)
              (Packed53.rangeOne case8NBound_89_ok)))
          (Packed53.rangeSplit 91
            (Packed53.rangeOne case8NBound_90_ok)
            (Packed53.rangeSplit 92
              (Packed53.rangeOne case8NBound_91_ok)
              (Packed53.rangeOne case8NBound_92_ok))))
        (Packed53.rangeSplit 96
          (Packed53.rangeSplit 94
            (Packed53.rangeOne case8NBound_93_ok)
            (Packed53.rangeSplit 95
              (Packed53.rangeOne case8NBound_94_ok)
              (Packed53.rangeOne case8NBound_95_ok)))
          (Packed53.rangeSplit 98
            (Packed53.rangeSplit 97
              (Packed53.rangeOne case8NBound_96_ok)
              (Packed53.rangeOne case8NBound_97_ok))
            (Packed53.rangeSplit 99
              (Packed53.rangeOne case8NBound_98_ok)
              (Packed53.rangeOne case8NBound_99_ok)))))))

theorem case8MRow_bind_c1 (i : ℕ) (h1 : 50 ≤ i) (h2 : i < 100) :
    case8MRows_1.getD (i - 50) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 75
    (Packed53.rangeSplit 62
      (Packed53.rangeSplit 56
        (Packed53.rangeSplit 53
          (Packed53.rangeSplit 51
            (Packed53.rangeOne case8MRow_50_bind)
            (Packed53.rangeSplit 52
              (Packed53.rangeOne case8MRow_51_bind)
              (Packed53.rangeOne case8MRow_52_bind)))
          (Packed53.rangeSplit 54
            (Packed53.rangeOne case8MRow_53_bind)
            (Packed53.rangeSplit 55
              (Packed53.rangeOne case8MRow_54_bind)
              (Packed53.rangeOne case8MRow_55_bind))))
        (Packed53.rangeSplit 59
          (Packed53.rangeSplit 57
            (Packed53.rangeOne case8MRow_56_bind)
            (Packed53.rangeSplit 58
              (Packed53.rangeOne case8MRow_57_bind)
              (Packed53.rangeOne case8MRow_58_bind)))
          (Packed53.rangeSplit 60
            (Packed53.rangeOne case8MRow_59_bind)
            (Packed53.rangeSplit 61
              (Packed53.rangeOne case8MRow_60_bind)
              (Packed53.rangeOne case8MRow_61_bind)))))
      (Packed53.rangeSplit 68
        (Packed53.rangeSplit 65
          (Packed53.rangeSplit 63
            (Packed53.rangeOne case8MRow_62_bind)
            (Packed53.rangeSplit 64
              (Packed53.rangeOne case8MRow_63_bind)
              (Packed53.rangeOne case8MRow_64_bind)))
          (Packed53.rangeSplit 66
            (Packed53.rangeOne case8MRow_65_bind)
            (Packed53.rangeSplit 67
              (Packed53.rangeOne case8MRow_66_bind)
              (Packed53.rangeOne case8MRow_67_bind))))
        (Packed53.rangeSplit 71
          (Packed53.rangeSplit 69
            (Packed53.rangeOne case8MRow_68_bind)
            (Packed53.rangeSplit 70
              (Packed53.rangeOne case8MRow_69_bind)
              (Packed53.rangeOne case8MRow_70_bind)))
          (Packed53.rangeSplit 73
            (Packed53.rangeSplit 72
              (Packed53.rangeOne case8MRow_71_bind)
              (Packed53.rangeOne case8MRow_72_bind))
            (Packed53.rangeSplit 74
              (Packed53.rangeOne case8MRow_73_bind)
              (Packed53.rangeOne case8MRow_74_bind))))))
    (Packed53.rangeSplit 87
      (Packed53.rangeSplit 81
        (Packed53.rangeSplit 78
          (Packed53.rangeSplit 76
            (Packed53.rangeOne case8MRow_75_bind)
            (Packed53.rangeSplit 77
              (Packed53.rangeOne case8MRow_76_bind)
              (Packed53.rangeOne case8MRow_77_bind)))
          (Packed53.rangeSplit 79
            (Packed53.rangeOne case8MRow_78_bind)
            (Packed53.rangeSplit 80
              (Packed53.rangeOne case8MRow_79_bind)
              (Packed53.rangeOne case8MRow_80_bind))))
        (Packed53.rangeSplit 84
          (Packed53.rangeSplit 82
            (Packed53.rangeOne case8MRow_81_bind)
            (Packed53.rangeSplit 83
              (Packed53.rangeOne case8MRow_82_bind)
              (Packed53.rangeOne case8MRow_83_bind)))
          (Packed53.rangeSplit 85
            (Packed53.rangeOne case8MRow_84_bind)
            (Packed53.rangeSplit 86
              (Packed53.rangeOne case8MRow_85_bind)
              (Packed53.rangeOne case8MRow_86_bind)))))
      (Packed53.rangeSplit 93
        (Packed53.rangeSplit 90
          (Packed53.rangeSplit 88
            (Packed53.rangeOne case8MRow_87_bind)
            (Packed53.rangeSplit 89
              (Packed53.rangeOne case8MRow_88_bind)
              (Packed53.rangeOne case8MRow_89_bind)))
          (Packed53.rangeSplit 91
            (Packed53.rangeOne case8MRow_90_bind)
            (Packed53.rangeSplit 92
              (Packed53.rangeOne case8MRow_91_bind)
              (Packed53.rangeOne case8MRow_92_bind))))
        (Packed53.rangeSplit 96
          (Packed53.rangeSplit 94
            (Packed53.rangeOne case8MRow_93_bind)
            (Packed53.rangeSplit 95
              (Packed53.rangeOne case8MRow_94_bind)
              (Packed53.rangeOne case8MRow_95_bind)))
          (Packed53.rangeSplit 98
            (Packed53.rangeSplit 97
              (Packed53.rangeOne case8MRow_96_bind)
              (Packed53.rangeOne case8MRow_97_bind))
            (Packed53.rangeSplit 99
              (Packed53.rangeOne case8MRow_98_bind)
              (Packed53.rangeOne case8MRow_99_bind)))))))

theorem case8Row_ok_c1 (i : ℕ) (h1 : 50 ≤ i) (h2 : i < 100) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MRows_1.getD (i - 50) []) case8NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 75
    (Packed53.rangeSplit 62
      (Packed53.rangeSplit 56
        (Packed53.rangeSplit 53
          (Packed53.rangeSplit 51
            (Packed53.rangeOne case8Row_50_ok)
            (Packed53.rangeSplit 52
              (Packed53.rangeOne case8Row_51_ok)
              (Packed53.rangeOne case8Row_52_ok)))
          (Packed53.rangeSplit 54
            (Packed53.rangeOne case8Row_53_ok)
            (Packed53.rangeSplit 55
              (Packed53.rangeOne case8Row_54_ok)
              (Packed53.rangeOne case8Row_55_ok))))
        (Packed53.rangeSplit 59
          (Packed53.rangeSplit 57
            (Packed53.rangeOne case8Row_56_ok)
            (Packed53.rangeSplit 58
              (Packed53.rangeOne case8Row_57_ok)
              (Packed53.rangeOne case8Row_58_ok)))
          (Packed53.rangeSplit 60
            (Packed53.rangeOne case8Row_59_ok)
            (Packed53.rangeSplit 61
              (Packed53.rangeOne case8Row_60_ok)
              (Packed53.rangeOne case8Row_61_ok)))))
      (Packed53.rangeSplit 68
        (Packed53.rangeSplit 65
          (Packed53.rangeSplit 63
            (Packed53.rangeOne case8Row_62_ok)
            (Packed53.rangeSplit 64
              (Packed53.rangeOne case8Row_63_ok)
              (Packed53.rangeOne case8Row_64_ok)))
          (Packed53.rangeSplit 66
            (Packed53.rangeOne case8Row_65_ok)
            (Packed53.rangeSplit 67
              (Packed53.rangeOne case8Row_66_ok)
              (Packed53.rangeOne case8Row_67_ok))))
        (Packed53.rangeSplit 71
          (Packed53.rangeSplit 69
            (Packed53.rangeOne case8Row_68_ok)
            (Packed53.rangeSplit 70
              (Packed53.rangeOne case8Row_69_ok)
              (Packed53.rangeOne case8Row_70_ok)))
          (Packed53.rangeSplit 73
            (Packed53.rangeSplit 72
              (Packed53.rangeOne case8Row_71_ok)
              (Packed53.rangeOne case8Row_72_ok))
            (Packed53.rangeSplit 74
              (Packed53.rangeOne case8Row_73_ok)
              (Packed53.rangeOne case8Row_74_ok))))))
    (Packed53.rangeSplit 87
      (Packed53.rangeSplit 81
        (Packed53.rangeSplit 78
          (Packed53.rangeSplit 76
            (Packed53.rangeOne case8Row_75_ok)
            (Packed53.rangeSplit 77
              (Packed53.rangeOne case8Row_76_ok)
              (Packed53.rangeOne case8Row_77_ok)))
          (Packed53.rangeSplit 79
            (Packed53.rangeOne case8Row_78_ok)
            (Packed53.rangeSplit 80
              (Packed53.rangeOne case8Row_79_ok)
              (Packed53.rangeOne case8Row_80_ok))))
        (Packed53.rangeSplit 84
          (Packed53.rangeSplit 82
            (Packed53.rangeOne case8Row_81_ok)
            (Packed53.rangeSplit 83
              (Packed53.rangeOne case8Row_82_ok)
              (Packed53.rangeOne case8Row_83_ok)))
          (Packed53.rangeSplit 85
            (Packed53.rangeOne case8Row_84_ok)
            (Packed53.rangeSplit 86
              (Packed53.rangeOne case8Row_85_ok)
              (Packed53.rangeOne case8Row_86_ok)))))
      (Packed53.rangeSplit 93
        (Packed53.rangeSplit 90
          (Packed53.rangeSplit 88
            (Packed53.rangeOne case8Row_87_ok)
            (Packed53.rangeSplit 89
              (Packed53.rangeOne case8Row_88_ok)
              (Packed53.rangeOne case8Row_89_ok)))
          (Packed53.rangeSplit 91
            (Packed53.rangeOne case8Row_90_ok)
            (Packed53.rangeSplit 92
              (Packed53.rangeOne case8Row_91_ok)
              (Packed53.rangeOne case8Row_92_ok))))
        (Packed53.rangeSplit 96
          (Packed53.rangeSplit 94
            (Packed53.rangeOne case8Row_93_ok)
            (Packed53.rangeSplit 95
              (Packed53.rangeOne case8Row_94_ok)
              (Packed53.rangeOne case8Row_95_ok)))
          (Packed53.rangeSplit 98
            (Packed53.rangeSplit 97
              (Packed53.rangeOne case8Row_96_ok)
              (Packed53.rangeOne case8Row_97_ok))
            (Packed53.rangeSplit 99
              (Packed53.rangeOne case8Row_98_ok)
              (Packed53.rangeOne case8Row_99_ok)))))))

end Conjectures.Erdos.P931
