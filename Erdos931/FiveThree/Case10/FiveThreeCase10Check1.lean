module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case10.FiveThreeCase10NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case10MRow_60 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 60 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_60_bind : case10MRow_60 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 60 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_60_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 60 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_60_ok : checkLimbsB 32 4294967296 1009 1017 60 0 (spComb 0 case10MRow_60 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_61 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 61 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_61_bind : case10MRow_61 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 61 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_61_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 61 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_61_ok : checkLimbsB 32 4294967296 1009 1017 61 0 (spComb 0 case10MRow_61 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_62 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 62 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_62_bind : case10MRow_62 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 62 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_62_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 62 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_62_ok : checkLimbsB 32 4294967296 1009 1017 62 0 (spComb 0 case10MRow_62 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_63 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 63 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_63_bind : case10MRow_63 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 63 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_63_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 63 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_63_ok : checkLimbsB 32 4294967296 1009 1017 63 0 (spComb 0 case10MRow_63 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_64 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 64 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_64_bind : case10MRow_64 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 64 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_64_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 64 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_64_ok : checkLimbsB 32 4294967296 1009 1017 64 0 (spComb 0 case10MRow_64 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_65 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 65 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_65_bind : case10MRow_65 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 65 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_65_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 65 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_65_ok : checkLimbsB 32 4294967296 1009 1017 65 0 (spComb 0 case10MRow_65 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_66 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 66 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_66_bind : case10MRow_66 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 66 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_66_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 66 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_66_ok : checkLimbsB 32 4294967296 1009 1017 66 0 (spComb 0 case10MRow_66 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_67 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 67 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_67_bind : case10MRow_67 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 67 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_67_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 67 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_67_ok : checkLimbsB 32 4294967296 1009 1017 67 0 (spComb 0 case10MRow_67 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_68 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 68 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_68_bind : case10MRow_68 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 68 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_68_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 68 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_68_ok : checkLimbsB 32 4294967296 1009 1017 68 0 (spComb 0 case10MRow_68 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_69 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 69 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_69_bind : case10MRow_69 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 69 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_69_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 69 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_69_ok : checkLimbsB 32 4294967296 1009 1017 69 0 (spComb 0 case10MRow_69 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_70 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 70 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_70_bind : case10MRow_70 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 70 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_70_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 70 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_70_ok : checkLimbsB 32 4294967296 1009 1017 70 0 (spComb 0 case10MRow_70 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_71 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 71 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_71_bind : case10MRow_71 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 71 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_71_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 71 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_71_ok : checkLimbsB 32 4294967296 1009 1017 71 0 (spComb 0 case10MRow_71 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_72 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 72 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_72_bind : case10MRow_72 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 72 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_72_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 72 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_72_ok : checkLimbsB 32 4294967296 1009 1017 72 0 (spComb 0 case10MRow_72 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_73 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 73 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_73_bind : case10MRow_73 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 73 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_73_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 73 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_73_ok : checkLimbsB 32 4294967296 1009 1017 73 0 (spComb 0 case10MRow_73 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_74 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 74 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_74_bind : case10MRow_74 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 74 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_74_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 74 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_74_ok : checkLimbsB 32 4294967296 1009 1017 74 0 (spComb 0 case10MRow_74 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_75 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 75 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_75_bind : case10MRow_75 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 75 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_75_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 75 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_75_ok : checkLimbsB 32 4294967296 1009 1017 75 0 (spComb 0 case10MRow_75 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_76 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 76 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_76_bind : case10MRow_76 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 76 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_76_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 76 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_76_ok : checkLimbsB 32 4294967296 1009 1017 76 0 (spComb 0 case10MRow_76 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_77 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 77 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_77_bind : case10MRow_77 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 77 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_77_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 77 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_77_ok : checkLimbsB 32 4294967296 1009 1017 77 0 (spComb 0 case10MRow_77 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_78 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 78 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_78_bind : case10MRow_78 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 78 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_78_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 78 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_78_ok : checkLimbsB 32 4294967296 1009 1017 78 0 (spComb 0 case10MRow_78 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_79 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 79 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_79_bind : case10MRow_79 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 79 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_79_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 79 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_79_ok : checkLimbsB 32 4294967296 1009 1017 79 0 (spComb 0 case10MRow_79 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_80 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 80 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_80_bind : case10MRow_80 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 80 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_80_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 80 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_80_ok : checkLimbsB 32 4294967296 1009 1017 80 0 (spComb 0 case10MRow_80 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_81 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 81 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_81_bind : case10MRow_81 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 81 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_81_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 81 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_81_ok : checkLimbsB 32 4294967296 1009 1017 81 0 (spComb 0 case10MRow_81 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_82 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 82 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_82_bind : case10MRow_82 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 82 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_82_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 82 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_82_ok : checkLimbsB 32 4294967296 1009 1017 82 0 (spComb 0 case10MRow_82 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_83 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 83 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_83_bind : case10MRow_83 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 83 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_83_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 83 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_83_ok : checkLimbsB 32 4294967296 1009 1017 83 0 (spComb 0 case10MRow_83 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_84 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 84 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_84_bind : case10MRow_84 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 84 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_84_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 84 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_84_ok : checkLimbsB 32 4294967296 1009 1017 84 0 (spComb 0 case10MRow_84 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_85 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 85 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_85_bind : case10MRow_85 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 85 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_85_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 85 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_85_ok : checkLimbsB 32 4294967296 1009 1017 85 0 (spComb 0 case10MRow_85 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_86 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 86 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_86_bind : case10MRow_86 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 86 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_86_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 86 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_86_ok : checkLimbsB 32 4294967296 1009 1017 86 0 (spComb 0 case10MRow_86 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_87 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 87 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_87_bind : case10MRow_87 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 87 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_87_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 87 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_87_ok : checkLimbsB 32 4294967296 1009 1017 87 0 (spComb 0 case10MRow_87 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_88 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 88 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_88_bind : case10MRow_88 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 88 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_88_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 88 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_88_ok : checkLimbsB 32 4294967296 1009 1017 88 0 (spComb 0 case10MRow_88 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_89 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 89 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_89_bind : case10MRow_89 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 89 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_89_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 89 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_89_ok : checkLimbsB 32 4294967296 1009 1017 89 0 (spComb 0 case10MRow_89 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_90 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 90 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_90_bind : case10MRow_90 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 90 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_90_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 90 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_90_ok : checkLimbsB 32 4294967296 1009 1017 90 0 (spComb 0 case10MRow_90 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_91 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 91 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_91_bind : case10MRow_91 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 91 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_91_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 91 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_91_ok : checkLimbsB 32 4294967296 1009 1017 91 0 (spComb 0 case10MRow_91 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_92 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 92 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_92_bind : case10MRow_92 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 92 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_92_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 92 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_92_ok : checkLimbsB 32 4294967296 1009 1017 92 0 (spComb 0 case10MRow_92 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_93 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 93 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_93_bind : case10MRow_93 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 93 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_93_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 93 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_93_ok : checkLimbsB 32 4294967296 1009 1017 93 0 (spComb 0 case10MRow_93 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_94 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 94 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_94_bind : case10MRow_94 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 94 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_94_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 94 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_94_ok : checkLimbsB 32 4294967296 1009 1017 94 0 (spComb 0 case10MRow_94 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_95 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 95 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_95_bind : case10MRow_95 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 95 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_95_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 95 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_95_ok : checkLimbsB 32 4294967296 1009 1017 95 0 (spComb 0 case10MRow_95 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_96 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 96 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_96_bind : case10MRow_96 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 96 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_96_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 96 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_96_ok : checkLimbsB 32 4294967296 1009 1017 96 0 (spComb 0 case10MRow_96 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_97 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 97 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_97_bind : case10MRow_97 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 97 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_97_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 97 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_97_ok : checkLimbsB 32 4294967296 1009 1017 97 0 (spComb 0 case10MRow_97 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_98 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 98 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_98_bind : case10MRow_98 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 98 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_98_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 98 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_98_ok : checkLimbsB 32 4294967296 1009 1017 98 0 (spComb 0 case10MRow_98 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_99 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 99 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_99_bind : case10MRow_99 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 99 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_99_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 99 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_99_ok : checkLimbsB 32 4294967296 1009 1017 99 0 (spComb 0 case10MRow_99 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_100 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 100 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_100_bind : case10MRow_100 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 100 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_100_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 100 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_100_ok : checkLimbsB 32 4294967296 1009 1017 100 0 (spComb 0 case10MRow_100 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_101 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 101 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_101_bind : case10MRow_101 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 101 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_101_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 101 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_101_ok : checkLimbsB 32 4294967296 1009 1017 101 0 (spComb 0 case10MRow_101 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_102 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 102 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_102_bind : case10MRow_102 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 102 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_102_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 102 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_102_ok : checkLimbsB 32 4294967296 1009 1017 102 0 (spComb 0 case10MRow_102 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_103 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 103 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_103_bind : case10MRow_103 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 103 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_103_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 103 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_103_ok : checkLimbsB 32 4294967296 1009 1017 103 0 (spComb 0 case10MRow_103 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_104 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 104 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_104_bind : case10MRow_104 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 104 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_104_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 104 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_104_ok : checkLimbsB 32 4294967296 1009 1017 104 0 (spComb 0 case10MRow_104 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_105 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 105 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_105_bind : case10MRow_105 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 105 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_105_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 105 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_105_ok : checkLimbsB 32 4294967296 1009 1017 105 0 (spComb 0 case10MRow_105 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_106 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 106 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_106_bind : case10MRow_106 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 106 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_106_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 106 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_106_ok : checkLimbsB 32 4294967296 1009 1017 106 0 (spComb 0 case10MRow_106 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_107 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 107 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_107_bind : case10MRow_107 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 107 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_107_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 107 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_107_ok : checkLimbsB 32 4294967296 1009 1017 107 0 (spComb 0 case10MRow_107 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_108 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 108 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_108_bind : case10MRow_108 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 108 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_108_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 108 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_108_ok : checkLimbsB 32 4294967296 1009 1017 108 0 (spComb 0 case10MRow_108 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_109 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 109 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_109_bind : case10MRow_109 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 109 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_109_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 109 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_109_ok : checkLimbsB 32 4294967296 1009 1017 109 0 (spComb 0 case10MRow_109 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_110 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 110 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_110_bind : case10MRow_110 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 110 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_110_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 110 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_110_ok : checkLimbsB 32 4294967296 1009 1017 110 0 (spComb 0 case10MRow_110 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_111 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 111 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_111_bind : case10MRow_111 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 111 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_111_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 111 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_111_ok : checkLimbsB 32 4294967296 1009 1017 111 0 (spComb 0 case10MRow_111 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_112 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 112 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_112_bind : case10MRow_112 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 112 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_112_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 112 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_112_ok : checkLimbsB 32 4294967296 1009 1017 112 0 (spComb 0 case10MRow_112 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_113 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 113 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_113_bind : case10MRow_113 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 113 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_113_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 113 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_113_ok : checkLimbsB 32 4294967296 1009 1017 113 0 (spComb 0 case10MRow_113 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_114 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 114 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_114_bind : case10MRow_114 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 114 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_114_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 114 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_114_ok : checkLimbsB 32 4294967296 1009 1017 114 0 (spComb 0 case10MRow_114 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_115 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 115 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_115_bind : case10MRow_115 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 115 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_115_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 115 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_115_ok : checkLimbsB 32 4294967296 1009 1017 115 0 (spComb 0 case10MRow_115 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_116 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 116 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_116_bind : case10MRow_116 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 116 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_116_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 116 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_116_ok : checkLimbsB 32 4294967296 1009 1017 116 0 (spComb 0 case10MRow_116 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_117 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 117 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_117_bind : case10MRow_117 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 117 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_117_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 117 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_117_ok : checkLimbsB 32 4294967296 1009 1017 117 0 (spComb 0 case10MRow_117 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_118 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 118 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_118_bind : case10MRow_118 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 118 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_118_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 118 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_118_ok : checkLimbsB 32 4294967296 1009 1017 118 0 (spComb 0 case10MRow_118 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_119 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 119 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_119_bind : case10MRow_119 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 119 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_119_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 119 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_119_ok : checkLimbsB 32 4294967296 1009 1017 119 0 (spComb 0 case10MRow_119 case10NPacked) = true := case10Product (by decide +kernel)

end Conjectures.Erdos.P931
