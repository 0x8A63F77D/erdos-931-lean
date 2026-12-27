module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case2.FiveThreeCase2NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case2MRow_60 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 60 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_60_bind : case2MRow_60 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 60 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_60_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 60 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_60_ok : checkLimbsB 32 4294967296 1009 1050 60 0 (spComb 0 case2MRow_60 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_61 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 61 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_61_bind : case2MRow_61 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 61 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_61_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 61 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_61_ok : checkLimbsB 32 4294967296 1009 1050 61 0 (spComb 0 case2MRow_61 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_62 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 62 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_62_bind : case2MRow_62 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 62 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_62_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 62 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_62_ok : checkLimbsB 32 4294967296 1009 1050 62 0 (spComb 0 case2MRow_62 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_63 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 63 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_63_bind : case2MRow_63 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 63 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_63_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 63 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_63_ok : checkLimbsB 32 4294967296 1009 1050 63 0 (spComb 0 case2MRow_63 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_64 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 64 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_64_bind : case2MRow_64 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 64 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_64_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 64 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_64_ok : checkLimbsB 32 4294967296 1009 1050 64 0 (spComb 0 case2MRow_64 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_65 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 65 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_65_bind : case2MRow_65 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 65 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_65_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 65 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_65_ok : checkLimbsB 32 4294967296 1009 1050 65 0 (spComb 0 case2MRow_65 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_66 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 66 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_66_bind : case2MRow_66 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 66 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_66_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 66 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_66_ok : checkLimbsB 32 4294967296 1009 1050 66 0 (spComb 0 case2MRow_66 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_67 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 67 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_67_bind : case2MRow_67 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 67 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_67_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 67 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_67_ok : checkLimbsB 32 4294967296 1009 1050 67 0 (spComb 0 case2MRow_67 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_68 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 68 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_68_bind : case2MRow_68 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 68 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_68_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 68 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_68_ok : checkLimbsB 32 4294967296 1009 1050 68 0 (spComb 0 case2MRow_68 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_69 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 69 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_69_bind : case2MRow_69 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 69 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_69_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 69 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_69_ok : checkLimbsB 32 4294967296 1009 1050 69 0 (spComb 0 case2MRow_69 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_70 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 70 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_70_bind : case2MRow_70 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 70 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_70_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 70 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_70_ok : checkLimbsB 32 4294967296 1009 1050 70 0 (spComb 0 case2MRow_70 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_71 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 71 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_71_bind : case2MRow_71 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 71 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_71_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 71 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_71_ok : checkLimbsB 32 4294967296 1009 1050 71 0 (spComb 0 case2MRow_71 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_72 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 72 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_72_bind : case2MRow_72 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 72 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_72_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 72 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_72_ok : checkLimbsB 32 4294967296 1009 1050 72 0 (spComb 0 case2MRow_72 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_73 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 73 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_73_bind : case2MRow_73 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 73 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_73_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 73 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_73_ok : checkLimbsB 32 4294967296 1009 1050 73 0 (spComb 0 case2MRow_73 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_74 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 74 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_74_bind : case2MRow_74 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 74 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_74_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 74 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_74_ok : checkLimbsB 32 4294967296 1009 1050 74 0 (spComb 0 case2MRow_74 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_75 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 75 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_75_bind : case2MRow_75 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 75 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_75_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 75 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_75_ok : checkLimbsB 32 4294967296 1009 1050 75 0 (spComb 0 case2MRow_75 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_76 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 76 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_76_bind : case2MRow_76 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 76 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_76_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 76 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_76_ok : checkLimbsB 32 4294967296 1009 1050 76 0 (spComb 0 case2MRow_76 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_77 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 77 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_77_bind : case2MRow_77 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 77 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_77_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 77 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_77_ok : checkLimbsB 32 4294967296 1009 1050 77 0 (spComb 0 case2MRow_77 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_78 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 78 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_78_bind : case2MRow_78 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 78 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_78_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 78 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_78_ok : checkLimbsB 32 4294967296 1009 1050 78 0 (spComb 0 case2MRow_78 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_79 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 79 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_79_bind : case2MRow_79 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 79 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_79_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 79 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_79_ok : checkLimbsB 32 4294967296 1009 1050 79 0 (spComb 0 case2MRow_79 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_80 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 80 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_80_bind : case2MRow_80 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 80 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_80_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 80 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_80_ok : checkLimbsB 32 4294967296 1009 1050 80 0 (spComb 0 case2MRow_80 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_81 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 81 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_81_bind : case2MRow_81 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 81 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_81_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 81 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_81_ok : checkLimbsB 32 4294967296 1009 1050 81 0 (spComb 0 case2MRow_81 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_82 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 82 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_82_bind : case2MRow_82 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 82 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_82_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 82 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_82_ok : checkLimbsB 32 4294967296 1009 1050 82 0 (spComb 0 case2MRow_82 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_83 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 83 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_83_bind : case2MRow_83 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 83 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_83_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 83 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_83_ok : checkLimbsB 32 4294967296 1009 1050 83 0 (spComb 0 case2MRow_83 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_84 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 84 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_84_bind : case2MRow_84 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 84 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_84_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 84 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_84_ok : checkLimbsB 32 4294967296 1009 1050 84 0 (spComb 0 case2MRow_84 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_85 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 85 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_85_bind : case2MRow_85 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 85 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_85_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 85 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_85_ok : checkLimbsB 32 4294967296 1009 1050 85 0 (spComb 0 case2MRow_85 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_86 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 86 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_86_bind : case2MRow_86 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 86 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_86_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 86 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_86_ok : checkLimbsB 32 4294967296 1009 1050 86 0 (spComb 0 case2MRow_86 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_87 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 87 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_87_bind : case2MRow_87 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 87 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_87_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 87 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_87_ok : checkLimbsB 32 4294967296 1009 1050 87 0 (spComb 0 case2MRow_87 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_88 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 88 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_88_bind : case2MRow_88 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 88 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_88_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 88 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_88_ok : checkLimbsB 32 4294967296 1009 1050 88 0 (spComb 0 case2MRow_88 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_89 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 89 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_89_bind : case2MRow_89 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 89 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_89_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 89 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_89_ok : checkLimbsB 32 4294967296 1009 1050 89 0 (spComb 0 case2MRow_89 case2NPacked) = true := case2Product (by decide +kernel)

end Conjectures.Erdos.P931
