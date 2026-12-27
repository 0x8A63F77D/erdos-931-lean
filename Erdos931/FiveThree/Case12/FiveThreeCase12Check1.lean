module
public import Erdos931.FiveThree.Case12.FiveThreeCase12Data

@[expose] public section

namespace Conjectures.Erdos.P931
open Packed53.Width30

def case12MRow_62 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 62 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_62_bind : case12MRow_62 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 62 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_62_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 62 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_62_ok : checkLimbsB 30 1073741824 1009 372 62 0 (spComb 0 case12MRow_62 case12NPacked) = true := case12Product (cached tabU2 tabV2 tabS62 (by decide +kernel))

def case12MRow_63 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 63 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_63_bind : case12MRow_63 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 63 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_63_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 63 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_63_ok : checkLimbsB 30 1073741824 1009 372 63 0 (spComb 0 case12MRow_63 case12NPacked) = true := case12Product (cached tabU2 tabV2 tabS63 (by decide +kernel))

def case12MRow_64 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 64 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_64_bind : case12MRow_64 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 64 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_64_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 64 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_64_ok : checkLimbsB 30 1073741824 1009 372 64 0 (spComb 0 case12MRow_64 case12NPacked) = true := case12Product (cached tabU2 tabV2 tabS64 (by decide +kernel))

def case12MRow_65 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 65 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_65_bind : case12MRow_65 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 65 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_65_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 65 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_65_ok : checkLimbsB 30 1073741824 1009 372 65 0 (spComb 0 case12MRow_65 case12NPacked) = true := case12Product (cached tabU2 tabV2 tabS65 (by decide +kernel))

def case12MRow_66 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 66 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_66_bind : case12MRow_66 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 66 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_66_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 66 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_66_ok : checkLimbsB 30 1073741824 1009 372 66 0 (spComb 0 case12MRow_66 case12NPacked) = true := case12Product (cached tabU2 tabV2 tabS73 (by decide +kernel))

def case12MRow_67 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 67 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_67_bind : case12MRow_67 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 67 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_67_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 67 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_67_ok : checkLimbsB 30 1073741824 1009 372 67 0 (spComb 0 case12MRow_67 case12NPacked) = true := case12Product (cached tabU2 tabV3 tabS62 (by decide +kernel))

def case12MRow_68 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 68 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_68_bind : case12MRow_68 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 68 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_68_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 68 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_68_ok : checkLimbsB 30 1073741824 1009 372 68 0 (spComb 0 case12MRow_68 case12NPacked) = true := case12Product (cached tabU2 tabV3 tabS63 (by decide +kernel))

def case12MRow_69 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 69 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_69_bind : case12MRow_69 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 69 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_69_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 69 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_69_ok : checkLimbsB 30 1073741824 1009 372 69 0 (spComb 0 case12MRow_69 case12NPacked) = true := case12Product (cached tabU2 tabV3 tabS64 (by decide +kernel))

def case12MRow_70 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 70 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_70_bind : case12MRow_70 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 70 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_70_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 70 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_70_ok : checkLimbsB 30 1073741824 1009 372 70 0 (spComb 0 case12MRow_70 case12NPacked) = true := case12Product (cached tabU2 tabV3 tabS65 (by decide +kernel))

def case12MRow_71 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 71 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_71_bind : case12MRow_71 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 71 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_71_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 71 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_71_ok : checkLimbsB 30 1073741824 1009 372 71 0 (spComb 0 case12MRow_71 case12NPacked) = true := case12Product (cached tabU2 tabV3 tabS66 (by decide +kernel))

def case12MRow_72 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 72 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_72_bind : case12MRow_72 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 72 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_72_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 72 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_72_ok : checkLimbsB 30 1073741824 1009 372 72 0 (spComb 0 case12MRow_72 case12NPacked) = true := case12Product (cached tabU2 tabV3 tabS73 (by decide +kernel))

def case12MRow_73 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 73 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_73_bind : case12MRow_73 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 73 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_73_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 73 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_73_ok : checkLimbsB 30 1073741824 1009 372 73 0 (spComb 0 case12MRow_73 case12NPacked) = true := case12Product (cached tabU2 tabV3 tabS74 (by decide +kernel))

def case12MRow_74 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 74 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_74_bind : case12MRow_74 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 74 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_74_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 74 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_74_ok : checkLimbsB 30 1073741824 1009 372 74 0 (spComb 0 case12MRow_74 case12NPacked) = true := case12Product (cached tabU2 tabV3 tabS75 (by decide +kernel))

def case12MRow_75 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 75 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_75_bind : case12MRow_75 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 75 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_75_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 75 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_75_ok : checkLimbsB 30 1073741824 1009 372 75 0 (spComb 0 case12MRow_75 case12NPacked) = true := case12Product (cached tabU2 tabV3 tabS77 (by decide +kernel))

def case12MRow_76 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 76 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_76_bind : case12MRow_76 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 76 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_76_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 76 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_76_ok : checkLimbsB 30 1073741824 1009 372 76 0 (spComb 0 case12MRow_76 case12NPacked) = true := case12Product (cached tabU4 tabV0 tabS21 (by decide +kernel))

def case12MRow_77 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 77 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_77_bind : case12MRow_77 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 77 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_77_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 77 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_77_ok : checkLimbsB 30 1073741824 1009 372 77 0 (spComb 0 case12MRow_77 case12NPacked) = true := case12Product (cached tabU4 tabV0 tabS22 (by decide +kernel))

def case12MRow_78 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 78 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_78_bind : case12MRow_78 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 78 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_78_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 78 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_78_ok : checkLimbsB 30 1073741824 1009 372 78 0 (spComb 0 case12MRow_78 case12NPacked) = true := case12Product (cached tabU4 tabV1 tabS62 (by decide +kernel))

def case12MRow_79 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 79 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_79_bind : case12MRow_79 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 79 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_79_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 79 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_79_ok : checkLimbsB 30 1073741824 1009 372 79 0 (spComb 0 case12MRow_79 case12NPacked) = true := case12Product (cached tabU4 tabV2 tabS62 (by decide +kernel))

def case12MRow_80 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 80 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_80_bind : case12MRow_80 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 80 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_80_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 80 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_80_ok : checkLimbsB 30 1073741824 1009 372 80 0 (spComb 0 case12MRow_80 case12NPacked) = true := case12Product (cached tabU4 tabV2 tabS63 (by decide +kernel))

def case12MRow_81 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 81 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_81_bind : case12MRow_81 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 81 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_81_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 81 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_81_ok : checkLimbsB 30 1073741824 1009 372 81 0 (spComb 0 case12MRow_81 case12NPacked) = true := case12Product (cached tabU4 tabV3 tabS62 (by decide +kernel))

def case12MRow_82 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 82 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_82_bind : case12MRow_82 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 82 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_82_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 82 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_82_ok : checkLimbsB 30 1073741824 1009 372 82 0 (spComb 0 case12MRow_82 case12NPacked) = true := case12Product (cached tabU4 tabV3 tabS63 (by decide +kernel))

def case12MRow_83 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 83 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_83_bind : case12MRow_83 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 83 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_83_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 83 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_83_ok : checkLimbsB 30 1073741824 1009 372 83 0 (spComb 0 case12MRow_83 case12NPacked) = true := case12Product (cached tabU4 tabV3 tabS64 (by decide +kernel))

def case12MRow_84 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 84 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_84_bind : case12MRow_84 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 84 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_84_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 84 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_84_ok : checkLimbsB 30 1073741824 1009 372 84 0 (spComb 0 case12MRow_84 case12NPacked) = true := case12Product (cached tabU4 tabV3 tabS73 (by decide +kernel))

def case12MRow_85 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 85 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_85_bind : case12MRow_85 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 85 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_85_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 85 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_85_ok : checkLimbsB 30 1073741824 1009 372 85 0 (spComb 0 case12MRow_85 case12NPacked) = true := case12Product (cached tabU6 tabV3 tabS62 (by decide +kernel))

def case12MRow_86 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 86 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_86_bind : case12MRow_86 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 86 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_86_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 86 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_86_ok : checkLimbsB 30 1073741824 1009 372 86 0 (spComb 0 case12MRow_86 case12NPacked) = true := case12Product (cached tabU7 tabV0 tabS77 (by decide +kernel))

def case12MRow_87 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 87 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_87_bind : case12MRow_87 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 87 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_87_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 87 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_87_ok : checkLimbsB 30 1073741824 1009 372 87 0 (spComb 0 case12MRow_87 case12NPacked) = true := case12Product (cached tabU7 tabV0 tabS78 (by decide +kernel))

def case12MRow_88 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 88 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_88_bind : case12MRow_88 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 88 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_88_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 88 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_88_ok : checkLimbsB 30 1073741824 1009 372 88 0 (spComb 0 case12MRow_88 case12NPacked) = true := case12Product (cached tabU7 tabV0 tabS79 (by decide +kernel))

def case12MRow_89 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 89 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_89_bind : case12MRow_89 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 89 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_89_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 89 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_89_ok : checkLimbsB 30 1073741824 1009 372 89 0 (spComb 0 case12MRow_89 case12NPacked) = true := case12Product (cached tabU7 tabV0 tabS80 (by decide +kernel))

def case12MRow_90 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 90 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_90_bind : case12MRow_90 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 90 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_90_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 90 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_90_ok : checkLimbsB 30 1073741824 1009 372 90 0 (spComb 0 case12MRow_90 case12NPacked) = true := case12Product (cached tabU7 tabV0 tabS81 (by decide +kernel))

def case12MRow_91 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 91 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_91_bind : case12MRow_91 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 91 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_91_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 91 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_91_ok : checkLimbsB 30 1073741824 1009 372 91 0 (spComb 0 case12MRow_91 case12NPacked) = true := case12Product (cached tabU7 tabV0 tabS82 (by decide +kernel))

def case12MRow_92 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 92 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_92_bind : case12MRow_92 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 92 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_92_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 92 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_92_ok : checkLimbsB 30 1073741824 1009 372 92 0 (spComb 0 case12MRow_92 case12NPacked) = true := case12Product (cached tabU7 tabV0 tabS83 (by decide +kernel))

def case12MRow_93 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 93 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_93_bind : case12MRow_93 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 93 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_93_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 93 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_93_ok : checkLimbsB 30 1073741824 1009 372 93 0 (spComb 0 case12MRow_93 case12NPacked) = true := case12Product (cached tabU7 tabV0 tabS84 (by decide +kernel))

def case12MRow_94 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 94 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_94_bind : case12MRow_94 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 94 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_94_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 94 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_94_ok : checkLimbsB 30 1073741824 1009 372 94 0 (spComb 0 case12MRow_94 case12NPacked) = true := case12Product (cached tabU7 tabV0 tabS85 (by decide +kernel))

def case12MRow_95 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 95 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_95_bind : case12MRow_95 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 95 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_95_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 95 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_95_ok : checkLimbsB 30 1073741824 1009 372 95 0 (spComb 0 case12MRow_95 case12NPacked) = true := case12Product (cached tabU7 tabV0 tabS27 (by decide +kernel))

def case12MRow_96 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 96 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_96_bind : case12MRow_96 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 96 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_96_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 96 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_96_ok : checkLimbsB 30 1073741824 1009 372 96 0 (spComb 0 case12MRow_96 case12NPacked) = true := case12Product (cached tabU7 tabV0 tabS28 (by decide +kernel))

def case12MRow_97 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 97 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_97_bind : case12MRow_97 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 97 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_97_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 97 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_97_ok : checkLimbsB 30 1073741824 1009 372 97 0 (spComb 0 case12MRow_97 case12NPacked) = true := case12Product (cached tabU7 tabV0 tabS29 (by decide +kernel))

def case12MRow_98 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 98 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_98_bind : case12MRow_98 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 98 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_98_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 98 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_98_ok : checkLimbsB 30 1073741824 1009 372 98 0 (spComb 0 case12MRow_98 case12NPacked) = true := case12Product (cached tabU7 tabV0 tabS30 (by decide +kernel))

def case12MRow_99 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 99 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_99_bind : case12MRow_99 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 99 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_99_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 99 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_99_ok : checkLimbsB 30 1073741824 1009 372 99 0 (spComb 0 case12MRow_99 case12NPacked) = true := case12Product (cached tabU7 tabV1 tabS77 (by decide +kernel))

def case12MRow_100 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 100 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_100_bind : case12MRow_100 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 100 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_100_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 100 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_100_ok : checkLimbsB 30 1073741824 1009 372 100 0 (spComb 0 case12MRow_100 case12NPacked) = true := case12Product (cached tabU7 tabV1 tabS78 (by decide +kernel))

def case12MRow_101 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 101 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_101_bind : case12MRow_101 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 101 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_101_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 101 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_101_ok : checkLimbsB 30 1073741824 1009 372 101 0 (spComb 0 case12MRow_101 case12NPacked) = true := case12Product (cached tabU7 tabV1 tabS79 (by decide +kernel))

def case12MRow_102 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 102 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_102_bind : case12MRow_102 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 102 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_102_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 102 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_102_ok : checkLimbsB 30 1073741824 1009 372 102 0 (spComb 0 case12MRow_102 case12NPacked) = true := case12Product (cached tabU7 tabV1 tabS80 (by decide +kernel))

def case12MRow_103 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 103 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_103_bind : case12MRow_103 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 103 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_103_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 103 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_103_ok : checkLimbsB 30 1073741824 1009 372 103 0 (spComb 0 case12MRow_103 case12NPacked) = true := case12Product (cached tabU7 tabV1 tabS27 (by decide +kernel))

def case12MRow_104 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 104 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_104_bind : case12MRow_104 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 104 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_104_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 104 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_104_ok : checkLimbsB 30 1073741824 1009 372 104 0 (spComb 0 case12MRow_104 case12NPacked) = true := case12Product (cached tabU7 tabV1 tabS28 (by decide +kernel))

def case12MRow_105 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 105 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_105_bind : case12MRow_105 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 105 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_105_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 105 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_105_ok : checkLimbsB 30 1073741824 1009 372 105 0 (spComb 0 case12MRow_105 case12NPacked) = true := case12Product (cached tabU7 tabV1 tabS29 (by decide +kernel))

def case12MRow_106 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 106 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_106_bind : case12MRow_106 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 106 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_106_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 106 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_106_ok : checkLimbsB 30 1073741824 1009 372 106 0 (spComb 0 case12MRow_106 case12NPacked) = true := case12Product (cached tabU7 tabV1 tabS30 (by decide +kernel))

def case12MRow_107 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 107 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_107_bind : case12MRow_107 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 107 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_107_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 107 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_107_ok : checkLimbsB 30 1073741824 1009 372 107 0 (spComb 0 case12MRow_107 case12NPacked) = true := case12Product (cached tabU7 tabV1 tabS31 (by decide +kernel))

def case12MRow_108 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 108 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_108_bind : case12MRow_108 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 108 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_108_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 108 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_108_ok : checkLimbsB 30 1073741824 1009 372 108 0 (spComb 0 case12MRow_108 case12NPacked) = true := case12Product (cached tabU7 tabV1 tabS17 (by decide +kernel))

def case12MRow_109 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 109 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_109_bind : case12MRow_109 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 109 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_109_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 109 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_109_ok : checkLimbsB 30 1073741824 1009 372 109 0 (spComb 0 case12MRow_109 case12NPacked) = true := case12Product (cached tabU7 tabV2 tabS77 (by decide +kernel))

def case12MRow_110 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 110 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_110_bind : case12MRow_110 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 110 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_110_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 110 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_110_ok : checkLimbsB 30 1073741824 1009 372 110 0 (spComb 0 case12MRow_110 case12NPacked) = true := case12Product (cached tabU7 tabV2 tabS78 (by decide +kernel))

def case12MRow_111 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 111 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_111_bind : case12MRow_111 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 111 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_111_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 111 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_111_ok : checkLimbsB 30 1073741824 1009 372 111 0 (spComb 0 case12MRow_111 case12NPacked) = true := case12Product (cached tabU7 tabV2 tabS27 (by decide +kernel))

def case12MRow_112 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 112 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_112_bind : case12MRow_112 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 112 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_112_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 112 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_112_ok : checkLimbsB 30 1073741824 1009 372 112 0 (spComb 0 case12MRow_112 case12NPacked) = true := case12Product (cached tabU7 tabV2 tabS28 (by decide +kernel))

def case12MRow_113 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 113 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_113_bind : case12MRow_113 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 113 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_113_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 113 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_113_ok : checkLimbsB 30 1073741824 1009 372 113 0 (spComb 0 case12MRow_113 case12NPacked) = true := case12Product (cached tabU7 tabV2 tabS29 (by decide +kernel))

def case12MRow_114 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 114 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_114_bind : case12MRow_114 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 114 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_114_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 114 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_114_ok : checkLimbsB 30 1073741824 1009 372 114 0 (spComb 0 case12MRow_114 case12NPacked) = true := case12Product (cached tabU7 tabV2 tabS30 (by decide +kernel))

def case12MRow_115 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 115 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_115_bind : case12MRow_115 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 115 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_115_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 115 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_115_ok : checkLimbsB 30 1073741824 1009 372 115 0 (spComb 0 case12MRow_115 case12NPacked) = true := case12Product (cached tabU7 tabV2 tabS31 (by decide +kernel))

def case12MRow_116 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 116 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_116_bind : case12MRow_116 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 116 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_116_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 116 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_116_ok : checkLimbsB 30 1073741824 1009 372 116 0 (spComb 0 case12MRow_116 case12NPacked) = true := case12Product (cached tabU7 tabV2 tabS32 (by decide +kernel))

def case12MRow_117 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 117 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_117_bind : case12MRow_117 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 117 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_117_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 117 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_117_ok : checkLimbsB 30 1073741824 1009 372 117 0 (spComb 0 case12MRow_117 case12NPacked) = true := case12Product (cached tabU7 tabV2 tabS17 (by decide +kernel))

def case12MRow_118 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 118 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_118_bind : case12MRow_118 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 118 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_118_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 118 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_118_ok : checkLimbsB 30 1073741824 1009 372 118 0 (spComb 0 case12MRow_118 case12NPacked) = true := case12Product (cached tabU7 tabV2 tabS18 (by decide +kernel))

def case12MRow_119 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 119 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_119_bind : case12MRow_119 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 119 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_119_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 119 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_119_ok : checkLimbsB 30 1073741824 1009 372 119 0 (spComb 0 case12MRow_119 case12NPacked) = true := case12Product (cached tabU7 tabV2 tabS19 (by decide +kernel))

def case12MRow_120 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 120 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_120_bind : case12MRow_120 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 120 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_120_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 120 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_120_ok : checkLimbsB 30 1073741824 1009 372 120 0 (spComb 0 case12MRow_120 case12NPacked) = true := case12Product (cached tabU7 tabV3 tabS42 (by decide +kernel))

def case12MRow_121 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 121 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_121_bind : case12MRow_121 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 121 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_121_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 121 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_121_ok : checkLimbsB 30 1073741824 1009 372 121 0 (spComb 0 case12MRow_121 case12NPacked) = true := case12Product (cached tabU7 tabV3 tabS43 (by decide +kernel))

def case12MRow_122 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 122 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_122_bind : case12MRow_122 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 122 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_122_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 122 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_122_ok : checkLimbsB 30 1073741824 1009 372 122 0 (spComb 0 case12MRow_122 case12NPacked) = true := case12Product (cached tabU7 tabV3 tabS44 (by decide +kernel))

def case12MRow_123 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 123 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_123_bind : case12MRow_123 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 123 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_123_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 123 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_123_ok : checkLimbsB 30 1073741824 1009 372 123 0 (spComb 0 case12MRow_123 case12NPacked) = true := case12Product (cached tabU7 tabV3 tabS45 (by decide +kernel))

end Conjectures.Erdos.P931
