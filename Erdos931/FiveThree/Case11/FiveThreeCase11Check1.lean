module
public import Erdos931.FiveThree.Case11.FiveThreeCase11Data

@[expose] public section

namespace Conjectures.Erdos.P931
open Packed53.Width30

def case11MRow_58 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 58 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_58_bind : case11MRow_58 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 58 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_58_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 58 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_58_ok : checkLimbsB 30 1073741824 1009 343 58 0 (spComb 0 case11MRow_58 case11NPacked) = true := case11Product (cached tabU7 tabV0 tabS78 (by decide +kernel))

def case11MRow_59 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 59 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_59_bind : case11MRow_59 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 59 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_59_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 59 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_59_ok : checkLimbsB 30 1073741824 1009 343 59 0 (spComb 0 case11MRow_59 case11NPacked) = true := case11Product (cached tabU7 tabV0 tabS79 (by decide +kernel))

def case11MRow_60 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 60 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_60_bind : case11MRow_60 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 60 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_60_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 60 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_60_ok : checkLimbsB 30 1073741824 1009 343 60 0 (spComb 0 case11MRow_60 case11NPacked) = true := case11Product (cached tabU7 tabV0 tabS80 (by decide +kernel))

def case11MRow_61 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 61 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_61_bind : case11MRow_61 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 61 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_61_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 61 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_61_ok : checkLimbsB 30 1073741824 1009 343 61 0 (spComb 0 case11MRow_61 case11NPacked) = true := case11Product (cached tabU7 tabV0 tabS81 (by decide +kernel))

def case11MRow_62 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 62 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_62_bind : case11MRow_62 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 62 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_62_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 62 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_62_ok : checkLimbsB 30 1073741824 1009 343 62 0 (spComb 0 case11MRow_62 case11NPacked) = true := case11Product (cached tabU7 tabV0 tabS82 (by decide +kernel))

def case11MRow_63 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 63 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_63_bind : case11MRow_63 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 63 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_63_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 63 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_63_ok : checkLimbsB 30 1073741824 1009 343 63 0 (spComb 0 case11MRow_63 case11NPacked) = true := case11Product (cached tabU7 tabV0 tabS83 (by decide +kernel))

def case11MRow_64 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 64 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_64_bind : case11MRow_64 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 64 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_64_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 64 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_64_ok : checkLimbsB 30 1073741824 1009 343 64 0 (spComb 0 case11MRow_64 case11NPacked) = true := case11Product (cached tabU7 tabV0 tabS84 (by decide +kernel))

def case11MRow_65 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 65 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_65_bind : case11MRow_65 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 65 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_65_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 65 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_65_ok : checkLimbsB 30 1073741824 1009 343 65 0 (spComb 0 case11MRow_65 case11NPacked) = true := case11Product (cached tabU7 tabV0 tabS85 (by decide +kernel))

def case11MRow_66 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 66 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_66_bind : case11MRow_66 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 66 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_66_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 66 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_66_ok : checkLimbsB 30 1073741824 1009 343 66 0 (spComb 0 case11MRow_66 case11NPacked) = true := case11Product (cached tabU7 tabV0 tabS27 (by decide +kernel))

def case11MRow_67 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 67 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_67_bind : case11MRow_67 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 67 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_67_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 67 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_67_ok : checkLimbsB 30 1073741824 1009 343 67 0 (spComb 0 case11MRow_67 case11NPacked) = true := case11Product (cached tabU7 tabV0 tabS28 (by decide +kernel))

def case11MRow_68 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 68 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_68_bind : case11MRow_68 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 68 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_68_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 68 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_68_ok : checkLimbsB 30 1073741824 1009 343 68 0 (spComb 0 case11MRow_68 case11NPacked) = true := case11Product (cached tabU7 tabV0 tabS29 (by decide +kernel))

def case11MRow_69 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 69 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_69_bind : case11MRow_69 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 69 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_69_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 69 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_69_ok : checkLimbsB 30 1073741824 1009 343 69 0 (spComb 0 case11MRow_69 case11NPacked) = true := case11Product (cached tabU7 tabV0 tabS30 (by decide +kernel))

def case11MRow_70 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 70 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_70_bind : case11MRow_70 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 70 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_70_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 70 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_70_ok : checkLimbsB 30 1073741824 1009 343 70 0 (spComb 0 case11MRow_70 case11NPacked) = true := case11Product (cached tabU7 tabV1 tabS77 (by decide +kernel))

def case11MRow_71 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 71 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_71_bind : case11MRow_71 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 71 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_71_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 71 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_71_ok : checkLimbsB 30 1073741824 1009 343 71 0 (spComb 0 case11MRow_71 case11NPacked) = true := case11Product (cached tabU7 tabV1 tabS78 (by decide +kernel))

def case11MRow_72 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 72 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_72_bind : case11MRow_72 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 72 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_72_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 72 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_72_ok : checkLimbsB 30 1073741824 1009 343 72 0 (spComb 0 case11MRow_72 case11NPacked) = true := case11Product (cached tabU7 tabV1 tabS79 (by decide +kernel))

def case11MRow_73 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 73 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_73_bind : case11MRow_73 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 73 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_73_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 73 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_73_ok : checkLimbsB 30 1073741824 1009 343 73 0 (spComb 0 case11MRow_73 case11NPacked) = true := case11Product (cached tabU7 tabV1 tabS80 (by decide +kernel))

def case11MRow_74 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 74 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_74_bind : case11MRow_74 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 74 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_74_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 74 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_74_ok : checkLimbsB 30 1073741824 1009 343 74 0 (spComb 0 case11MRow_74 case11NPacked) = true := case11Product (cached tabU7 tabV1 tabS27 (by decide +kernel))

def case11MRow_75 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 75 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_75_bind : case11MRow_75 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 75 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_75_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 75 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_75_ok : checkLimbsB 30 1073741824 1009 343 75 0 (spComb 0 case11MRow_75 case11NPacked) = true := case11Product (cached tabU7 tabV1 tabS28 (by decide +kernel))

def case11MRow_76 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 76 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_76_bind : case11MRow_76 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 76 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_76_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 76 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_76_ok : checkLimbsB 30 1073741824 1009 343 76 0 (spComb 0 case11MRow_76 case11NPacked) = true := case11Product (cached tabU7 tabV1 tabS29 (by decide +kernel))

def case11MRow_77 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 77 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_77_bind : case11MRow_77 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 77 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_77_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 77 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_77_ok : checkLimbsB 30 1073741824 1009 343 77 0 (spComb 0 case11MRow_77 case11NPacked) = true := case11Product (cached tabU7 tabV1 tabS30 (by decide +kernel))

def case11MRow_78 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 78 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_78_bind : case11MRow_78 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 78 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_78_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 78 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_78_ok : checkLimbsB 30 1073741824 1009 343 78 0 (spComb 0 case11MRow_78 case11NPacked) = true := case11Product (cached tabU7 tabV1 tabS31 (by decide +kernel))

def case11MRow_79 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 79 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_79_bind : case11MRow_79 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 79 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_79_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 79 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_79_ok : checkLimbsB 30 1073741824 1009 343 79 0 (spComb 0 case11MRow_79 case11NPacked) = true := case11Product (cached tabU7 tabV1 tabS17 (by decide +kernel))

def case11MRow_80 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 80 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_80_bind : case11MRow_80 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 80 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_80_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 80 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_80_ok : checkLimbsB 30 1073741824 1009 343 80 0 (spComb 0 case11MRow_80 case11NPacked) = true := case11Product (cached tabU7 tabV2 tabS77 (by decide +kernel))

def case11MRow_81 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 81 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_81_bind : case11MRow_81 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 81 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_81_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 81 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_81_ok : checkLimbsB 30 1073741824 1009 343 81 0 (spComb 0 case11MRow_81 case11NPacked) = true := case11Product (cached tabU7 tabV2 tabS78 (by decide +kernel))

def case11MRow_82 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 82 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_82_bind : case11MRow_82 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 82 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_82_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 82 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_82_ok : checkLimbsB 30 1073741824 1009 343 82 0 (spComb 0 case11MRow_82 case11NPacked) = true := case11Product (cached tabU7 tabV2 tabS27 (by decide +kernel))

def case11MRow_83 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 83 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_83_bind : case11MRow_83 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 83 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_83_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 83 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_83_ok : checkLimbsB 30 1073741824 1009 343 83 0 (spComb 0 case11MRow_83 case11NPacked) = true := case11Product (cached tabU7 tabV2 tabS28 (by decide +kernel))

def case11MRow_84 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 84 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_84_bind : case11MRow_84 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 84 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_84_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 84 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_84_ok : checkLimbsB 30 1073741824 1009 343 84 0 (spComb 0 case11MRow_84 case11NPacked) = true := case11Product (cached tabU7 tabV2 tabS29 (by decide +kernel))

def case11MRow_85 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 85 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_85_bind : case11MRow_85 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 85 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_85_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 85 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_85_ok : checkLimbsB 30 1073741824 1009 343 85 0 (spComb 0 case11MRow_85 case11NPacked) = true := case11Product (cached tabU7 tabV2 tabS30 (by decide +kernel))

def case11MRow_86 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 86 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_86_bind : case11MRow_86 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 86 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_86_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 86 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_86_ok : checkLimbsB 30 1073741824 1009 343 86 0 (spComb 0 case11MRow_86 case11NPacked) = true := case11Product (cached tabU7 tabV2 tabS31 (by decide +kernel))

def case11MRow_87 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 87 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_87_bind : case11MRow_87 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 87 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_87_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 87 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_87_ok : checkLimbsB 30 1073741824 1009 343 87 0 (spComb 0 case11MRow_87 case11NPacked) = true := case11Product (cached tabU7 tabV2 tabS32 (by decide +kernel))

def case11MRow_88 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 88 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_88_bind : case11MRow_88 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 88 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_88_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 88 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_88_ok : checkLimbsB 30 1073741824 1009 343 88 0 (spComb 0 case11MRow_88 case11NPacked) = true := case11Product (cached tabU7 tabV2 tabS17 (by decide +kernel))

def case11MRow_89 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 89 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_89_bind : case11MRow_89 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 89 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_89_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 89 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_89_ok : checkLimbsB 30 1073741824 1009 343 89 0 (spComb 0 case11MRow_89 case11NPacked) = true := case11Product (cached tabU7 tabV2 tabS18 (by decide +kernel))

def case11MRow_90 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 90 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_90_bind : case11MRow_90 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 90 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_90_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 90 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_90_ok : checkLimbsB 30 1073741824 1009 343 90 0 (spComb 0 case11MRow_90 case11NPacked) = true := case11Product (cached tabU7 tabV2 tabS19 (by decide +kernel))

def case11MRow_91 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 91 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_91_bind : case11MRow_91 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 91 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_91_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 91 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_91_ok : checkLimbsB 30 1073741824 1009 343 91 0 (spComb 0 case11MRow_91 case11NPacked) = true := case11Product (cached tabU7 tabV3 tabS42 (by decide +kernel))

def case11MRow_92 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 92 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_92_bind : case11MRow_92 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 92 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_92_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 92 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_92_ok : checkLimbsB 30 1073741824 1009 343 92 0 (spComb 0 case11MRow_92 case11NPacked) = true := case11Product (cached tabU7 tabV3 tabS43 (by decide +kernel))

def case11MRow_93 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 93 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_93_bind : case11MRow_93 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 93 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_93_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 93 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_93_ok : checkLimbsB 30 1073741824 1009 343 93 0 (spComb 0 case11MRow_93 case11NPacked) = true := case11Product (cached tabU7 tabV3 tabS44 (by decide +kernel))

def case11MRow_94 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 94 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_94_bind : case11MRow_94 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 94 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_94_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 94 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_94_ok : checkLimbsB 30 1073741824 1009 343 94 0 (spComb 0 case11MRow_94 case11NPacked) = true := case11Product (cached tabU7 tabV3 tabS45 (by decide +kernel))

def case11MRow_95 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 95 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_95_bind : case11MRow_95 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 95 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_95_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 95 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_95_ok : checkLimbsB 30 1073741824 1009 343 95 0 (spComb 0 case11MRow_95 case11NPacked) = true := case11Product (cached tabU7 tabV3 tabS46 (by decide +kernel))

def case11MRow_96 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 96 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_96_bind : case11MRow_96 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 96 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_96_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 96 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_96_ok : checkLimbsB 30 1073741824 1009 343 96 0 (spComb 0 case11MRow_96 case11NPacked) = true := case11Product (cached tabU7 tabV3 tabS47 (by decide +kernel))

def case11MRow_97 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 97 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_97_bind : case11MRow_97 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 97 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_97_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 97 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_97_ok : checkLimbsB 30 1073741824 1009 343 97 0 (spComb 0 case11MRow_97 case11NPacked) = true := case11Product (cached tabU7 tabV3 tabS48 (by decide +kernel))

def case11MRow_98 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 98 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_98_bind : case11MRow_98 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 98 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_98_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 98 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_98_ok : checkLimbsB 30 1073741824 1009 343 98 0 (spComb 0 case11MRow_98 case11NPacked) = true := case11Product (cached tabU7 tabV3 tabS49 (by decide +kernel))

def case11MRow_99 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 99 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_99_bind : case11MRow_99 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 99 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_99_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 99 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_99_ok : checkLimbsB 30 1073741824 1009 343 99 0 (spComb 0 case11MRow_99 case11NPacked) = true := case11Product (cached tabU7 tabV3 tabS50 (by decide +kernel))

def case11MRow_100 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 100 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_100_bind : case11MRow_100 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 100 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_100_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 100 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_100_ok : checkLimbsB 30 1073741824 1009 343 100 0 (spComb 0 case11MRow_100 case11NPacked) = true := case11Product (cached tabU7 tabV3 tabS51 (by decide +kernel))

def case11MRow_101 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 101 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_101_bind : case11MRow_101 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 101 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_101_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 101 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_101_ok : checkLimbsB 30 1073741824 1009 343 101 0 (spComb 0 case11MRow_101 case11NPacked) = true := case11Product (cached tabU7 tabV3 tabS52 (by decide +kernel))

def case11MRow_102 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 102 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_102_bind : case11MRow_102 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 102 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_102_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 102 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_102_ok : checkLimbsB 30 1073741824 1009 343 102 0 (spComb 0 case11MRow_102 case11NPacked) = true := case11Product (cached tabU7 tabV3 tabS53 (by decide +kernel))

def case11MRow_103 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 103 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_103_bind : case11MRow_103 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 103 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_103_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 103 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_103_ok : checkLimbsB 30 1073741824 1009 343 103 0 (spComb 0 case11MRow_103 case11NPacked) = true := case11Product (cached tabU7 tabV3 tabS54 (by decide +kernel))

def case11MRow_104 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 104 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_104_bind : case11MRow_104 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 104 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_104_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 104 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_104_ok : checkLimbsB 30 1073741824 1009 343 104 0 (spComb 0 case11MRow_104 case11NPacked) = true := case11Product (cached tabU7 tabV3 tabS55 (by decide +kernel))

def case11MRow_105 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 105 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_105_bind : case11MRow_105 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 105 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_105_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 105 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_105_ok : checkLimbsB 30 1073741824 1009 343 105 0 (spComb 0 case11MRow_105 case11NPacked) = true := case11Product (cached tabU7 tabV3 tabS56 (by decide +kernel))

def case11MRow_106 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 106 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_106_bind : case11MRow_106 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 106 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_106_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 106 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_106_ok : checkLimbsB 30 1073741824 1009 343 106 0 (spComb 0 case11MRow_106 case11NPacked) = true := case11Product (cached tabU7 tabV3 tabS57 (by decide +kernel))

def case11MRow_107 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 107 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_107_bind : case11MRow_107 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 107 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_107_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 107 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_107_ok : checkLimbsB 30 1073741824 1009 343 107 0 (spComb 0 case11MRow_107 case11NPacked) = true := case11Product (cached tabU8 tabV0 tabS77 (by decide +kernel))

def case11MRow_108 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 108 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_108_bind : case11MRow_108 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 108 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_108_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 108 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_108_ok : checkLimbsB 30 1073741824 1009 343 108 0 (spComb 0 case11MRow_108 case11NPacked) = true := case11Product (cached tabU8 tabV0 tabS78 (by decide +kernel))

def case11MRow_109 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 109 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_109_bind : case11MRow_109 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 109 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_109_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 109 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_109_ok : checkLimbsB 30 1073741824 1009 343 109 0 (spComb 0 case11MRow_109 case11NPacked) = true := case11Product (cached tabU8 tabV0 tabS79 (by decide +kernel))

def case11MRow_110 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 110 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_110_bind : case11MRow_110 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 110 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_110_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 110 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_110_ok : checkLimbsB 30 1073741824 1009 343 110 0 (spComb 0 case11MRow_110 case11NPacked) = true := case11Product (cached tabU8 tabV0 tabS80 (by decide +kernel))

def case11MRow_111 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 111 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_111_bind : case11MRow_111 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 111 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_111_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 111 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_111_ok : checkLimbsB 30 1073741824 1009 343 111 0 (spComb 0 case11MRow_111 case11NPacked) = true := case11Product (cached tabU8 tabV0 tabS81 (by decide +kernel))

def case11MRow_112 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 112 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_112_bind : case11MRow_112 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 112 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_112_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 112 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_112_ok : checkLimbsB 30 1073741824 1009 343 112 0 (spComb 0 case11MRow_112 case11NPacked) = true := case11Product (cached tabU8 tabV0 tabS83 (by decide +kernel))

def case11MRow_113 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 113 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_113_bind : case11MRow_113 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 113 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_113_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 113 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_113_ok : checkLimbsB 30 1073741824 1009 343 113 0 (spComb 0 case11MRow_113 case11NPacked) = true := case11Product (cached tabU8 tabV0 tabS84 (by decide +kernel))

def case11MRow_114 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 114 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_114_bind : case11MRow_114 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 114 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_114_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 114 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_114_ok : checkLimbsB 30 1073741824 1009 343 114 0 (spComb 0 case11MRow_114 case11NPacked) = true := case11Product (cached tabU8 tabV0 tabS27 (by decide +kernel))

def case11MRow_115 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 115 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_115_bind : case11MRow_115 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 115 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_115_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 115 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_115_ok : checkLimbsB 30 1073741824 1009 343 115 0 (spComb 0 case11MRow_115 case11NPacked) = true := case11Product (cached tabU8 tabV0 tabS28 (by decide +kernel))

end Conjectures.Erdos.P931
