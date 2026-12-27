module
public import Erdos931.FiveThree.Case1.FiveThreeCase1Data

@[expose] public section

/-! Kernel check of Case 1 matrix binding, inverse bounds, and `M * N = I mod 1009` for rows `62..123`. -/

namespace Conjectures.Erdos.P931
open Packed53.Width30

theorem case1NBound_62_ok : checkLimbBound 1009 367 (case1NPacked.getD 62 0) = true := case1Bound (by decide)
def case1MRow_62 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 62 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_62_bind : case1MRow_62 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 62 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_62_ok : checkLimbs 1009 367 62 0 (spComb 0 case1MRow_62 case1NPacked) = true := case1Product (cached tabU2 tabV5 tabS22 (by decide +kernel))

theorem case1NBound_63_ok : checkLimbBound 1009 367 (case1NPacked.getD 63 0) = true := case1Bound (by decide)
def case1MRow_63 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 63 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_63_bind : case1MRow_63 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 63 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_63_ok : checkLimbs 1009 367 63 0 (spComb 0 case1MRow_63 case1NPacked) = true := case1Product (cached tabU2 tabV7 tabS62 (by decide +kernel))

theorem case1NBound_64_ok : checkLimbBound 1009 367 (case1NPacked.getD 64 0) = true := case1Bound (by decide)
def case1MRow_64 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 64 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_64_bind : case1MRow_64 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 64 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_64_ok : checkLimbs 1009 367 64 0 (spComb 0 case1MRow_64 case1NPacked) = true := case1Product (cached tabU2 tabV8 tabS62 (by decide +kernel))

theorem case1NBound_65_ok : checkLimbBound 1009 367 (case1NPacked.getD 65 0) = true := case1Bound (by decide)
def case1MRow_65 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 65 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_65_bind : case1MRow_65 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 65 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_65_ok : checkLimbs 1009 367 65 0 (spComb 0 case1MRow_65 case1NPacked) = true := case1Product (cached tabU2 tabV8 tabS63 (by decide +kernel))

theorem case1NBound_66_ok : checkLimbBound 1009 367 (case1NPacked.getD 66 0) = true := case1Bound (by decide)
def case1MRow_66 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 66 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_66_bind : case1MRow_66 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 66 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_66_ok : checkLimbs 1009 367 66 0 (spComb 0 case1MRow_66 case1NPacked) = true := case1Product (cached tabU2 tabV9 tabS62 (by decide +kernel))

theorem case1NBound_67_ok : checkLimbBound 1009 367 (case1NPacked.getD 67 0) = true := case1Bound (by decide)
def case1MRow_67 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 67 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_67_bind : case1MRow_67 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 67 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_67_ok : checkLimbs 1009 367 67 0 (spComb 0 case1MRow_67 case1NPacked) = true := case1Product (cached tabU2 tabV9 tabS63 (by decide +kernel))

theorem case1NBound_68_ok : checkLimbBound 1009 367 (case1NPacked.getD 68 0) = true := case1Bound (by decide)
def case1MRow_68 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 68 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_68_bind : case1MRow_68 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 68 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_68_ok : checkLimbs 1009 367 68 0 (spComb 0 case1MRow_68 case1NPacked) = true := case1Product (cached tabU2 tabV9 tabS64 (by decide +kernel))

theorem case1NBound_69_ok : checkLimbBound 1009 367 (case1NPacked.getD 69 0) = true := case1Bound (by decide)
def case1MRow_69 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 69 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_69_bind : case1MRow_69 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 69 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_69_ok : checkLimbs 1009 367 69 0 (spComb 0 case1MRow_69 case1NPacked) = true := case1Product (cached tabU2 tabV10 tabS62 (by decide +kernel))

theorem case1NBound_70_ok : checkLimbBound 1009 367 (case1NPacked.getD 70 0) = true := case1Bound (by decide)
def case1MRow_70 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 70 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_70_bind : case1MRow_70 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 70 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_70_ok : checkLimbs 1009 367 70 0 (spComb 0 case1MRow_70 case1NPacked) = true := case1Product (cached tabU2 tabV10 tabS63 (by decide +kernel))

theorem case1NBound_71_ok : checkLimbBound 1009 367 (case1NPacked.getD 71 0) = true := case1Bound (by decide)
def case1MRow_71 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 71 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_71_bind : case1MRow_71 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 71 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_71_ok : checkLimbs 1009 367 71 0 (spComb 0 case1MRow_71 case1NPacked) = true := case1Product (cached tabU2 tabV10 tabS64 (by decide +kernel))

theorem case1NBound_72_ok : checkLimbBound 1009 367 (case1NPacked.getD 72 0) = true := case1Bound (by decide)
def case1MRow_72 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 72 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_72_bind : case1MRow_72 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 72 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_72_ok : checkLimbs 1009 367 72 0 (spComb 0 case1MRow_72 case1NPacked) = true := case1Product (cached tabU2 tabV10 tabS65 (by decide +kernel))

theorem case1NBound_73_ok : checkLimbBound 1009 367 (case1NPacked.getD 73 0) = true := case1Bound (by decide)
def case1MRow_73 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 73 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_73_bind : case1MRow_73 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 73 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_73_ok : checkLimbs 1009 367 73 0 (spComb 0 case1MRow_73 case1NPacked) = true := case1Product (cached tabU2 tabV11 tabS62 (by decide +kernel))

theorem case1NBound_74_ok : checkLimbBound 1009 367 (case1NPacked.getD 74 0) = true := case1Bound (by decide)
def case1MRow_74 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 74 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_74_bind : case1MRow_74 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 74 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_74_ok : checkLimbs 1009 367 74 0 (spComb 0 case1MRow_74 case1NPacked) = true := case1Product (cached tabU2 tabV11 tabS63 (by decide +kernel))

theorem case1NBound_75_ok : checkLimbBound 1009 367 (case1NPacked.getD 75 0) = true := case1Bound (by decide)
def case1MRow_75 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 75 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_75_bind : case1MRow_75 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 75 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_75_ok : checkLimbs 1009 367 75 0 (spComb 0 case1MRow_75 case1NPacked) = true := case1Product (cached tabU2 tabV11 tabS64 (by decide +kernel))

theorem case1NBound_76_ok : checkLimbBound 1009 367 (case1NPacked.getD 76 0) = true := case1Bound (by decide)
def case1MRow_76 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 76 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_76_bind : case1MRow_76 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 76 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_76_ok : checkLimbs 1009 367 76 0 (spComb 0 case1MRow_76 case1NPacked) = true := case1Product (cached tabU2 tabV11 tabS65 (by decide +kernel))

theorem case1NBound_77_ok : checkLimbBound 1009 367 (case1NPacked.getD 77 0) = true := case1Bound (by decide)
def case1MRow_77 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 77 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_77_bind : case1MRow_77 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 77 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_77_ok : checkLimbs 1009 367 77 0 (spComb 0 case1MRow_77 case1NPacked) = true := case1Product (cached tabU2 tabV11 tabS66 (by decide +kernel))

theorem case1NBound_78_ok : checkLimbBound 1009 367 (case1NPacked.getD 78 0) = true := case1Bound (by decide)
def case1MRow_78 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 78 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_78_bind : case1MRow_78 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 78 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_78_ok : checkLimbs 1009 367 78 0 (spComb 0 case1MRow_78 case1NPacked) = true := case1Product (cached tabU4 tabV4 tabS21 (by decide +kernel))

theorem case1NBound_79_ok : checkLimbBound 1009 367 (case1NPacked.getD 79 0) = true := case1Bound (by decide)
def case1MRow_79 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 79 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_79_bind : case1MRow_79 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 79 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_79_ok : checkLimbs 1009 367 79 0 (spComb 0 case1MRow_79 case1NPacked) = true := case1Product (cached tabU4 tabV4 tabS22 (by decide +kernel))

theorem case1NBound_80_ok : checkLimbBound 1009 367 (case1NPacked.getD 80 0) = true := case1Bound (by decide)
def case1MRow_80 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 80 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_80_bind : case1MRow_80 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 80 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_80_ok : checkLimbs 1009 367 80 0 (spComb 0 case1MRow_80 case1NPacked) = true := case1Product (cached tabU4 tabV9 tabS62 (by decide +kernel))

theorem case1NBound_81_ok : checkLimbBound 1009 367 (case1NPacked.getD 81 0) = true := case1Bound (by decide)
def case1MRow_81 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 81 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_81_bind : case1MRow_81 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 81 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_81_ok : checkLimbs 1009 367 81 0 (spComb 0 case1MRow_81 case1NPacked) = true := case1Product (cached tabU4 tabV10 tabS62 (by decide +kernel))

theorem case1NBound_82_ok : checkLimbBound 1009 367 (case1NPacked.getD 82 0) = true := case1Bound (by decide)
def case1MRow_82 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 82 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_82_bind : case1MRow_82 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 82 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_82_ok : checkLimbs 1009 367 82 0 (spComb 0 case1MRow_82 case1NPacked) = true := case1Product (cached tabU4 tabV10 tabS63 (by decide +kernel))

theorem case1NBound_83_ok : checkLimbBound 1009 367 (case1NPacked.getD 83 0) = true := case1Bound (by decide)
def case1MRow_83 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 83 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_83_bind : case1MRow_83 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 83 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_83_ok : checkLimbs 1009 367 83 0 (spComb 0 case1MRow_83 case1NPacked) = true := case1Product (cached tabU4 tabV11 tabS62 (by decide +kernel))

theorem case1NBound_84_ok : checkLimbBound 1009 367 (case1NPacked.getD 84 0) = true := case1Bound (by decide)
def case1MRow_84 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 84 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_84_bind : case1MRow_84 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 84 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_84_ok : checkLimbs 1009 367 84 0 (spComb 0 case1MRow_84 case1NPacked) = true := case1Product (cached tabU4 tabV11 tabS63 (by decide +kernel))

theorem case1NBound_85_ok : checkLimbBound 1009 367 (case1NPacked.getD 85 0) = true := case1Bound (by decide)
def case1MRow_85 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 85 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_85_bind : case1MRow_85 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 85 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_85_ok : checkLimbs 1009 367 85 0 (spComb 0 case1MRow_85 case1NPacked) = true := case1Product (cached tabU4 tabV11 tabS64 (by decide +kernel))

theorem case1NBound_86_ok : checkLimbBound 1009 367 (case1NPacked.getD 86 0) = true := case1Bound (by decide)
def case1MRow_86 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 86 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_86_bind : case1MRow_86 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 86 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_86_ok : checkLimbs 1009 367 86 0 (spComb 0 case1MRow_86 case1NPacked) = true := case1Product (cached tabU6 tabV11 tabS62 (by decide +kernel))

theorem case1NBound_87_ok : checkLimbBound 1009 367 (case1NPacked.getD 87 0) = true := case1Bound (by decide)
def case1MRow_87 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 87 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_87_bind : case1MRow_87 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 87 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_87_ok : checkLimbs 1009 367 87 0 (spComb 0 case1MRow_87 case1NPacked) = true := case1Product (cached tabU7 tabV4 tabS77 (by decide +kernel))

theorem case1NBound_88_ok : checkLimbBound 1009 367 (case1NPacked.getD 88 0) = true := case1Bound (by decide)
def case1MRow_88 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 88 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_88_bind : case1MRow_88 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 88 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_88_ok : checkLimbs 1009 367 88 0 (spComb 0 case1MRow_88 case1NPacked) = true := case1Product (cached tabU7 tabV4 tabS78 (by decide +kernel))

theorem case1NBound_89_ok : checkLimbBound 1009 367 (case1NPacked.getD 89 0) = true := case1Bound (by decide)
def case1MRow_89 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 89 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_89_bind : case1MRow_89 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 89 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_89_ok : checkLimbs 1009 367 89 0 (spComb 0 case1MRow_89 case1NPacked) = true := case1Product (cached tabU7 tabV4 tabS79 (by decide +kernel))

theorem case1NBound_90_ok : checkLimbBound 1009 367 (case1NPacked.getD 90 0) = true := case1Bound (by decide)
def case1MRow_90 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 90 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_90_bind : case1MRow_90 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 90 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_90_ok : checkLimbs 1009 367 90 0 (spComb 0 case1MRow_90 case1NPacked) = true := case1Product (cached tabU7 tabV4 tabS80 (by decide +kernel))

theorem case1NBound_91_ok : checkLimbBound 1009 367 (case1NPacked.getD 91 0) = true := case1Bound (by decide)
def case1MRow_91 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 91 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_91_bind : case1MRow_91 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 91 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_91_ok : checkLimbs 1009 367 91 0 (spComb 0 case1MRow_91 case1NPacked) = true := case1Product (cached tabU7 tabV4 tabS81 (by decide +kernel))

theorem case1NBound_92_ok : checkLimbBound 1009 367 (case1NPacked.getD 92 0) = true := case1Bound (by decide)
def case1MRow_92 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 92 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_92_bind : case1MRow_92 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 92 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_92_ok : checkLimbs 1009 367 92 0 (spComb 0 case1MRow_92 case1NPacked) = true := case1Product (cached tabU7 tabV4 tabS82 (by decide +kernel))

theorem case1NBound_93_ok : checkLimbBound 1009 367 (case1NPacked.getD 93 0) = true := case1Bound (by decide)
def case1MRow_93 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 93 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_93_bind : case1MRow_93 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 93 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_93_ok : checkLimbs 1009 367 93 0 (spComb 0 case1MRow_93 case1NPacked) = true := case1Product (cached tabU7 tabV4 tabS70 (by decide +kernel))

theorem case1NBound_94_ok : checkLimbBound 1009 367 (case1NPacked.getD 94 0) = true := case1Bound (by decide)
def case1MRow_94 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 94 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_94_bind : case1MRow_94 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 94 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_94_ok : checkLimbs 1009 367 94 0 (spComb 0 case1MRow_94 case1NPacked) = true := case1Product (cached tabU7 tabV4 tabS71 (by decide +kernel))

theorem case1NBound_95_ok : checkLimbBound 1009 367 (case1NPacked.getD 95 0) = true := case1Bound (by decide)
def case1MRow_95 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 95 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_95_bind : case1MRow_95 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 95 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_95_ok : checkLimbs 1009 367 95 0 (spComb 0 case1MRow_95 case1NPacked) = true := case1Product (cached tabU7 tabV4 tabS72 (by decide +kernel))

theorem case1NBound_96_ok : checkLimbBound 1009 367 (case1NPacked.getD 96 0) = true := case1Bound (by decide)
def case1MRow_96 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 96 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_96_bind : case1MRow_96 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 96 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_96_ok : checkLimbs 1009 367 96 0 (spComb 0 case1MRow_96 case1NPacked) = true := case1Product (cached tabU7 tabV5 tabS77 (by decide +kernel))

theorem case1NBound_97_ok : checkLimbBound 1009 367 (case1NPacked.getD 97 0) = true := case1Bound (by decide)
def case1MRow_97 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 97 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_97_bind : case1MRow_97 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 97 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_97_ok : checkLimbs 1009 367 97 0 (spComb 0 case1MRow_97 case1NPacked) = true := case1Product (cached tabU7 tabV5 tabS78 (by decide +kernel))

theorem case1NBound_98_ok : checkLimbBound 1009 367 (case1NPacked.getD 98 0) = true := case1Bound (by decide)
def case1MRow_98 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 98 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_98_bind : case1MRow_98 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 98 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_98_ok : checkLimbs 1009 367 98 0 (spComb 0 case1MRow_98 case1NPacked) = true := case1Product (cached tabU7 tabV5 tabS79 (by decide +kernel))

theorem case1NBound_99_ok : checkLimbBound 1009 367 (case1NPacked.getD 99 0) = true := case1Bound (by decide)
def case1MRow_99 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 99 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_99_bind : case1MRow_99 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 99 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_99_ok : checkLimbs 1009 367 99 0 (spComb 0 case1MRow_99 case1NPacked) = true := case1Product (cached tabU7 tabV5 tabS80 (by decide +kernel))

theorem case1NBound_100_ok : checkLimbBound 1009 367 (case1NPacked.getD 100 0) = true := case1Bound (by decide)
def case1MRow_100 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 100 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_100_bind : case1MRow_100 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 100 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_100_ok : checkLimbs 1009 367 100 0 (spComb 0 case1MRow_100 case1NPacked) = true := case1Product (cached tabU7 tabV5 tabS70 (by decide +kernel))

theorem case1NBound_101_ok : checkLimbBound 1009 367 (case1NPacked.getD 101 0) = true := case1Bound (by decide)
def case1MRow_101 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 101 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_101_bind : case1MRow_101 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 101 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_101_ok : checkLimbs 1009 367 101 0 (spComb 0 case1MRow_101 case1NPacked) = true := case1Product (cached tabU7 tabV5 tabS27 (by decide +kernel))

theorem case1NBound_102_ok : checkLimbBound 1009 367 (case1NPacked.getD 102 0) = true := case1Bound (by decide)
def case1MRow_102 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 102 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_102_bind : case1MRow_102 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 102 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_102_ok : checkLimbs 1009 367 102 0 (spComb 0 case1MRow_102 case1NPacked) = true := case1Product (cached tabU7 tabV6 tabS77 (by decide +kernel))

theorem case1NBound_103_ok : checkLimbBound 1009 367 (case1NPacked.getD 103 0) = true := case1Bound (by decide)
def case1MRow_103 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 103 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_103_bind : case1MRow_103 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 103 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_103_ok : checkLimbs 1009 367 103 0 (spComb 0 case1MRow_103 case1NPacked) = true := case1Product (cached tabU7 tabV6 tabS78 (by decide +kernel))

theorem case1NBound_104_ok : checkLimbBound 1009 367 (case1NPacked.getD 104 0) = true := case1Bound (by decide)
def case1MRow_104 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 104 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_104_bind : case1MRow_104 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 104 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_104_ok : checkLimbs 1009 367 104 0 (spComb 0 case1MRow_104 case1NPacked) = true := case1Product (cached tabU7 tabV6 tabS27 (by decide +kernel))

theorem case1NBound_105_ok : checkLimbBound 1009 367 (case1NPacked.getD 105 0) = true := case1Bound (by decide)
def case1MRow_105 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 105 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_105_bind : case1MRow_105 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 105 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_105_ok : checkLimbs 1009 367 105 0 (spComb 0 case1MRow_105 case1NPacked) = true := case1Product (cached tabU7 tabV6 tabS28 (by decide +kernel))

theorem case1NBound_106_ok : checkLimbBound 1009 367 (case1NPacked.getD 106 0) = true := case1Bound (by decide)
def case1MRow_106 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 106 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_106_bind : case1MRow_106 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 106 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_106_ok : checkLimbs 1009 367 106 0 (spComb 0 case1MRow_106 case1NPacked) = true := case1Product (cached tabU7 tabV7 tabS27 (by decide +kernel))

theorem case1NBound_107_ok : checkLimbBound 1009 367 (case1NPacked.getD 107 0) = true := case1Bound (by decide)
def case1MRow_107 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 107 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_107_bind : case1MRow_107 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 107 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_107_ok : checkLimbs 1009 367 107 0 (spComb 0 case1MRow_107 case1NPacked) = true := case1Product (cached tabU7 tabV7 tabS28 (by decide +kernel))

theorem case1NBound_108_ok : checkLimbBound 1009 367 (case1NPacked.getD 108 0) = true := case1Bound (by decide)
def case1MRow_108 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 108 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_108_bind : case1MRow_108 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 108 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_108_ok : checkLimbs 1009 367 108 0 (spComb 0 case1MRow_108 case1NPacked) = true := case1Product (cached tabU7 tabV7 tabS29 (by decide +kernel))

theorem case1NBound_109_ok : checkLimbBound 1009 367 (case1NPacked.getD 109 0) = true := case1Bound (by decide)
def case1MRow_109 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 109 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_109_bind : case1MRow_109 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 109 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_109_ok : checkLimbs 1009 367 109 0 (spComb 0 case1MRow_109 case1NPacked) = true := case1Product (cached tabU7 tabV8 tabS27 (by decide +kernel))

theorem case1NBound_110_ok : checkLimbBound 1009 367 (case1NPacked.getD 110 0) = true := case1Bound (by decide)
def case1MRow_110 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 110 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_110_bind : case1MRow_110 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 110 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_110_ok : checkLimbs 1009 367 110 0 (spComb 0 case1MRow_110 case1NPacked) = true := case1Product (cached tabU7 tabV8 tabS28 (by decide +kernel))

theorem case1NBound_111_ok : checkLimbBound 1009 367 (case1NPacked.getD 111 0) = true := case1Bound (by decide)
def case1MRow_111 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 111 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_111_bind : case1MRow_111 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 111 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_111_ok : checkLimbs 1009 367 111 0 (spComb 0 case1MRow_111 case1NPacked) = true := case1Product (cached tabU7 tabV8 tabS29 (by decide +kernel))

theorem case1NBound_112_ok : checkLimbBound 1009 367 (case1NPacked.getD 112 0) = true := case1Bound (by decide)
def case1MRow_112 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 112 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_112_bind : case1MRow_112 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 112 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_112_ok : checkLimbs 1009 367 112 0 (spComb 0 case1MRow_112 case1NPacked) = true := case1Product (cached tabU7 tabV8 tabS30 (by decide +kernel))

theorem case1NBound_113_ok : checkLimbBound 1009 367 (case1NPacked.getD 113 0) = true := case1Bound (by decide)
def case1MRow_113 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 113 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_113_bind : case1MRow_113 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 113 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_113_ok : checkLimbs 1009 367 113 0 (spComb 0 case1MRow_113 case1NPacked) = true := case1Product (cached tabU7 tabV8 tabS37 (by decide +kernel))

theorem case1NBound_114_ok : checkLimbBound 1009 367 (case1NPacked.getD 114 0) = true := case1Bound (by decide)
def case1MRow_114 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 114 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_114_bind : case1MRow_114 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 114 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_114_ok : checkLimbs 1009 367 114 0 (spComb 0 case1MRow_114 case1NPacked) = true := case1Product (cached tabU7 tabV9 tabS27 (by decide +kernel))

theorem case1NBound_115_ok : checkLimbBound 1009 367 (case1NPacked.getD 115 0) = true := case1Bound (by decide)
def case1MRow_115 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 115 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_115_bind : case1MRow_115 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 115 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_115_ok : checkLimbs 1009 367 115 0 (spComb 0 case1MRow_115 case1NPacked) = true := case1Product (cached tabU7 tabV9 tabS28 (by decide +kernel))

theorem case1NBound_116_ok : checkLimbBound 1009 367 (case1NPacked.getD 116 0) = true := case1Bound (by decide)
def case1MRow_116 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 116 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_116_bind : case1MRow_116 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 116 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_116_ok : checkLimbs 1009 367 116 0 (spComb 0 case1MRow_116 case1NPacked) = true := case1Product (cached tabU7 tabV9 tabS29 (by decide +kernel))

theorem case1NBound_117_ok : checkLimbBound 1009 367 (case1NPacked.getD 117 0) = true := case1Bound (by decide)
def case1MRow_117 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 117 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_117_bind : case1MRow_117 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 117 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_117_ok : checkLimbs 1009 367 117 0 (spComb 0 case1MRow_117 case1NPacked) = true := case1Product (cached tabU7 tabV9 tabS30 (by decide +kernel))

theorem case1NBound_118_ok : checkLimbBound 1009 367 (case1NPacked.getD 118 0) = true := case1Bound (by decide)
def case1MRow_118 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 118 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_118_bind : case1MRow_118 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 118 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_118_ok : checkLimbs 1009 367 118 0 (spComb 0 case1MRow_118 case1NPacked) = true := case1Product (cached tabU7 tabV9 tabS31 (by decide +kernel))

theorem case1NBound_119_ok : checkLimbBound 1009 367 (case1NPacked.getD 119 0) = true := case1Bound (by decide)
def case1MRow_119 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 119 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_119_bind : case1MRow_119 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 119 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_119_ok : checkLimbs 1009 367 119 0 (spComb 0 case1MRow_119 case1NPacked) = true := case1Product (cached tabU7 tabV9 tabS37 (by decide +kernel))

theorem case1NBound_120_ok : checkLimbBound 1009 367 (case1NPacked.getD 120 0) = true := case1Bound (by decide)
def case1MRow_120 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 120 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_120_bind : case1MRow_120 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 120 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_120_ok : checkLimbs 1009 367 120 0 (spComb 0 case1MRow_120 case1NPacked) = true := case1Product (cached tabU7 tabV9 tabS38 (by decide +kernel))

theorem case1NBound_121_ok : checkLimbBound 1009 367 (case1NPacked.getD 121 0) = true := case1Bound (by decide)
def case1MRow_121 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 121 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_121_bind : case1MRow_121 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 121 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_121_ok : checkLimbs 1009 367 121 0 (spComb 0 case1MRow_121 case1NPacked) = true := case1Product (cached tabU7 tabV10 tabS27 (by decide +kernel))

theorem case1NBound_122_ok : checkLimbBound 1009 367 (case1NPacked.getD 122 0) = true := case1Bound (by decide)
def case1MRow_122 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 122 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_122_bind : case1MRow_122 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 122 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_122_ok : checkLimbs 1009 367 122 0 (spComb 0 case1MRow_122 case1NPacked) = true := case1Product (cached tabU7 tabV10 tabS28 (by decide +kernel))

theorem case1NBound_123_ok : checkLimbBound 1009 367 (case1NPacked.getD 123 0) = true := case1Bound (by decide)
def case1MRow_123 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 123 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_123_bind : case1MRow_123 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 123 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_123_ok : checkLimbs 1009 367 123 0 (spComb 0 case1MRow_123 case1NPacked) = true := case1Product (cached tabU7 tabV10 tabS29 (by decide +kernel))

end Conjectures.Erdos.P931
