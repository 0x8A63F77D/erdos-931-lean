module
public import Erdos931.FiveThree.Case1.FiveThreeCase1Data

@[expose] public section

/-! Kernel check of Case 1 matrix binding, inverse bounds, and `M * N = I mod 1009` for rows `124..185`. -/

namespace Conjectures.Erdos.P931
open Packed53.Width30

theorem case1NBound_124_ok : checkLimbBound 1009 367 (case1NPacked.getD 124 0) = true := case1Bound (by decide)
def case1MRow_124 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 124 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_124_bind : case1MRow_124 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 124 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_124_ok : checkLimbs 1009 367 124 0 (spComb 0 case1MRow_124 case1NPacked) = true := case1Product (cached tabU7 tabV10 tabS30 (by decide +kernel))

theorem case1NBound_125_ok : checkLimbBound 1009 367 (case1NPacked.getD 125 0) = true := case1Bound (by decide)
def case1MRow_125 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 125 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_125_bind : case1MRow_125 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 125 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_125_ok : checkLimbs 1009 367 125 0 (spComb 0 case1MRow_125 case1NPacked) = true := case1Product (cached tabU7 tabV10 tabS31 (by decide +kernel))

theorem case1NBound_126_ok : checkLimbBound 1009 367 (case1NPacked.getD 126 0) = true := case1Bound (by decide)
def case1MRow_126 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 126 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_126_bind : case1MRow_126 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 126 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_126_ok : checkLimbs 1009 367 126 0 (spComb 0 case1MRow_126 case1NPacked) = true := case1Product (cached tabU7 tabV10 tabS32 (by decide +kernel))

theorem case1NBound_127_ok : checkLimbBound 1009 367 (case1NPacked.getD 127 0) = true := case1Bound (by decide)
def case1MRow_127 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 127 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_127_bind : case1MRow_127 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 127 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_127_ok : checkLimbs 1009 367 127 0 (spComb 0 case1MRow_127 case1NPacked) = true := case1Product (cached tabU7 tabV10 tabS37 (by decide +kernel))

theorem case1NBound_128_ok : checkLimbBound 1009 367 (case1NPacked.getD 128 0) = true := case1Bound (by decide)
def case1MRow_128 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 128 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_128_bind : case1MRow_128 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 128 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_128_ok : checkLimbs 1009 367 128 0 (spComb 0 case1MRow_128 case1NPacked) = true := case1Product (cached tabU7 tabV10 tabS38 (by decide +kernel))

theorem case1NBound_129_ok : checkLimbBound 1009 367 (case1NPacked.getD 129 0) = true := case1Bound (by decide)
def case1MRow_129 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 129 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_129_bind : case1MRow_129 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 129 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_129_ok : checkLimbs 1009 367 129 0 (spComb 0 case1MRow_129 case1NPacked) = true := case1Product (cached tabU7 tabV10 tabS39 (by decide +kernel))

theorem case1NBound_130_ok : checkLimbBound 1009 367 (case1NPacked.getD 130 0) = true := case1Bound (by decide)
def case1MRow_130 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 130 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_130_bind : case1MRow_130 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 130 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_130_ok : checkLimbs 1009 367 130 0 (spComb 0 case1MRow_130 case1NPacked) = true := case1Product (cached tabU7 tabV11 tabS27 (by decide +kernel))

theorem case1NBound_131_ok : checkLimbBound 1009 367 (case1NPacked.getD 131 0) = true := case1Bound (by decide)
def case1MRow_131 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 131 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_131_bind : case1MRow_131 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 131 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_131_ok : checkLimbs 1009 367 131 0 (spComb 0 case1MRow_131 case1NPacked) = true := case1Product (cached tabU7 tabV11 tabS28 (by decide +kernel))

theorem case1NBound_132_ok : checkLimbBound 1009 367 (case1NPacked.getD 132 0) = true := case1Bound (by decide)
def case1MRow_132 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 132 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_132_bind : case1MRow_132 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 132 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_132_ok : checkLimbs 1009 367 132 0 (spComb 0 case1MRow_132 case1NPacked) = true := case1Product (cached tabU7 tabV11 tabS29 (by decide +kernel))

theorem case1NBound_133_ok : checkLimbBound 1009 367 (case1NPacked.getD 133 0) = true := case1Bound (by decide)
def case1MRow_133 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 133 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_133_bind : case1MRow_133 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 133 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_133_ok : checkLimbs 1009 367 133 0 (spComb 0 case1MRow_133 case1NPacked) = true := case1Product (cached tabU7 tabV11 tabS30 (by decide +kernel))

theorem case1NBound_134_ok : checkLimbBound 1009 367 (case1NPacked.getD 134 0) = true := case1Bound (by decide)
def case1MRow_134 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 134 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_134_bind : case1MRow_134 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 134 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_134_ok : checkLimbs 1009 367 134 0 (spComb 0 case1MRow_134 case1NPacked) = true := case1Product (cached tabU7 tabV11 tabS31 (by decide +kernel))

theorem case1NBound_135_ok : checkLimbBound 1009 367 (case1NPacked.getD 135 0) = true := case1Bound (by decide)
def case1MRow_135 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 135 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_135_bind : case1MRow_135 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 135 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_135_ok : checkLimbs 1009 367 135 0 (spComb 0 case1MRow_135 case1NPacked) = true := case1Product (cached tabU7 tabV11 tabS32 (by decide +kernel))

theorem case1NBound_136_ok : checkLimbBound 1009 367 (case1NPacked.getD 136 0) = true := case1Bound (by decide)
def case1MRow_136 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 136 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_136_bind : case1MRow_136 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 136 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_136_ok : checkLimbs 1009 367 136 0 (spComb 0 case1MRow_136 case1NPacked) = true := case1Product (cached tabU7 tabV11 tabS33 (by decide +kernel))

theorem case1NBound_137_ok : checkLimbBound 1009 367 (case1NPacked.getD 137 0) = true := case1Bound (by decide)
def case1MRow_137 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 137 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_137_bind : case1MRow_137 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 137 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_137_ok : checkLimbs 1009 367 137 0 (spComb 0 case1MRow_137 case1NPacked) = true := case1Product (cached tabU7 tabV11 tabS17 (by decide +kernel))

theorem case1NBound_138_ok : checkLimbBound 1009 367 (case1NPacked.getD 138 0) = true := case1Bound (by decide)
def case1MRow_138 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 138 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_138_bind : case1MRow_138 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 138 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_138_ok : checkLimbs 1009 367 138 0 (spComb 0 case1MRow_138 case1NPacked) = true := case1Product (cached tabU7 tabV11 tabS18 (by decide +kernel))

theorem case1NBound_139_ok : checkLimbBound 1009 367 (case1NPacked.getD 139 0) = true := case1Bound (by decide)
def case1MRow_139 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 139 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_139_bind : case1MRow_139 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 139 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_139_ok : checkLimbs 1009 367 139 0 (spComb 0 case1MRow_139 case1NPacked) = true := case1Product (cached tabU7 tabV11 tabS37 (by decide +kernel))

theorem case1NBound_140_ok : checkLimbBound 1009 367 (case1NPacked.getD 140 0) = true := case1Bound (by decide)
def case1MRow_140 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 140 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_140_bind : case1MRow_140 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 140 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_140_ok : checkLimbs 1009 367 140 0 (spComb 0 case1MRow_140 case1NPacked) = true := case1Product (cached tabU7 tabV11 tabS38 (by decide +kernel))

theorem case1NBound_141_ok : checkLimbBound 1009 367 (case1NPacked.getD 141 0) = true := case1Bound (by decide)
def case1MRow_141 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 141 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_141_bind : case1MRow_141 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 141 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_141_ok : checkLimbs 1009 367 141 0 (spComb 0 case1MRow_141 case1NPacked) = true := case1Product (cached tabU7 tabV11 tabS39 (by decide +kernel))

theorem case1NBound_142_ok : checkLimbBound 1009 367 (case1NPacked.getD 142 0) = true := case1Bound (by decide)
def case1MRow_142 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 142 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_142_bind : case1MRow_142 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 142 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_142_ok : checkLimbs 1009 367 142 0 (spComb 0 case1MRow_142 case1NPacked) = true := case1Product (cached tabU7 tabV11 tabS40 (by decide +kernel))

theorem case1NBound_143_ok : checkLimbBound 1009 367 (case1NPacked.getD 143 0) = true := case1Bound (by decide)
def case1MRow_143 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 143 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_143_bind : case1MRow_143 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 143 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_143_ok : checkLimbs 1009 367 143 0 (spComb 0 case1MRow_143 case1NPacked) = true := case1Product (cached tabU7 tabV11 tabS41 (by decide +kernel))

theorem case1NBound_144_ok : checkLimbBound 1009 367 (case1NPacked.getD 144 0) = true := case1Bound (by decide)
def case1MRow_144 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 144 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_144_bind : case1MRow_144 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 144 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_144_ok : checkLimbs 1009 367 144 0 (spComb 0 case1MRow_144 case1NPacked) = true := case1Product (cached tabU8 tabV4 tabS77 (by decide +kernel))

theorem case1NBound_145_ok : checkLimbBound 1009 367 (case1NPacked.getD 145 0) = true := case1Bound (by decide)
def case1MRow_145 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 145 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_145_bind : case1MRow_145 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 145 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_145_ok : checkLimbs 1009 367 145 0 (spComb 0 case1MRow_145 case1NPacked) = true := case1Product (cached tabU8 tabV4 tabS78 (by decide +kernel))

theorem case1NBound_146_ok : checkLimbBound 1009 367 (case1NPacked.getD 146 0) = true := case1Bound (by decide)
def case1MRow_146 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 146 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_146_bind : case1MRow_146 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 146 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_146_ok : checkLimbs 1009 367 146 0 (spComb 0 case1MRow_146 case1NPacked) = true := case1Product (cached tabU8 tabV4 tabS79 (by decide +kernel))

theorem case1NBound_147_ok : checkLimbBound 1009 367 (case1NPacked.getD 147 0) = true := case1Bound (by decide)
def case1MRow_147 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 147 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_147_bind : case1MRow_147 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 147 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_147_ok : checkLimbs 1009 367 147 0 (spComb 0 case1MRow_147 case1NPacked) = true := case1Product (cached tabU8 tabV4 tabS80 (by decide +kernel))

theorem case1NBound_148_ok : checkLimbBound 1009 367 (case1NPacked.getD 148 0) = true := case1Bound (by decide)
def case1MRow_148 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 148 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_148_bind : case1MRow_148 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 148 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_148_ok : checkLimbs 1009 367 148 0 (spComb 0 case1MRow_148 case1NPacked) = true := case1Product (cached tabU8 tabV4 tabS81 (by decide +kernel))

theorem case1NBound_149_ok : checkLimbBound 1009 367 (case1NPacked.getD 149 0) = true := case1Bound (by decide)
def case1MRow_149 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 149 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_149_bind : case1MRow_149 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 149 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_149_ok : checkLimbs 1009 367 149 0 (spComb 0 case1MRow_149 case1NPacked) = true := case1Product (cached tabU8 tabV4 tabS70 (by decide +kernel))

theorem case1NBound_150_ok : checkLimbBound 1009 367 (case1NPacked.getD 150 0) = true := case1Bound (by decide)
def case1MRow_150 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 150 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_150_bind : case1MRow_150 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 150 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_150_ok : checkLimbs 1009 367 150 0 (spComb 0 case1MRow_150 case1NPacked) = true := case1Product (cached tabU8 tabV5 tabS77 (by decide +kernel))

theorem case1NBound_151_ok : checkLimbBound 1009 367 (case1NPacked.getD 151 0) = true := case1Bound (by decide)
def case1MRow_151 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 151 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_151_bind : case1MRow_151 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 151 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_151_ok : checkLimbs 1009 367 151 0 (spComb 0 case1MRow_151 case1NPacked) = true := case1Product (cached tabU8 tabV5 tabS78 (by decide +kernel))

theorem case1NBound_152_ok : checkLimbBound 1009 367 (case1NPacked.getD 152 0) = true := case1Bound (by decide)
def case1MRow_152 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 152 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_152_bind : case1MRow_152 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 152 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_152_ok : checkLimbs 1009 367 152 0 (spComb 0 case1MRow_152 case1NPacked) = true := case1Product (cached tabU8 tabV5 tabS79 (by decide +kernel))

theorem case1NBound_153_ok : checkLimbBound 1009 367 (case1NPacked.getD 153 0) = true := case1Bound (by decide)
def case1MRow_153 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 153 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_153_bind : case1MRow_153 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 153 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_153_ok : checkLimbs 1009 367 153 0 (spComb 0 case1MRow_153 case1NPacked) = true := case1Product (cached tabU8 tabV6 tabS77 (by decide +kernel))

theorem case1NBound_154_ok : checkLimbBound 1009 367 (case1NPacked.getD 154 0) = true := case1Bound (by decide)
def case1MRow_154 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 154 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_154_bind : case1MRow_154 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 154 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_154_ok : checkLimbs 1009 367 154 0 (spComb 0 case1MRow_154 case1NPacked) = true := case1Product (cached tabU8 tabV6 tabS27 (by decide +kernel))

theorem case1NBound_155_ok : checkLimbBound 1009 367 (case1NPacked.getD 155 0) = true := case1Bound (by decide)
def case1MRow_155 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 155 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_155_bind : case1MRow_155 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 155 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_155_ok : checkLimbs 1009 367 155 0 (spComb 0 case1MRow_155 case1NPacked) = true := case1Product (cached tabU8 tabV7 tabS27 (by decide +kernel))

theorem case1NBound_156_ok : checkLimbBound 1009 367 (case1NPacked.getD 156 0) = true := case1Bound (by decide)
def case1MRow_156 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 156 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_156_bind : case1MRow_156 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 156 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_156_ok : checkLimbs 1009 367 156 0 (spComb 0 case1MRow_156 case1NPacked) = true := case1Product (cached tabU8 tabV7 tabS28 (by decide +kernel))

theorem case1NBound_157_ok : checkLimbBound 1009 367 (case1NPacked.getD 157 0) = true := case1Bound (by decide)
def case1MRow_157 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 157 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_157_bind : case1MRow_157 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 157 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_157_ok : checkLimbs 1009 367 157 0 (spComb 0 case1MRow_157 case1NPacked) = true := case1Product (cached tabU8 tabV8 tabS27 (by decide +kernel))

theorem case1NBound_158_ok : checkLimbBound 1009 367 (case1NPacked.getD 158 0) = true := case1Bound (by decide)
def case1MRow_158 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 158 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_158_bind : case1MRow_158 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 158 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_158_ok : checkLimbs 1009 367 158 0 (spComb 0 case1MRow_158 case1NPacked) = true := case1Product (cached tabU8 tabV8 tabS28 (by decide +kernel))

theorem case1NBound_159_ok : checkLimbBound 1009 367 (case1NPacked.getD 159 0) = true := case1Bound (by decide)
def case1MRow_159 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 159 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_159_bind : case1MRow_159 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 159 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_159_ok : checkLimbs 1009 367 159 0 (spComb 0 case1MRow_159 case1NPacked) = true := case1Product (cached tabU8 tabV8 tabS29 (by decide +kernel))

theorem case1NBound_160_ok : checkLimbBound 1009 367 (case1NPacked.getD 160 0) = true := case1Bound (by decide)
def case1MRow_160 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 160 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_160_bind : case1MRow_160 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 160 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_160_ok : checkLimbs 1009 367 160 0 (spComb 0 case1MRow_160 case1NPacked) = true := case1Product (cached tabU8 tabV9 tabS27 (by decide +kernel))

theorem case1NBound_161_ok : checkLimbBound 1009 367 (case1NPacked.getD 161 0) = true := case1Bound (by decide)
def case1MRow_161 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 161 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_161_bind : case1MRow_161 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 161 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_161_ok : checkLimbs 1009 367 161 0 (spComb 0 case1MRow_161 case1NPacked) = true := case1Product (cached tabU8 tabV9 tabS28 (by decide +kernel))

theorem case1NBound_162_ok : checkLimbBound 1009 367 (case1NPacked.getD 162 0) = true := case1Bound (by decide)
def case1MRow_162 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 162 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_162_bind : case1MRow_162 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 162 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_162_ok : checkLimbs 1009 367 162 0 (spComb 0 case1MRow_162 case1NPacked) = true := case1Product (cached tabU8 tabV9 tabS29 (by decide +kernel))

theorem case1NBound_163_ok : checkLimbBound 1009 367 (case1NPacked.getD 163 0) = true := case1Bound (by decide)
def case1MRow_163 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 163 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_163_bind : case1MRow_163 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 163 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_163_ok : checkLimbs 1009 367 163 0 (spComb 0 case1MRow_163 case1NPacked) = true := case1Product (cached tabU8 tabV9 tabS30 (by decide +kernel))

theorem case1NBound_164_ok : checkLimbBound 1009 367 (case1NPacked.getD 164 0) = true := case1Bound (by decide)
def case1MRow_164 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 164 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_164_bind : case1MRow_164 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 164 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_164_ok : checkLimbs 1009 367 164 0 (spComb 0 case1MRow_164 case1NPacked) = true := case1Product (cached tabU8 tabV10 tabS27 (by decide +kernel))

theorem case1NBound_165_ok : checkLimbBound 1009 367 (case1NPacked.getD 165 0) = true := case1Bound (by decide)
def case1MRow_165 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 165 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_165_bind : case1MRow_165 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 165 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_165_ok : checkLimbs 1009 367 165 0 (spComb 0 case1MRow_165 case1NPacked) = true := case1Product (cached tabU8 tabV10 tabS28 (by decide +kernel))

theorem case1NBound_166_ok : checkLimbBound 1009 367 (case1NPacked.getD 166 0) = true := case1Bound (by decide)
def case1MRow_166 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 166 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_166_bind : case1MRow_166 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 166 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_166_ok : checkLimbs 1009 367 166 0 (spComb 0 case1MRow_166 case1NPacked) = true := case1Product (cached tabU8 tabV10 tabS29 (by decide +kernel))

theorem case1NBound_167_ok : checkLimbBound 1009 367 (case1NPacked.getD 167 0) = true := case1Bound (by decide)
def case1MRow_167 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 167 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_167_bind : case1MRow_167 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 167 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_167_ok : checkLimbs 1009 367 167 0 (spComb 0 case1MRow_167 case1NPacked) = true := case1Product (cached tabU8 tabV10 tabS30 (by decide +kernel))

theorem case1NBound_168_ok : checkLimbBound 1009 367 (case1NPacked.getD 168 0) = true := case1Bound (by decide)
def case1MRow_168 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 168 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_168_bind : case1MRow_168 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 168 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_168_ok : checkLimbs 1009 367 168 0 (spComb 0 case1MRow_168 case1NPacked) = true := case1Product (cached tabU8 tabV10 tabS31 (by decide +kernel))

theorem case1NBound_169_ok : checkLimbBound 1009 367 (case1NPacked.getD 169 0) = true := case1Bound (by decide)
def case1MRow_169 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 169 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_169_bind : case1MRow_169 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 169 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_169_ok : checkLimbs 1009 367 169 0 (spComb 0 case1MRow_169 case1NPacked) = true := case1Product (cached tabU8 tabV10 tabS37 (by decide +kernel))

theorem case1NBound_170_ok : checkLimbBound 1009 367 (case1NPacked.getD 170 0) = true := case1Bound (by decide)
def case1MRow_170 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 170 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_170_bind : case1MRow_170 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 170 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_170_ok : checkLimbs 1009 367 170 0 (spComb 0 case1MRow_170 case1NPacked) = true := case1Product (cached tabU8 tabV11 tabS27 (by decide +kernel))

theorem case1NBound_171_ok : checkLimbBound 1009 367 (case1NPacked.getD 171 0) = true := case1Bound (by decide)
def case1MRow_171 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 171 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_171_bind : case1MRow_171 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 171 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_171_ok : checkLimbs 1009 367 171 0 (spComb 0 case1MRow_171 case1NPacked) = true := case1Product (cached tabU8 tabV11 tabS28 (by decide +kernel))

theorem case1NBound_172_ok : checkLimbBound 1009 367 (case1NPacked.getD 172 0) = true := case1Bound (by decide)
def case1MRow_172 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 172 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_172_bind : case1MRow_172 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 172 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_172_ok : checkLimbs 1009 367 172 0 (spComb 0 case1MRow_172 case1NPacked) = true := case1Product (cached tabU8 tabV11 tabS29 (by decide +kernel))

theorem case1NBound_173_ok : checkLimbBound 1009 367 (case1NPacked.getD 173 0) = true := case1Bound (by decide)
def case1MRow_173 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 173 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_173_bind : case1MRow_173 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 173 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_173_ok : checkLimbs 1009 367 173 0 (spComb 0 case1MRow_173 case1NPacked) = true := case1Product (cached tabU8 tabV11 tabS30 (by decide +kernel))

theorem case1NBound_174_ok : checkLimbBound 1009 367 (case1NPacked.getD 174 0) = true := case1Bound (by decide)
def case1MRow_174 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 174 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_174_bind : case1MRow_174 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 174 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_174_ok : checkLimbs 1009 367 174 0 (spComb 0 case1MRow_174 case1NPacked) = true := case1Product (cached tabU8 tabV11 tabS31 (by decide +kernel))

theorem case1NBound_175_ok : checkLimbBound 1009 367 (case1NPacked.getD 175 0) = true := case1Bound (by decide)
def case1MRow_175 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 175 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_175_bind : case1MRow_175 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 175 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_175_ok : checkLimbs 1009 367 175 0 (spComb 0 case1MRow_175 case1NPacked) = true := case1Product (cached tabU8 tabV11 tabS32 (by decide +kernel))

theorem case1NBound_176_ok : checkLimbBound 1009 367 (case1NPacked.getD 176 0) = true := case1Bound (by decide)
def case1MRow_176 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 176 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_176_bind : case1MRow_176 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 176 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_176_ok : checkLimbs 1009 367 176 0 (spComb 0 case1MRow_176 case1NPacked) = true := case1Product (cached tabU8 tabV11 tabS17 (by decide +kernel))

theorem case1NBound_177_ok : checkLimbBound 1009 367 (case1NPacked.getD 177 0) = true := case1Bound (by decide)
def case1MRow_177 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 177 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_177_bind : case1MRow_177 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 177 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_177_ok : checkLimbs 1009 367 177 0 (spComb 0 case1MRow_177 case1NPacked) = true := case1Product (cached tabU8 tabV11 tabS37 (by decide +kernel))

theorem case1NBound_178_ok : checkLimbBound 1009 367 (case1NPacked.getD 178 0) = true := case1Bound (by decide)
def case1MRow_178 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 178 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_178_bind : case1MRow_178 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 178 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_178_ok : checkLimbs 1009 367 178 0 (spComb 0 case1MRow_178 case1NPacked) = true := case1Product (cached tabU8 tabV11 tabS38 (by decide +kernel))

theorem case1NBound_179_ok : checkLimbBound 1009 367 (case1NPacked.getD 179 0) = true := case1Bound (by decide)
def case1MRow_179 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 179 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_179_bind : case1MRow_179 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 179 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_179_ok : checkLimbs 1009 367 179 0 (spComb 0 case1MRow_179 case1NPacked) = true := case1Product (cached tabU9 tabV4 tabS77 (by decide +kernel))

theorem case1NBound_180_ok : checkLimbBound 1009 367 (case1NPacked.getD 180 0) = true := case1Bound (by decide)
def case1MRow_180 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 180 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_180_bind : case1MRow_180 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 180 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_180_ok : checkLimbs 1009 367 180 0 (spComb 0 case1MRow_180 case1NPacked) = true := case1Product (cached tabU9 tabV4 tabS78 (by decide +kernel))

theorem case1NBound_181_ok : checkLimbBound 1009 367 (case1NPacked.getD 181 0) = true := case1Bound (by decide)
def case1MRow_181 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 181 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_181_bind : case1MRow_181 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 181 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_181_ok : checkLimbs 1009 367 181 0 (spComb 0 case1MRow_181 case1NPacked) = true := case1Product (cached tabU9 tabV4 tabS79 (by decide +kernel))

theorem case1NBound_182_ok : checkLimbBound 1009 367 (case1NPacked.getD 182 0) = true := case1Bound (by decide)
def case1MRow_182 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 182 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_182_bind : case1MRow_182 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 182 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_182_ok : checkLimbs 1009 367 182 0 (spComb 0 case1MRow_182 case1NPacked) = true := case1Product (cached tabU9 tabV4 tabS80 (by decide +kernel))

theorem case1NBound_183_ok : checkLimbBound 1009 367 (case1NPacked.getD 183 0) = true := case1Bound (by decide)
def case1MRow_183 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 183 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_183_bind : case1MRow_183 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 183 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_183_ok : checkLimbs 1009 367 183 0 (spComb 0 case1MRow_183 case1NPacked) = true := case1Product (cached tabU9 tabV5 tabS77 (by decide +kernel))

theorem case1NBound_184_ok : checkLimbBound 1009 367 (case1NPacked.getD 184 0) = true := case1Bound (by decide)
def case1MRow_184 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 184 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_184_bind : case1MRow_184 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 184 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_184_ok : checkLimbs 1009 367 184 0 (spComb 0 case1MRow_184 case1NPacked) = true := case1Product (cached tabU9 tabV5 tabS78 (by decide +kernel))

theorem case1NBound_185_ok : checkLimbBound 1009 367 (case1NPacked.getD 185 0) = true := case1Bound (by decide)
def case1MRow_185 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 185 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_185_bind : case1MRow_185 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 185 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_185_ok : checkLimbs 1009 367 185 0 (spComb 0 case1MRow_185 case1NPacked) = true := case1Product (cached tabU9 tabV7 tabS27 (by decide +kernel))

end Conjectures.Erdos.P931
