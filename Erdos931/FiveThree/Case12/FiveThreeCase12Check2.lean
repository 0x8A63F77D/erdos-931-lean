module
public import Erdos931.FiveThree.Case12.FiveThreeCase12Data

@[expose] public section

namespace Conjectures.Erdos.P931
open Packed53.Width30

def case12MRow_124 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 124 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_124_bind : case12MRow_124 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 124 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_124_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 124 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_124_ok : checkLimbsB 30 1073741824 1009 372 124 0 (spComb 0 case12MRow_124 case12NPacked) = true := case12Product (cached tabU7 tabV3 tabS46 (by decide +kernel))

def case12MRow_125 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 125 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_125_bind : case12MRow_125 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 125 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_125_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 125 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_125_ok : checkLimbsB 30 1073741824 1009 372 125 0 (spComb 0 case12MRow_125 case12NPacked) = true := case12Product (cached tabU7 tabV3 tabS47 (by decide +kernel))

def case12MRow_126 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 126 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_126_bind : case12MRow_126 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 126 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_126_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 126 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_126_ok : checkLimbsB 30 1073741824 1009 372 126 0 (spComb 0 case12MRow_126 case12NPacked) = true := case12Product (cached tabU7 tabV3 tabS48 (by decide +kernel))

def case12MRow_127 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 127 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_127_bind : case12MRow_127 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 127 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_127_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 127 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_127_ok : checkLimbsB 30 1073741824 1009 372 127 0 (spComb 0 case12MRow_127 case12NPacked) = true := case12Product (cached tabU7 tabV3 tabS49 (by decide +kernel))

def case12MRow_128 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 128 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_128_bind : case12MRow_128 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 128 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_128_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 128 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_128_ok : checkLimbsB 30 1073741824 1009 372 128 0 (spComb 0 case12MRow_128 case12NPacked) = true := case12Product (cached tabU7 tabV3 tabS50 (by decide +kernel))

def case12MRow_129 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 129 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_129_bind : case12MRow_129 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 129 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_129_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 129 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_129_ok : checkLimbsB 30 1073741824 1009 372 129 0 (spComb 0 case12MRow_129 case12NPacked) = true := case12Product (cached tabU7 tabV3 tabS51 (by decide +kernel))

def case12MRow_130 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 130 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_130_bind : case12MRow_130 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 130 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_130_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 130 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_130_ok : checkLimbsB 30 1073741824 1009 372 130 0 (spComb 0 case12MRow_130 case12NPacked) = true := case12Product (cached tabU7 tabV3 tabS52 (by decide +kernel))

def case12MRow_131 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 131 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_131_bind : case12MRow_131 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 131 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_131_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 131 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_131_ok : checkLimbsB 30 1073741824 1009 372 131 0 (spComb 0 case12MRow_131 case12NPacked) = true := case12Product (cached tabU7 tabV3 tabS53 (by decide +kernel))

def case12MRow_132 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 132 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_132_bind : case12MRow_132 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 132 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_132_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 132 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_132_ok : checkLimbsB 30 1073741824 1009 372 132 0 (spComb 0 case12MRow_132 case12NPacked) = true := case12Product (cached tabU7 tabV3 tabS54 (by decide +kernel))

def case12MRow_133 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 133 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_133_bind : case12MRow_133 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 133 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_133_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 133 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_133_ok : checkLimbsB 30 1073741824 1009 372 133 0 (spComb 0 case12MRow_133 case12NPacked) = true := case12Product (cached tabU7 tabV3 tabS55 (by decide +kernel))

def case12MRow_134 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 134 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_134_bind : case12MRow_134 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 134 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_134_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 134 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_134_ok : checkLimbsB 30 1073741824 1009 372 134 0 (spComb 0 case12MRow_134 case12NPacked) = true := case12Product (cached tabU7 tabV3 tabS56 (by decide +kernel))

def case12MRow_135 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 135 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_135_bind : case12MRow_135 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 135 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_135_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 135 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_135_ok : checkLimbsB 30 1073741824 1009 372 135 0 (spComb 0 case12MRow_135 case12NPacked) = true := case12Product (cached tabU7 tabV3 tabS57 (by decide +kernel))

def case12MRow_136 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 136 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_136_bind : case12MRow_136 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 136 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_136_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 136 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_136_ok : checkLimbsB 30 1073741824 1009 372 136 0 (spComb 0 case12MRow_136 case12NPacked) = true := case12Product (cached tabU8 tabV0 tabS77 (by decide +kernel))

def case12MRow_137 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 137 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_137_bind : case12MRow_137 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 137 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_137_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 137 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_137_ok : checkLimbsB 30 1073741824 1009 372 137 0 (spComb 0 case12MRow_137 case12NPacked) = true := case12Product (cached tabU8 tabV0 tabS78 (by decide +kernel))

def case12MRow_138 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 138 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_138_bind : case12MRow_138 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 138 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_138_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 138 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_138_ok : checkLimbsB 30 1073741824 1009 372 138 0 (spComb 0 case12MRow_138 case12NPacked) = true := case12Product (cached tabU8 tabV0 tabS79 (by decide +kernel))

def case12MRow_139 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 139 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_139_bind : case12MRow_139 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 139 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_139_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 139 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_139_ok : checkLimbsB 30 1073741824 1009 372 139 0 (spComb 0 case12MRow_139 case12NPacked) = true := case12Product (cached tabU8 tabV0 tabS80 (by decide +kernel))

def case12MRow_140 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 140 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_140_bind : case12MRow_140 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 140 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_140_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 140 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_140_ok : checkLimbsB 30 1073741824 1009 372 140 0 (spComb 0 case12MRow_140 case12NPacked) = true := case12Product (cached tabU8 tabV0 tabS81 (by decide +kernel))

def case12MRow_141 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 141 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_141_bind : case12MRow_141 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 141 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_141_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 141 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_141_ok : checkLimbsB 30 1073741824 1009 372 141 0 (spComb 0 case12MRow_141 case12NPacked) = true := case12Product (cached tabU8 tabV0 tabS83 (by decide +kernel))

def case12MRow_142 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 142 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_142_bind : case12MRow_142 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 142 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_142_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 142 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_142_ok : checkLimbsB 30 1073741824 1009 372 142 0 (spComb 0 case12MRow_142 case12NPacked) = true := case12Product (cached tabU8 tabV0 tabS84 (by decide +kernel))

def case12MRow_143 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 143 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_143_bind : case12MRow_143 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 143 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_143_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 143 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_143_ok : checkLimbsB 30 1073741824 1009 372 143 0 (spComb 0 case12MRow_143 case12NPacked) = true := case12Product (cached tabU8 tabV0 tabS27 (by decide +kernel))

def case12MRow_144 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 144 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_144_bind : case12MRow_144 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 144 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_144_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 144 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_144_ok : checkLimbsB 30 1073741824 1009 372 144 0 (spComb 0 case12MRow_144 case12NPacked) = true := case12Product (cached tabU8 tabV0 tabS28 (by decide +kernel))

def case12MRow_145 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 145 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_145_bind : case12MRow_145 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 145 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_145_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 145 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_145_ok : checkLimbsB 30 1073741824 1009 372 145 0 (spComb 0 case12MRow_145 case12NPacked) = true := case12Product (cached tabU8 tabV0 tabS29 (by decide +kernel))

def case12MRow_146 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 146 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_146_bind : case12MRow_146 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 146 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_146_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 146 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_146_ok : checkLimbsB 30 1073741824 1009 372 146 0 (spComb 0 case12MRow_146 case12NPacked) = true := case12Product (cached tabU8 tabV1 tabS77 (by decide +kernel))

def case12MRow_147 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 147 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_147_bind : case12MRow_147 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 147 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_147_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 147 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_147_ok : checkLimbsB 30 1073741824 1009 372 147 0 (spComb 0 case12MRow_147 case12NPacked) = true := case12Product (cached tabU8 tabV1 tabS78 (by decide +kernel))

def case12MRow_148 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 148 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_148_bind : case12MRow_148 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 148 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_148_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 148 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_148_ok : checkLimbsB 30 1073741824 1009 372 148 0 (spComb 0 case12MRow_148 case12NPacked) = true := case12Product (cached tabU8 tabV1 tabS79 (by decide +kernel))

def case12MRow_149 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 149 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_149_bind : case12MRow_149 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 149 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_149_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 149 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_149_ok : checkLimbsB 30 1073741824 1009 372 149 0 (spComb 0 case12MRow_149 case12NPacked) = true := case12Product (cached tabU8 tabV1 tabS27 (by decide +kernel))

def case12MRow_150 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 150 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_150_bind : case12MRow_150 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 150 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_150_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 150 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_150_ok : checkLimbsB 30 1073741824 1009 372 150 0 (spComb 0 case12MRow_150 case12NPacked) = true := case12Product (cached tabU8 tabV1 tabS28 (by decide +kernel))

def case12MRow_151 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 151 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_151_bind : case12MRow_151 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 151 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_151_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 151 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_151_ok : checkLimbsB 30 1073741824 1009 372 151 0 (spComb 0 case12MRow_151 case12NPacked) = true := case12Product (cached tabU8 tabV1 tabS29 (by decide +kernel))

def case12MRow_152 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 152 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_152_bind : case12MRow_152 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 152 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_152_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 152 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_152_ok : checkLimbsB 30 1073741824 1009 372 152 0 (spComb 0 case12MRow_152 case12NPacked) = true := case12Product (cached tabU8 tabV1 tabS30 (by decide +kernel))

def case12MRow_153 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 153 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_153_bind : case12MRow_153 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 153 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_153_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 153 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_153_ok : checkLimbsB 30 1073741824 1009 372 153 0 (spComb 0 case12MRow_153 case12NPacked) = true := case12Product (cached tabU8 tabV2 tabS77 (by decide +kernel))

def case12MRow_154 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 154 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_154_bind : case12MRow_154 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 154 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_154_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 154 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_154_ok : checkLimbsB 30 1073741824 1009 372 154 0 (spComb 0 case12MRow_154 case12NPacked) = true := case12Product (cached tabU8 tabV2 tabS27 (by decide +kernel))

def case12MRow_155 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 155 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_155_bind : case12MRow_155 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 155 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_155_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 155 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_155_ok : checkLimbsB 30 1073741824 1009 372 155 0 (spComb 0 case12MRow_155 case12NPacked) = true := case12Product (cached tabU8 tabV2 tabS28 (by decide +kernel))

def case12MRow_156 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 156 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_156_bind : case12MRow_156 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 156 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_156_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 156 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_156_ok : checkLimbsB 30 1073741824 1009 372 156 0 (spComb 0 case12MRow_156 case12NPacked) = true := case12Product (cached tabU8 tabV2 tabS29 (by decide +kernel))

def case12MRow_157 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 157 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_157_bind : case12MRow_157 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 157 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_157_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 157 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_157_ok : checkLimbsB 30 1073741824 1009 372 157 0 (spComb 0 case12MRow_157 case12NPacked) = true := case12Product (cached tabU8 tabV2 tabS30 (by decide +kernel))

def case12MRow_158 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 158 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_158_bind : case12MRow_158 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 158 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_158_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 158 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_158_ok : checkLimbsB 30 1073741824 1009 372 158 0 (spComb 0 case12MRow_158 case12NPacked) = true := case12Product (cached tabU8 tabV2 tabS31 (by decide +kernel))

def case12MRow_159 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 159 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_159_bind : case12MRow_159 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 159 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_159_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 159 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_159_ok : checkLimbsB 30 1073741824 1009 372 159 0 (spComb 0 case12MRow_159 case12NPacked) = true := case12Product (cached tabU8 tabV2 tabS17 (by decide +kernel))

def case12MRow_160 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 160 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_160_bind : case12MRow_160 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 160 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_160_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 160 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_160_ok : checkLimbsB 30 1073741824 1009 372 160 0 (spComb 0 case12MRow_160 case12NPacked) = true := case12Product (cached tabU8 tabV2 tabS18 (by decide +kernel))

def case12MRow_161 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 161 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_161_bind : case12MRow_161 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 161 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_161_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 161 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_161_ok : checkLimbsB 30 1073741824 1009 372 161 0 (spComb 0 case12MRow_161 case12NPacked) = true := case12Product (cached tabU8 tabV3 tabS27 (by decide +kernel))

def case12MRow_162 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 162 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_162_bind : case12MRow_162 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 162 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_162_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 162 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_162_ok : checkLimbsB 30 1073741824 1009 372 162 0 (spComb 0 case12MRow_162 case12NPacked) = true := case12Product (cached tabU8 tabV3 tabS28 (by decide +kernel))

def case12MRow_163 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 163 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_163_bind : case12MRow_163 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 163 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_163_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 163 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_163_ok : checkLimbsB 30 1073741824 1009 372 163 0 (spComb 0 case12MRow_163 case12NPacked) = true := case12Product (cached tabU8 tabV3 tabS29 (by decide +kernel))

def case12MRow_164 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 164 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_164_bind : case12MRow_164 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 164 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_164_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 164 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_164_ok : checkLimbsB 30 1073741824 1009 372 164 0 (spComb 0 case12MRow_164 case12NPacked) = true := case12Product (cached tabU8 tabV3 tabS30 (by decide +kernel))

def case12MRow_165 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 165 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_165_bind : case12MRow_165 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 165 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_165_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 165 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_165_ok : checkLimbsB 30 1073741824 1009 372 165 0 (spComb 0 case12MRow_165 case12NPacked) = true := case12Product (cached tabU8 tabV3 tabS31 (by decide +kernel))

def case12MRow_166 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 166 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_166_bind : case12MRow_166 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 166 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_166_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 166 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_166_ok : checkLimbsB 30 1073741824 1009 372 166 0 (spComb 0 case12MRow_166 case12NPacked) = true := case12Product (cached tabU8 tabV3 tabS32 (by decide +kernel))

def case12MRow_167 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 167 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_167_bind : case12MRow_167 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 167 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_167_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 167 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_167_ok : checkLimbsB 30 1073741824 1009 372 167 0 (spComb 0 case12MRow_167 case12NPacked) = true := case12Product (cached tabU8 tabV3 tabS17 (by decide +kernel))

def case12MRow_168 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 168 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_168_bind : case12MRow_168 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 168 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_168_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 168 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_168_ok : checkLimbsB 30 1073741824 1009 372 168 0 (spComb 0 case12MRow_168 case12NPacked) = true := case12Product (cached tabU8 tabV3 tabS18 (by decide +kernel))

def case12MRow_169 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 169 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_169_bind : case12MRow_169 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 169 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_169_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 169 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_169_ok : checkLimbsB 30 1073741824 1009 372 169 0 (spComb 0 case12MRow_169 case12NPacked) = true := case12Product (cached tabU8 tabV3 tabS19 (by decide +kernel))

def case12MRow_170 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 170 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_170_bind : case12MRow_170 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 170 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_170_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 170 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_170_ok : checkLimbsB 30 1073741824 1009 372 170 0 (spComb 0 case12MRow_170 case12NPacked) = true := case12Product (cached tabU8 tabV3 tabS20 (by decide +kernel))

def case12MRow_171 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 171 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_171_bind : case12MRow_171 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 171 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_171_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 171 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_171_ok : checkLimbsB 30 1073741824 1009 372 171 0 (spComb 0 case12MRow_171 case12NPacked) = true := case12Product (cached tabU8 tabV3 tabS12 (by decide +kernel))

def case12MRow_172 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 172 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_172_bind : case12MRow_172 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 172 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_172_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 172 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_172_ok : checkLimbsB 30 1073741824 1009 372 172 0 (spComb 0 case12MRow_172 case12NPacked) = true := case12Product (cached tabU8 tabV3 tabS13 (by decide +kernel))

def case12MRow_173 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 173 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_173_bind : case12MRow_173 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 173 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_173_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 173 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_173_ok : checkLimbsB 30 1073741824 1009 372 173 0 (spComb 0 case12MRow_173 case12NPacked) = true := case12Product (cached tabU9 tabV0 tabS77 (by decide +kernel))

def case12MRow_174 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 174 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_174_bind : case12MRow_174 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 174 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_174_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 174 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_174_ok : checkLimbsB 30 1073741824 1009 372 174 0 (spComb 0 case12MRow_174 case12NPacked) = true := case12Product (cached tabU9 tabV0 tabS78 (by decide +kernel))

def case12MRow_175 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 175 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_175_bind : case12MRow_175 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 175 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_175_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 175 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_175_ok : checkLimbsB 30 1073741824 1009 372 175 0 (spComb 0 case12MRow_175 case12NPacked) = true := case12Product (cached tabU9 tabV0 tabS79 (by decide +kernel))

def case12MRow_176 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 176 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_176_bind : case12MRow_176 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 176 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_176_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 176 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_176_ok : checkLimbsB 30 1073741824 1009 372 176 0 (spComb 0 case12MRow_176 case12NPacked) = true := case12Product (cached tabU9 tabV0 tabS80 (by decide +kernel))

def case12MRow_177 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 177 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_177_bind : case12MRow_177 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 177 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_177_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 177 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_177_ok : checkLimbsB 30 1073741824 1009 372 177 0 (spComb 0 case12MRow_177 case12NPacked) = true := case12Product (cached tabU9 tabV0 tabS83 (by decide +kernel))

def case12MRow_178 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 178 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_178_bind : case12MRow_178 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 178 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_178_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 178 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_178_ok : checkLimbsB 30 1073741824 1009 372 178 0 (spComb 0 case12MRow_178 case12NPacked) = true := case12Product (cached tabU9 tabV0 tabS27 (by decide +kernel))

def case12MRow_179 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 179 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_179_bind : case12MRow_179 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 179 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_179_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 179 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_179_ok : checkLimbsB 30 1073741824 1009 372 179 0 (spComb 0 case12MRow_179 case12NPacked) = true := case12Product (cached tabU9 tabV0 tabS28 (by decide +kernel))

def case12MRow_180 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 180 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_180_bind : case12MRow_180 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 180 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_180_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 180 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_180_ok : checkLimbsB 30 1073741824 1009 372 180 0 (spComb 0 case12MRow_180 case12NPacked) = true := case12Product (cached tabU9 tabV1 tabS77 (by decide +kernel))

def case12MRow_181 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 181 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_181_bind : case12MRow_181 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 181 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_181_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 181 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_181_ok : checkLimbsB 30 1073741824 1009 372 181 0 (spComb 0 case12MRow_181 case12NPacked) = true := case12Product (cached tabU9 tabV1 tabS78 (by decide +kernel))

def case12MRow_182 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 182 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_182_bind : case12MRow_182 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 182 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_182_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 182 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_182_ok : checkLimbsB 30 1073741824 1009 372 182 0 (spComb 0 case12MRow_182 case12NPacked) = true := case12Product (cached tabU9 tabV1 tabS27 (by decide +kernel))

def case12MRow_183 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 183 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_183_bind : case12MRow_183 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 183 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_183_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 183 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_183_ok : checkLimbsB 30 1073741824 1009 372 183 0 (spComb 0 case12MRow_183 case12NPacked) = true := case12Product (cached tabU9 tabV1 tabS28 (by decide +kernel))

def case12MRow_184 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 184 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_184_bind : case12MRow_184 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 184 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_184_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 184 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_184_ok : checkLimbsB 30 1073741824 1009 372 184 0 (spComb 0 case12MRow_184 case12NPacked) = true := case12Product (cached tabU9 tabV1 tabS29 (by decide +kernel))

def case12MRow_185 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 185 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_185_bind : case12MRow_185 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 185 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_185_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 185 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_185_ok : checkLimbsB 30 1073741824 1009 372 185 0 (spComb 0 case12MRow_185 case12NPacked) = true := case12Product (cached tabU9 tabV2 tabS27 (by decide +kernel))

end Conjectures.Erdos.P931
