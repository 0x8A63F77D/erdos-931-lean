module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_135 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 135 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_135_bind : case6MRow_135 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 135 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_135_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 135 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_135_ok : checkLimbsB 32 4294967296 1009 1601 135 0 (spComb 0 case6MRow_135 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_136 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 136 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_136_bind : case6MRow_136 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 136 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_136_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 136 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_136_ok : checkLimbsB 32 4294967296 1009 1601 136 0 (spComb 0 case6MRow_136 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_137 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 137 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_137_bind : case6MRow_137 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 137 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_137_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 137 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_137_ok : checkLimbsB 32 4294967296 1009 1601 137 0 (spComb 0 case6MRow_137 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_138 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 138 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_138_bind : case6MRow_138 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 138 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_138_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 138 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_138_ok : checkLimbsB 32 4294967296 1009 1601 138 0 (spComb 0 case6MRow_138 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_139 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 139 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_139_bind : case6MRow_139 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 139 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_139_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 139 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_139_ok : checkLimbsB 32 4294967296 1009 1601 139 0 (spComb 0 case6MRow_139 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_140 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 140 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_140_bind : case6MRow_140 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 140 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_140_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 140 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_140_ok : checkLimbsB 32 4294967296 1009 1601 140 0 (spComb 0 case6MRow_140 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_141 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 141 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_141_bind : case6MRow_141 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 141 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_141_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 141 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_141_ok : checkLimbsB 32 4294967296 1009 1601 141 0 (spComb 0 case6MRow_141 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_142 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 142 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_142_bind : case6MRow_142 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 142 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_142_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 142 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_142_ok : checkLimbsB 32 4294967296 1009 1601 142 0 (spComb 0 case6MRow_142 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_143 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 143 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_143_bind : case6MRow_143 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 143 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_143_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 143 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_143_ok : checkLimbsB 32 4294967296 1009 1601 143 0 (spComb 0 case6MRow_143 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_144 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 144 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_144_bind : case6MRow_144 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 144 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_144_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 144 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_144_ok : checkLimbsB 32 4294967296 1009 1601 144 0 (spComb 0 case6MRow_144 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_145 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 145 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_145_bind : case6MRow_145 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 145 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_145_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 145 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_145_ok : checkLimbsB 32 4294967296 1009 1601 145 0 (spComb 0 case6MRow_145 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_146 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 146 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_146_bind : case6MRow_146 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 146 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_146_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 146 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_146_ok : checkLimbsB 32 4294967296 1009 1601 146 0 (spComb 0 case6MRow_146 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_147 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 147 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_147_bind : case6MRow_147 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 147 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_147_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 147 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_147_ok : checkLimbsB 32 4294967296 1009 1601 147 0 (spComb 0 case6MRow_147 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_148 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 148 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_148_bind : case6MRow_148 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 148 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_148_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 148 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_148_ok : checkLimbsB 32 4294967296 1009 1601 148 0 (spComb 0 case6MRow_148 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_149 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 149 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_149_bind : case6MRow_149 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 149 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_149_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 149 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_149_ok : checkLimbsB 32 4294967296 1009 1601 149 0 (spComb 0 case6MRow_149 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_150 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 150 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_150_bind : case6MRow_150 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 150 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_150_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 150 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_150_ok : checkLimbsB 32 4294967296 1009 1601 150 0 (spComb 0 case6MRow_150 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_151 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 151 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_151_bind : case6MRow_151 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 151 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_151_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 151 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_151_ok : checkLimbsB 32 4294967296 1009 1601 151 0 (spComb 0 case6MRow_151 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_152 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 152 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_152_bind : case6MRow_152 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 152 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_152_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 152 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_152_ok : checkLimbsB 32 4294967296 1009 1601 152 0 (spComb 0 case6MRow_152 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_153 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 153 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_153_bind : case6MRow_153 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 153 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_153_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 153 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_153_ok : checkLimbsB 32 4294967296 1009 1601 153 0 (spComb 0 case6MRow_153 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_154 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 154 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_154_bind : case6MRow_154 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 154 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_154_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 154 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_154_ok : checkLimbsB 32 4294967296 1009 1601 154 0 (spComb 0 case6MRow_154 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_155 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 155 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_155_bind : case6MRow_155 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 155 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_155_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 155 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_155_ok : checkLimbsB 32 4294967296 1009 1601 155 0 (spComb 0 case6MRow_155 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_156 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 156 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_156_bind : case6MRow_156 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 156 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_156_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 156 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_156_ok : checkLimbsB 32 4294967296 1009 1601 156 0 (spComb 0 case6MRow_156 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_157 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 157 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_157_bind : case6MRow_157 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 157 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_157_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 157 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_157_ok : checkLimbsB 32 4294967296 1009 1601 157 0 (spComb 0 case6MRow_157 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_158 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 158 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_158_bind : case6MRow_158 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 158 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_158_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 158 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_158_ok : checkLimbsB 32 4294967296 1009 1601 158 0 (spComb 0 case6MRow_158 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_159 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 159 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_159_bind : case6MRow_159 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 159 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_159_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 159 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_159_ok : checkLimbsB 32 4294967296 1009 1601 159 0 (spComb 0 case6MRow_159 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_160 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 160 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_160_bind : case6MRow_160 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 160 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_160_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 160 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_160_ok : checkLimbsB 32 4294967296 1009 1601 160 0 (spComb 0 case6MRow_160 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_161 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 161 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_161_bind : case6MRow_161 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 161 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_161_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 161 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_161_ok : checkLimbsB 32 4294967296 1009 1601 161 0 (spComb 0 case6MRow_161 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_162 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 162 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_162_bind : case6MRow_162 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 162 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_162_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 162 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_162_ok : checkLimbsB 32 4294967296 1009 1601 162 0 (spComb 0 case6MRow_162 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_163 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 163 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_163_bind : case6MRow_163 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 163 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_163_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 163 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_163_ok : checkLimbsB 32 4294967296 1009 1601 163 0 (spComb 0 case6MRow_163 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_164 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 164 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_164_bind : case6MRow_164 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 164 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_164_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 164 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_164_ok : checkLimbsB 32 4294967296 1009 1601 164 0 (spComb 0 case6MRow_164 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_165 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 165 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_165_bind : case6MRow_165 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 165 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_165_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 165 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_165_ok : checkLimbsB 32 4294967296 1009 1601 165 0 (spComb 0 case6MRow_165 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_166 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 166 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_166_bind : case6MRow_166 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 166 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_166_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 166 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_166_ok : checkLimbsB 32 4294967296 1009 1601 166 0 (spComb 0 case6MRow_166 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_167 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 167 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_167_bind : case6MRow_167 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 167 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_167_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 167 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_167_ok : checkLimbsB 32 4294967296 1009 1601 167 0 (spComb 0 case6MRow_167 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_168 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 168 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_168_bind : case6MRow_168 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 168 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_168_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 168 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_168_ok : checkLimbsB 32 4294967296 1009 1601 168 0 (spComb 0 case6MRow_168 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_169 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 169 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_169_bind : case6MRow_169 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 169 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_169_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 169 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_169_ok : checkLimbsB 32 4294967296 1009 1601 169 0 (spComb 0 case6MRow_169 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_170 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 170 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_170_bind : case6MRow_170 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 170 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_170_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 170 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_170_ok : checkLimbsB 32 4294967296 1009 1601 170 0 (spComb 0 case6MRow_170 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_171 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 171 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_171_bind : case6MRow_171 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 171 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_171_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 171 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_171_ok : checkLimbsB 32 4294967296 1009 1601 171 0 (spComb 0 case6MRow_171 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_172 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 172 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_172_bind : case6MRow_172 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 172 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_172_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 172 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_172_ok : checkLimbsB 32 4294967296 1009 1601 172 0 (spComb 0 case6MRow_172 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_173 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 173 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_173_bind : case6MRow_173 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 173 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_173_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 173 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_173_ok : checkLimbsB 32 4294967296 1009 1601 173 0 (spComb 0 case6MRow_173 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_174 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 174 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_174_bind : case6MRow_174 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 174 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_174_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 174 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_174_ok : checkLimbsB 32 4294967296 1009 1601 174 0 (spComb 0 case6MRow_174 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_175 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 175 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_175_bind : case6MRow_175 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 175 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_175_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 175 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_175_ok : checkLimbsB 32 4294967296 1009 1601 175 0 (spComb 0 case6MRow_175 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_176 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 176 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_176_bind : case6MRow_176 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 176 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_176_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 176 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_176_ok : checkLimbsB 32 4294967296 1009 1601 176 0 (spComb 0 case6MRow_176 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_177 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 177 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_177_bind : case6MRow_177 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 177 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_177_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 177 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_177_ok : checkLimbsB 32 4294967296 1009 1601 177 0 (spComb 0 case6MRow_177 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_178 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 178 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_178_bind : case6MRow_178 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 178 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_178_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 178 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_178_ok : checkLimbsB 32 4294967296 1009 1601 178 0 (spComb 0 case6MRow_178 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_179 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 179 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_179_bind : case6MRow_179 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 179 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_179_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 179 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_179_ok : checkLimbsB 32 4294967296 1009 1601 179 0 (spComb 0 case6MRow_179 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_3 : List (List ℕ) := [
  case6MRow_135, case6MRow_136, case6MRow_137, case6MRow_138, case6MRow_139, case6MRow_140, case6MRow_141, case6MRow_142,
  case6MRow_143, case6MRow_144, case6MRow_145, case6MRow_146, case6MRow_147, case6MRow_148, case6MRow_149, case6MRow_150,
  case6MRow_151, case6MRow_152, case6MRow_153, case6MRow_154, case6MRow_155, case6MRow_156, case6MRow_157, case6MRow_158,
  case6MRow_159, case6MRow_160, case6MRow_161, case6MRow_162, case6MRow_163, case6MRow_164, case6MRow_165, case6MRow_166,
  case6MRow_167, case6MRow_168, case6MRow_169, case6MRow_170, case6MRow_171, case6MRow_172, case6MRow_173, case6MRow_174,
  case6MRow_175, case6MRow_176, case6MRow_177, case6MRow_178, case6MRow_179
]
theorem case6MRows_3_len : case6MRows_3.length = 45 := by simp only [case6MRows_3, List.length_cons, List.length_nil]

theorem case6NBound_c3 (i : ℕ) (h1 : 135 ≤ i) (h2 : i < 180) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 157
    (Packed53.rangeSplit 146
      (Packed53.rangeSplit 140
        (Packed53.rangeSplit 137
          (Packed53.rangeSplit 136
            (Packed53.rangeOne case6NBound_135_ok)
            (Packed53.rangeOne case6NBound_136_ok))
          (Packed53.rangeSplit 138
            (Packed53.rangeOne case6NBound_137_ok)
            (Packed53.rangeSplit 139
              (Packed53.rangeOne case6NBound_138_ok)
              (Packed53.rangeOne case6NBound_139_ok))))
        (Packed53.rangeSplit 143
          (Packed53.rangeSplit 141
            (Packed53.rangeOne case6NBound_140_ok)
            (Packed53.rangeSplit 142
              (Packed53.rangeOne case6NBound_141_ok)
              (Packed53.rangeOne case6NBound_142_ok)))
          (Packed53.rangeSplit 144
            (Packed53.rangeOne case6NBound_143_ok)
            (Packed53.rangeSplit 145
              (Packed53.rangeOne case6NBound_144_ok)
              (Packed53.rangeOne case6NBound_145_ok)))))
      (Packed53.rangeSplit 151
        (Packed53.rangeSplit 148
          (Packed53.rangeSplit 147
            (Packed53.rangeOne case6NBound_146_ok)
            (Packed53.rangeOne case6NBound_147_ok))
          (Packed53.rangeSplit 149
            (Packed53.rangeOne case6NBound_148_ok)
            (Packed53.rangeSplit 150
              (Packed53.rangeOne case6NBound_149_ok)
              (Packed53.rangeOne case6NBound_150_ok))))
        (Packed53.rangeSplit 154
          (Packed53.rangeSplit 152
            (Packed53.rangeOne case6NBound_151_ok)
            (Packed53.rangeSplit 153
              (Packed53.rangeOne case6NBound_152_ok)
              (Packed53.rangeOne case6NBound_153_ok)))
          (Packed53.rangeSplit 155
            (Packed53.rangeOne case6NBound_154_ok)
            (Packed53.rangeSplit 156
              (Packed53.rangeOne case6NBound_155_ok)
              (Packed53.rangeOne case6NBound_156_ok))))))
    (Packed53.rangeSplit 168
      (Packed53.rangeSplit 162
        (Packed53.rangeSplit 159
          (Packed53.rangeSplit 158
            (Packed53.rangeOne case6NBound_157_ok)
            (Packed53.rangeOne case6NBound_158_ok))
          (Packed53.rangeSplit 160
            (Packed53.rangeOne case6NBound_159_ok)
            (Packed53.rangeSplit 161
              (Packed53.rangeOne case6NBound_160_ok)
              (Packed53.rangeOne case6NBound_161_ok))))
        (Packed53.rangeSplit 165
          (Packed53.rangeSplit 163
            (Packed53.rangeOne case6NBound_162_ok)
            (Packed53.rangeSplit 164
              (Packed53.rangeOne case6NBound_163_ok)
              (Packed53.rangeOne case6NBound_164_ok)))
          (Packed53.rangeSplit 166
            (Packed53.rangeOne case6NBound_165_ok)
            (Packed53.rangeSplit 167
              (Packed53.rangeOne case6NBound_166_ok)
              (Packed53.rangeOne case6NBound_167_ok)))))
      (Packed53.rangeSplit 174
        (Packed53.rangeSplit 171
          (Packed53.rangeSplit 169
            (Packed53.rangeOne case6NBound_168_ok)
            (Packed53.rangeSplit 170
              (Packed53.rangeOne case6NBound_169_ok)
              (Packed53.rangeOne case6NBound_170_ok)))
          (Packed53.rangeSplit 172
            (Packed53.rangeOne case6NBound_171_ok)
            (Packed53.rangeSplit 173
              (Packed53.rangeOne case6NBound_172_ok)
              (Packed53.rangeOne case6NBound_173_ok))))
        (Packed53.rangeSplit 177
          (Packed53.rangeSplit 175
            (Packed53.rangeOne case6NBound_174_ok)
            (Packed53.rangeSplit 176
              (Packed53.rangeOne case6NBound_175_ok)
              (Packed53.rangeOne case6NBound_176_ok)))
          (Packed53.rangeSplit 178
            (Packed53.rangeOne case6NBound_177_ok)
            (Packed53.rangeSplit 179
              (Packed53.rangeOne case6NBound_178_ok)
              (Packed53.rangeOne case6NBound_179_ok)))))))

theorem case6MRow_bind_c3 (i : ℕ) (h1 : 135 ≤ i) (h2 : i < 180) :
    case6MRows_3.getD (i - 135) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 157
    (Packed53.rangeSplit 146
      (Packed53.rangeSplit 140
        (Packed53.rangeSplit 137
          (Packed53.rangeSplit 136
            (Packed53.rangeOne case6MRow_135_bind)
            (Packed53.rangeOne case6MRow_136_bind))
          (Packed53.rangeSplit 138
            (Packed53.rangeOne case6MRow_137_bind)
            (Packed53.rangeSplit 139
              (Packed53.rangeOne case6MRow_138_bind)
              (Packed53.rangeOne case6MRow_139_bind))))
        (Packed53.rangeSplit 143
          (Packed53.rangeSplit 141
            (Packed53.rangeOne case6MRow_140_bind)
            (Packed53.rangeSplit 142
              (Packed53.rangeOne case6MRow_141_bind)
              (Packed53.rangeOne case6MRow_142_bind)))
          (Packed53.rangeSplit 144
            (Packed53.rangeOne case6MRow_143_bind)
            (Packed53.rangeSplit 145
              (Packed53.rangeOne case6MRow_144_bind)
              (Packed53.rangeOne case6MRow_145_bind)))))
      (Packed53.rangeSplit 151
        (Packed53.rangeSplit 148
          (Packed53.rangeSplit 147
            (Packed53.rangeOne case6MRow_146_bind)
            (Packed53.rangeOne case6MRow_147_bind))
          (Packed53.rangeSplit 149
            (Packed53.rangeOne case6MRow_148_bind)
            (Packed53.rangeSplit 150
              (Packed53.rangeOne case6MRow_149_bind)
              (Packed53.rangeOne case6MRow_150_bind))))
        (Packed53.rangeSplit 154
          (Packed53.rangeSplit 152
            (Packed53.rangeOne case6MRow_151_bind)
            (Packed53.rangeSplit 153
              (Packed53.rangeOne case6MRow_152_bind)
              (Packed53.rangeOne case6MRow_153_bind)))
          (Packed53.rangeSplit 155
            (Packed53.rangeOne case6MRow_154_bind)
            (Packed53.rangeSplit 156
              (Packed53.rangeOne case6MRow_155_bind)
              (Packed53.rangeOne case6MRow_156_bind))))))
    (Packed53.rangeSplit 168
      (Packed53.rangeSplit 162
        (Packed53.rangeSplit 159
          (Packed53.rangeSplit 158
            (Packed53.rangeOne case6MRow_157_bind)
            (Packed53.rangeOne case6MRow_158_bind))
          (Packed53.rangeSplit 160
            (Packed53.rangeOne case6MRow_159_bind)
            (Packed53.rangeSplit 161
              (Packed53.rangeOne case6MRow_160_bind)
              (Packed53.rangeOne case6MRow_161_bind))))
        (Packed53.rangeSplit 165
          (Packed53.rangeSplit 163
            (Packed53.rangeOne case6MRow_162_bind)
            (Packed53.rangeSplit 164
              (Packed53.rangeOne case6MRow_163_bind)
              (Packed53.rangeOne case6MRow_164_bind)))
          (Packed53.rangeSplit 166
            (Packed53.rangeOne case6MRow_165_bind)
            (Packed53.rangeSplit 167
              (Packed53.rangeOne case6MRow_166_bind)
              (Packed53.rangeOne case6MRow_167_bind)))))
      (Packed53.rangeSplit 174
        (Packed53.rangeSplit 171
          (Packed53.rangeSplit 169
            (Packed53.rangeOne case6MRow_168_bind)
            (Packed53.rangeSplit 170
              (Packed53.rangeOne case6MRow_169_bind)
              (Packed53.rangeOne case6MRow_170_bind)))
          (Packed53.rangeSplit 172
            (Packed53.rangeOne case6MRow_171_bind)
            (Packed53.rangeSplit 173
              (Packed53.rangeOne case6MRow_172_bind)
              (Packed53.rangeOne case6MRow_173_bind))))
        (Packed53.rangeSplit 177
          (Packed53.rangeSplit 175
            (Packed53.rangeOne case6MRow_174_bind)
            (Packed53.rangeSplit 176
              (Packed53.rangeOne case6MRow_175_bind)
              (Packed53.rangeOne case6MRow_176_bind)))
          (Packed53.rangeSplit 178
            (Packed53.rangeOne case6MRow_177_bind)
            (Packed53.rangeSplit 179
              (Packed53.rangeOne case6MRow_178_bind)
              (Packed53.rangeOne case6MRow_179_bind)))))))

theorem case6Row_ok_c3 (i : ℕ) (h1 : 135 ≤ i) (h2 : i < 180) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_3.getD (i - 135) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 157
    (Packed53.rangeSplit 146
      (Packed53.rangeSplit 140
        (Packed53.rangeSplit 137
          (Packed53.rangeSplit 136
            (Packed53.rangeOne case6Row_135_ok)
            (Packed53.rangeOne case6Row_136_ok))
          (Packed53.rangeSplit 138
            (Packed53.rangeOne case6Row_137_ok)
            (Packed53.rangeSplit 139
              (Packed53.rangeOne case6Row_138_ok)
              (Packed53.rangeOne case6Row_139_ok))))
        (Packed53.rangeSplit 143
          (Packed53.rangeSplit 141
            (Packed53.rangeOne case6Row_140_ok)
            (Packed53.rangeSplit 142
              (Packed53.rangeOne case6Row_141_ok)
              (Packed53.rangeOne case6Row_142_ok)))
          (Packed53.rangeSplit 144
            (Packed53.rangeOne case6Row_143_ok)
            (Packed53.rangeSplit 145
              (Packed53.rangeOne case6Row_144_ok)
              (Packed53.rangeOne case6Row_145_ok)))))
      (Packed53.rangeSplit 151
        (Packed53.rangeSplit 148
          (Packed53.rangeSplit 147
            (Packed53.rangeOne case6Row_146_ok)
            (Packed53.rangeOne case6Row_147_ok))
          (Packed53.rangeSplit 149
            (Packed53.rangeOne case6Row_148_ok)
            (Packed53.rangeSplit 150
              (Packed53.rangeOne case6Row_149_ok)
              (Packed53.rangeOne case6Row_150_ok))))
        (Packed53.rangeSplit 154
          (Packed53.rangeSplit 152
            (Packed53.rangeOne case6Row_151_ok)
            (Packed53.rangeSplit 153
              (Packed53.rangeOne case6Row_152_ok)
              (Packed53.rangeOne case6Row_153_ok)))
          (Packed53.rangeSplit 155
            (Packed53.rangeOne case6Row_154_ok)
            (Packed53.rangeSplit 156
              (Packed53.rangeOne case6Row_155_ok)
              (Packed53.rangeOne case6Row_156_ok))))))
    (Packed53.rangeSplit 168
      (Packed53.rangeSplit 162
        (Packed53.rangeSplit 159
          (Packed53.rangeSplit 158
            (Packed53.rangeOne case6Row_157_ok)
            (Packed53.rangeOne case6Row_158_ok))
          (Packed53.rangeSplit 160
            (Packed53.rangeOne case6Row_159_ok)
            (Packed53.rangeSplit 161
              (Packed53.rangeOne case6Row_160_ok)
              (Packed53.rangeOne case6Row_161_ok))))
        (Packed53.rangeSplit 165
          (Packed53.rangeSplit 163
            (Packed53.rangeOne case6Row_162_ok)
            (Packed53.rangeSplit 164
              (Packed53.rangeOne case6Row_163_ok)
              (Packed53.rangeOne case6Row_164_ok)))
          (Packed53.rangeSplit 166
            (Packed53.rangeOne case6Row_165_ok)
            (Packed53.rangeSplit 167
              (Packed53.rangeOne case6Row_166_ok)
              (Packed53.rangeOne case6Row_167_ok)))))
      (Packed53.rangeSplit 174
        (Packed53.rangeSplit 171
          (Packed53.rangeSplit 169
            (Packed53.rangeOne case6Row_168_ok)
            (Packed53.rangeSplit 170
              (Packed53.rangeOne case6Row_169_ok)
              (Packed53.rangeOne case6Row_170_ok)))
          (Packed53.rangeSplit 172
            (Packed53.rangeOne case6Row_171_ok)
            (Packed53.rangeSplit 173
              (Packed53.rangeOne case6Row_172_ok)
              (Packed53.rangeOne case6Row_173_ok))))
        (Packed53.rangeSplit 177
          (Packed53.rangeSplit 175
            (Packed53.rangeOne case6Row_174_ok)
            (Packed53.rangeSplit 176
              (Packed53.rangeOne case6Row_175_ok)
              (Packed53.rangeOne case6Row_176_ok)))
          (Packed53.rangeSplit 178
            (Packed53.rangeOne case6Row_177_ok)
            (Packed53.rangeSplit 179
              (Packed53.rangeOne case6Row_178_ok)
              (Packed53.rangeOne case6Row_179_ok)))))))

end Conjectures.Erdos.P931
