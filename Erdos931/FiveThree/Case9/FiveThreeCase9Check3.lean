module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_135 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 135 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_135_bind : case9MRow_135 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 135 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_135_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 135 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_135_ok : checkLimbsB 32 4294967296 1009 1919 135 0 (spComb 0 case9MRow_135 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_136 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 136 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_136_bind : case9MRow_136 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 136 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_136_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 136 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_136_ok : checkLimbsB 32 4294967296 1009 1919 136 0 (spComb 0 case9MRow_136 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_137 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 137 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_137_bind : case9MRow_137 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 137 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_137_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 137 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_137_ok : checkLimbsB 32 4294967296 1009 1919 137 0 (spComb 0 case9MRow_137 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_138 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 138 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_138_bind : case9MRow_138 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 138 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_138_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 138 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_138_ok : checkLimbsB 32 4294967296 1009 1919 138 0 (spComb 0 case9MRow_138 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_139 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 139 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_139_bind : case9MRow_139 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 139 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_139_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 139 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_139_ok : checkLimbsB 32 4294967296 1009 1919 139 0 (spComb 0 case9MRow_139 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_140 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 140 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_140_bind : case9MRow_140 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 140 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_140_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 140 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_140_ok : checkLimbsB 32 4294967296 1009 1919 140 0 (spComb 0 case9MRow_140 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_141 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 141 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_141_bind : case9MRow_141 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 141 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_141_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 141 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_141_ok : checkLimbsB 32 4294967296 1009 1919 141 0 (spComb 0 case9MRow_141 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_142 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 142 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_142_bind : case9MRow_142 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 142 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_142_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 142 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_142_ok : checkLimbsB 32 4294967296 1009 1919 142 0 (spComb 0 case9MRow_142 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_143 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 143 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_143_bind : case9MRow_143 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 143 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_143_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 143 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_143_ok : checkLimbsB 32 4294967296 1009 1919 143 0 (spComb 0 case9MRow_143 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_144 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 144 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_144_bind : case9MRow_144 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 144 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_144_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 144 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_144_ok : checkLimbsB 32 4294967296 1009 1919 144 0 (spComb 0 case9MRow_144 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_145 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 145 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_145_bind : case9MRow_145 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 145 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_145_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 145 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_145_ok : checkLimbsB 32 4294967296 1009 1919 145 0 (spComb 0 case9MRow_145 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_146 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 146 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_146_bind : case9MRow_146 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 146 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_146_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 146 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_146_ok : checkLimbsB 32 4294967296 1009 1919 146 0 (spComb 0 case9MRow_146 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_147 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 147 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_147_bind : case9MRow_147 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 147 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_147_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 147 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_147_ok : checkLimbsB 32 4294967296 1009 1919 147 0 (spComb 0 case9MRow_147 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_148 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 148 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_148_bind : case9MRow_148 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 148 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_148_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 148 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_148_ok : checkLimbsB 32 4294967296 1009 1919 148 0 (spComb 0 case9MRow_148 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_149 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 149 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_149_bind : case9MRow_149 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 149 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_149_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 149 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_149_ok : checkLimbsB 32 4294967296 1009 1919 149 0 (spComb 0 case9MRow_149 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_150 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 150 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_150_bind : case9MRow_150 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 150 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_150_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 150 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_150_ok : checkLimbsB 32 4294967296 1009 1919 150 0 (spComb 0 case9MRow_150 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_151 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 151 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_151_bind : case9MRow_151 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 151 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_151_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 151 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_151_ok : checkLimbsB 32 4294967296 1009 1919 151 0 (spComb 0 case9MRow_151 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_152 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 152 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_152_bind : case9MRow_152 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 152 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_152_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 152 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_152_ok : checkLimbsB 32 4294967296 1009 1919 152 0 (spComb 0 case9MRow_152 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_153 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 153 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_153_bind : case9MRow_153 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 153 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_153_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 153 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_153_ok : checkLimbsB 32 4294967296 1009 1919 153 0 (spComb 0 case9MRow_153 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_154 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 154 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_154_bind : case9MRow_154 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 154 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_154_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 154 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_154_ok : checkLimbsB 32 4294967296 1009 1919 154 0 (spComb 0 case9MRow_154 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_155 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 155 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_155_bind : case9MRow_155 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 155 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_155_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 155 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_155_ok : checkLimbsB 32 4294967296 1009 1919 155 0 (spComb 0 case9MRow_155 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_156 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 156 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_156_bind : case9MRow_156 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 156 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_156_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 156 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_156_ok : checkLimbsB 32 4294967296 1009 1919 156 0 (spComb 0 case9MRow_156 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_157 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 157 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_157_bind : case9MRow_157 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 157 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_157_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 157 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_157_ok : checkLimbsB 32 4294967296 1009 1919 157 0 (spComb 0 case9MRow_157 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_158 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 158 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_158_bind : case9MRow_158 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 158 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_158_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 158 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_158_ok : checkLimbsB 32 4294967296 1009 1919 158 0 (spComb 0 case9MRow_158 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_159 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 159 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_159_bind : case9MRow_159 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 159 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_159_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 159 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_159_ok : checkLimbsB 32 4294967296 1009 1919 159 0 (spComb 0 case9MRow_159 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_160 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 160 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_160_bind : case9MRow_160 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 160 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_160_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 160 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_160_ok : checkLimbsB 32 4294967296 1009 1919 160 0 (spComb 0 case9MRow_160 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_161 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 161 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_161_bind : case9MRow_161 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 161 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_161_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 161 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_161_ok : checkLimbsB 32 4294967296 1009 1919 161 0 (spComb 0 case9MRow_161 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_162 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 162 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_162_bind : case9MRow_162 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 162 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_162_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 162 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_162_ok : checkLimbsB 32 4294967296 1009 1919 162 0 (spComb 0 case9MRow_162 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_163 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 163 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_163_bind : case9MRow_163 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 163 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_163_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 163 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_163_ok : checkLimbsB 32 4294967296 1009 1919 163 0 (spComb 0 case9MRow_163 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_164 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 164 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_164_bind : case9MRow_164 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 164 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_164_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 164 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_164_ok : checkLimbsB 32 4294967296 1009 1919 164 0 (spComb 0 case9MRow_164 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_165 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 165 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_165_bind : case9MRow_165 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 165 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_165_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 165 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_165_ok : checkLimbsB 32 4294967296 1009 1919 165 0 (spComb 0 case9MRow_165 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_166 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 166 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_166_bind : case9MRow_166 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 166 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_166_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 166 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_166_ok : checkLimbsB 32 4294967296 1009 1919 166 0 (spComb 0 case9MRow_166 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_167 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 167 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_167_bind : case9MRow_167 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 167 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_167_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 167 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_167_ok : checkLimbsB 32 4294967296 1009 1919 167 0 (spComb 0 case9MRow_167 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_168 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 168 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_168_bind : case9MRow_168 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 168 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_168_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 168 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_168_ok : checkLimbsB 32 4294967296 1009 1919 168 0 (spComb 0 case9MRow_168 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_169 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 169 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_169_bind : case9MRow_169 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 169 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_169_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 169 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_169_ok : checkLimbsB 32 4294967296 1009 1919 169 0 (spComb 0 case9MRow_169 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_170 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 170 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_170_bind : case9MRow_170 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 170 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_170_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 170 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_170_ok : checkLimbsB 32 4294967296 1009 1919 170 0 (spComb 0 case9MRow_170 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_171 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 171 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_171_bind : case9MRow_171 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 171 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_171_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 171 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_171_ok : checkLimbsB 32 4294967296 1009 1919 171 0 (spComb 0 case9MRow_171 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_172 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 172 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_172_bind : case9MRow_172 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 172 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_172_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 172 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_172_ok : checkLimbsB 32 4294967296 1009 1919 172 0 (spComb 0 case9MRow_172 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_173 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 173 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_173_bind : case9MRow_173 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 173 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_173_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 173 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_173_ok : checkLimbsB 32 4294967296 1009 1919 173 0 (spComb 0 case9MRow_173 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_174 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 174 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_174_bind : case9MRow_174 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 174 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_174_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 174 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_174_ok : checkLimbsB 32 4294967296 1009 1919 174 0 (spComb 0 case9MRow_174 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_175 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 175 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_175_bind : case9MRow_175 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 175 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_175_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 175 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_175_ok : checkLimbsB 32 4294967296 1009 1919 175 0 (spComb 0 case9MRow_175 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_176 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 176 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_176_bind : case9MRow_176 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 176 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_176_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 176 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_176_ok : checkLimbsB 32 4294967296 1009 1919 176 0 (spComb 0 case9MRow_176 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_177 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 177 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_177_bind : case9MRow_177 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 177 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_177_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 177 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_177_ok : checkLimbsB 32 4294967296 1009 1919 177 0 (spComb 0 case9MRow_177 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_178 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 178 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_178_bind : case9MRow_178 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 178 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_178_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 178 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_178_ok : checkLimbsB 32 4294967296 1009 1919 178 0 (spComb 0 case9MRow_178 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_179 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 179 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_179_bind : case9MRow_179 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 179 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_179_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 179 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_179_ok : checkLimbsB 32 4294967296 1009 1919 179 0 (spComb 0 case9MRow_179 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
