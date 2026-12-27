module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case8.FiveThreeCase8NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case8MRow_150 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 150 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_150_bind : case8MRow_150 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 150 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_150_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 150 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_150_ok : checkLimbsB 32 4294967296 1009 1286 150 0 (spComb 0 case8MRow_150 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_151 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 151 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_151_bind : case8MRow_151 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 151 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_151_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 151 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_151_ok : checkLimbsB 32 4294967296 1009 1286 151 0 (spComb 0 case8MRow_151 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_152 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 152 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_152_bind : case8MRow_152 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 152 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_152_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 152 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_152_ok : checkLimbsB 32 4294967296 1009 1286 152 0 (spComb 0 case8MRow_152 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_153 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 153 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_153_bind : case8MRow_153 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 153 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_153_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 153 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_153_ok : checkLimbsB 32 4294967296 1009 1286 153 0 (spComb 0 case8MRow_153 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_154 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 154 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_154_bind : case8MRow_154 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 154 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_154_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 154 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_154_ok : checkLimbsB 32 4294967296 1009 1286 154 0 (spComb 0 case8MRow_154 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_155 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 155 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_155_bind : case8MRow_155 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 155 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_155_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 155 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_155_ok : checkLimbsB 32 4294967296 1009 1286 155 0 (spComb 0 case8MRow_155 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_156 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 156 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_156_bind : case8MRow_156 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 156 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_156_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 156 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_156_ok : checkLimbsB 32 4294967296 1009 1286 156 0 (spComb 0 case8MRow_156 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_157 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 157 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_157_bind : case8MRow_157 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 157 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_157_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 157 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_157_ok : checkLimbsB 32 4294967296 1009 1286 157 0 (spComb 0 case8MRow_157 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_158 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 158 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_158_bind : case8MRow_158 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 158 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_158_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 158 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_158_ok : checkLimbsB 32 4294967296 1009 1286 158 0 (spComb 0 case8MRow_158 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_159 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 159 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_159_bind : case8MRow_159 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 159 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_159_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 159 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_159_ok : checkLimbsB 32 4294967296 1009 1286 159 0 (spComb 0 case8MRow_159 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_160 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 160 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_160_bind : case8MRow_160 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 160 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_160_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 160 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_160_ok : checkLimbsB 32 4294967296 1009 1286 160 0 (spComb 0 case8MRow_160 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_161 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 161 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_161_bind : case8MRow_161 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 161 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_161_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 161 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_161_ok : checkLimbsB 32 4294967296 1009 1286 161 0 (spComb 0 case8MRow_161 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_162 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 162 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_162_bind : case8MRow_162 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 162 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_162_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 162 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_162_ok : checkLimbsB 32 4294967296 1009 1286 162 0 (spComb 0 case8MRow_162 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_163 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 163 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_163_bind : case8MRow_163 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 163 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_163_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 163 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_163_ok : checkLimbsB 32 4294967296 1009 1286 163 0 (spComb 0 case8MRow_163 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_164 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 164 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_164_bind : case8MRow_164 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 164 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_164_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 164 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_164_ok : checkLimbsB 32 4294967296 1009 1286 164 0 (spComb 0 case8MRow_164 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_165 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 165 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_165_bind : case8MRow_165 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 165 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_165_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 165 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_165_ok : checkLimbsB 32 4294967296 1009 1286 165 0 (spComb 0 case8MRow_165 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_166 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 166 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_166_bind : case8MRow_166 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 166 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_166_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 166 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_166_ok : checkLimbsB 32 4294967296 1009 1286 166 0 (spComb 0 case8MRow_166 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_167 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 167 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_167_bind : case8MRow_167 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 167 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_167_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 167 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_167_ok : checkLimbsB 32 4294967296 1009 1286 167 0 (spComb 0 case8MRow_167 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_168 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 168 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_168_bind : case8MRow_168 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 168 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_168_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 168 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_168_ok : checkLimbsB 32 4294967296 1009 1286 168 0 (spComb 0 case8MRow_168 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_169 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 169 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_169_bind : case8MRow_169 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 169 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_169_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 169 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_169_ok : checkLimbsB 32 4294967296 1009 1286 169 0 (spComb 0 case8MRow_169 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_170 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 170 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_170_bind : case8MRow_170 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 170 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_170_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 170 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_170_ok : checkLimbsB 32 4294967296 1009 1286 170 0 (spComb 0 case8MRow_170 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_171 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 171 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_171_bind : case8MRow_171 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 171 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_171_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 171 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_171_ok : checkLimbsB 32 4294967296 1009 1286 171 0 (spComb 0 case8MRow_171 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_172 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 172 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_172_bind : case8MRow_172 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 172 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_172_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 172 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_172_ok : checkLimbsB 32 4294967296 1009 1286 172 0 (spComb 0 case8MRow_172 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_173 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 173 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_173_bind : case8MRow_173 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 173 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_173_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 173 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_173_ok : checkLimbsB 32 4294967296 1009 1286 173 0 (spComb 0 case8MRow_173 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_174 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 174 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_174_bind : case8MRow_174 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 174 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_174_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 174 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_174_ok : checkLimbsB 32 4294967296 1009 1286 174 0 (spComb 0 case8MRow_174 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_175 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 175 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_175_bind : case8MRow_175 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 175 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_175_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 175 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_175_ok : checkLimbsB 32 4294967296 1009 1286 175 0 (spComb 0 case8MRow_175 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_176 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 176 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_176_bind : case8MRow_176 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 176 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_176_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 176 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_176_ok : checkLimbsB 32 4294967296 1009 1286 176 0 (spComb 0 case8MRow_176 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_177 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 177 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_177_bind : case8MRow_177 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 177 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_177_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 177 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_177_ok : checkLimbsB 32 4294967296 1009 1286 177 0 (spComb 0 case8MRow_177 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_178 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 178 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_178_bind : case8MRow_178 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 178 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_178_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 178 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_178_ok : checkLimbsB 32 4294967296 1009 1286 178 0 (spComb 0 case8MRow_178 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_179 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 179 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_179_bind : case8MRow_179 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 179 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_179_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 179 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_179_ok : checkLimbsB 32 4294967296 1009 1286 179 0 (spComb 0 case8MRow_179 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_180 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 180 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_180_bind : case8MRow_180 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 180 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_180_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 180 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_180_ok : checkLimbsB 32 4294967296 1009 1286 180 0 (spComb 0 case8MRow_180 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_181 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 181 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_181_bind : case8MRow_181 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 181 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_181_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 181 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_181_ok : checkLimbsB 32 4294967296 1009 1286 181 0 (spComb 0 case8MRow_181 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_182 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 182 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_182_bind : case8MRow_182 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 182 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_182_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 182 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_182_ok : checkLimbsB 32 4294967296 1009 1286 182 0 (spComb 0 case8MRow_182 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_183 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 183 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_183_bind : case8MRow_183 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 183 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_183_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 183 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_183_ok : checkLimbsB 32 4294967296 1009 1286 183 0 (spComb 0 case8MRow_183 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_184 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 184 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_184_bind : case8MRow_184 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 184 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_184_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 184 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_184_ok : checkLimbsB 32 4294967296 1009 1286 184 0 (spComb 0 case8MRow_184 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_185 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 185 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_185_bind : case8MRow_185 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 185 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_185_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 185 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_185_ok : checkLimbsB 32 4294967296 1009 1286 185 0 (spComb 0 case8MRow_185 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_186 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 186 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_186_bind : case8MRow_186 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 186 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_186_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 186 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_186_ok : checkLimbsB 32 4294967296 1009 1286 186 0 (spComb 0 case8MRow_186 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_187 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 187 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_187_bind : case8MRow_187 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 187 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_187_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 187 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_187_ok : checkLimbsB 32 4294967296 1009 1286 187 0 (spComb 0 case8MRow_187 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_188 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 188 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_188_bind : case8MRow_188 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 188 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_188_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 188 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_188_ok : checkLimbsB 32 4294967296 1009 1286 188 0 (spComb 0 case8MRow_188 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_189 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 189 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_189_bind : case8MRow_189 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 189 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_189_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 189 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_189_ok : checkLimbsB 32 4294967296 1009 1286 189 0 (spComb 0 case8MRow_189 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_190 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 190 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_190_bind : case8MRow_190 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 190 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_190_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 190 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_190_ok : checkLimbsB 32 4294967296 1009 1286 190 0 (spComb 0 case8MRow_190 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_191 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 191 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_191_bind : case8MRow_191 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 191 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_191_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 191 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_191_ok : checkLimbsB 32 4294967296 1009 1286 191 0 (spComb 0 case8MRow_191 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_192 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 192 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_192_bind : case8MRow_192 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 192 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_192_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 192 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_192_ok : checkLimbsB 32 4294967296 1009 1286 192 0 (spComb 0 case8MRow_192 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_193 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 193 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_193_bind : case8MRow_193 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 193 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_193_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 193 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_193_ok : checkLimbsB 32 4294967296 1009 1286 193 0 (spComb 0 case8MRow_193 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_194 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 194 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_194_bind : case8MRow_194 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 194 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_194_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 194 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_194_ok : checkLimbsB 32 4294967296 1009 1286 194 0 (spComb 0 case8MRow_194 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_195 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 195 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_195_bind : case8MRow_195 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 195 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_195_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 195 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_195_ok : checkLimbsB 32 4294967296 1009 1286 195 0 (spComb 0 case8MRow_195 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_196 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 196 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_196_bind : case8MRow_196 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 196 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_196_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 196 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_196_ok : checkLimbsB 32 4294967296 1009 1286 196 0 (spComb 0 case8MRow_196 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_197 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 197 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_197_bind : case8MRow_197 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 197 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_197_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 197 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_197_ok : checkLimbsB 32 4294967296 1009 1286 197 0 (spComb 0 case8MRow_197 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_198 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 198 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_198_bind : case8MRow_198 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 198 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_198_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 198 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_198_ok : checkLimbsB 32 4294967296 1009 1286 198 0 (spComb 0 case8MRow_198 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_199 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 199 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_199_bind : case8MRow_199 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 199 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_199_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 199 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_199_ok : checkLimbsB 32 4294967296 1009 1286 199 0 (spComb 0 case8MRow_199 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRows_3 : List (List ℕ) := [
  case8MRow_150, case8MRow_151, case8MRow_152, case8MRow_153, case8MRow_154, case8MRow_155, case8MRow_156, case8MRow_157,
  case8MRow_158, case8MRow_159, case8MRow_160, case8MRow_161, case8MRow_162, case8MRow_163, case8MRow_164, case8MRow_165,
  case8MRow_166, case8MRow_167, case8MRow_168, case8MRow_169, case8MRow_170, case8MRow_171, case8MRow_172, case8MRow_173,
  case8MRow_174, case8MRow_175, case8MRow_176, case8MRow_177, case8MRow_178, case8MRow_179, case8MRow_180, case8MRow_181,
  case8MRow_182, case8MRow_183, case8MRow_184, case8MRow_185, case8MRow_186, case8MRow_187, case8MRow_188, case8MRow_189,
  case8MRow_190, case8MRow_191, case8MRow_192, case8MRow_193, case8MRow_194, case8MRow_195, case8MRow_196, case8MRow_197,
  case8MRow_198, case8MRow_199
]
theorem case8MRows_3_len : case8MRows_3.length = 50 := by simp only [case8MRows_3, List.length_cons, List.length_nil]

theorem case8NBound_c3 (i : ℕ) (h1 : 150 ≤ i) (h2 : i < 200) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 175
    (Packed53.rangeSplit 162
      (Packed53.rangeSplit 156
        (Packed53.rangeSplit 153
          (Packed53.rangeSplit 151
            (Packed53.rangeOne case8NBound_150_ok)
            (Packed53.rangeSplit 152
              (Packed53.rangeOne case8NBound_151_ok)
              (Packed53.rangeOne case8NBound_152_ok)))
          (Packed53.rangeSplit 154
            (Packed53.rangeOne case8NBound_153_ok)
            (Packed53.rangeSplit 155
              (Packed53.rangeOne case8NBound_154_ok)
              (Packed53.rangeOne case8NBound_155_ok))))
        (Packed53.rangeSplit 159
          (Packed53.rangeSplit 157
            (Packed53.rangeOne case8NBound_156_ok)
            (Packed53.rangeSplit 158
              (Packed53.rangeOne case8NBound_157_ok)
              (Packed53.rangeOne case8NBound_158_ok)))
          (Packed53.rangeSplit 160
            (Packed53.rangeOne case8NBound_159_ok)
            (Packed53.rangeSplit 161
              (Packed53.rangeOne case8NBound_160_ok)
              (Packed53.rangeOne case8NBound_161_ok)))))
      (Packed53.rangeSplit 168
        (Packed53.rangeSplit 165
          (Packed53.rangeSplit 163
            (Packed53.rangeOne case8NBound_162_ok)
            (Packed53.rangeSplit 164
              (Packed53.rangeOne case8NBound_163_ok)
              (Packed53.rangeOne case8NBound_164_ok)))
          (Packed53.rangeSplit 166
            (Packed53.rangeOne case8NBound_165_ok)
            (Packed53.rangeSplit 167
              (Packed53.rangeOne case8NBound_166_ok)
              (Packed53.rangeOne case8NBound_167_ok))))
        (Packed53.rangeSplit 171
          (Packed53.rangeSplit 169
            (Packed53.rangeOne case8NBound_168_ok)
            (Packed53.rangeSplit 170
              (Packed53.rangeOne case8NBound_169_ok)
              (Packed53.rangeOne case8NBound_170_ok)))
          (Packed53.rangeSplit 173
            (Packed53.rangeSplit 172
              (Packed53.rangeOne case8NBound_171_ok)
              (Packed53.rangeOne case8NBound_172_ok))
            (Packed53.rangeSplit 174
              (Packed53.rangeOne case8NBound_173_ok)
              (Packed53.rangeOne case8NBound_174_ok))))))
    (Packed53.rangeSplit 187
      (Packed53.rangeSplit 181
        (Packed53.rangeSplit 178
          (Packed53.rangeSplit 176
            (Packed53.rangeOne case8NBound_175_ok)
            (Packed53.rangeSplit 177
              (Packed53.rangeOne case8NBound_176_ok)
              (Packed53.rangeOne case8NBound_177_ok)))
          (Packed53.rangeSplit 179
            (Packed53.rangeOne case8NBound_178_ok)
            (Packed53.rangeSplit 180
              (Packed53.rangeOne case8NBound_179_ok)
              (Packed53.rangeOne case8NBound_180_ok))))
        (Packed53.rangeSplit 184
          (Packed53.rangeSplit 182
            (Packed53.rangeOne case8NBound_181_ok)
            (Packed53.rangeSplit 183
              (Packed53.rangeOne case8NBound_182_ok)
              (Packed53.rangeOne case8NBound_183_ok)))
          (Packed53.rangeSplit 185
            (Packed53.rangeOne case8NBound_184_ok)
            (Packed53.rangeSplit 186
              (Packed53.rangeOne case8NBound_185_ok)
              (Packed53.rangeOne case8NBound_186_ok)))))
      (Packed53.rangeSplit 193
        (Packed53.rangeSplit 190
          (Packed53.rangeSplit 188
            (Packed53.rangeOne case8NBound_187_ok)
            (Packed53.rangeSplit 189
              (Packed53.rangeOne case8NBound_188_ok)
              (Packed53.rangeOne case8NBound_189_ok)))
          (Packed53.rangeSplit 191
            (Packed53.rangeOne case8NBound_190_ok)
            (Packed53.rangeSplit 192
              (Packed53.rangeOne case8NBound_191_ok)
              (Packed53.rangeOne case8NBound_192_ok))))
        (Packed53.rangeSplit 196
          (Packed53.rangeSplit 194
            (Packed53.rangeOne case8NBound_193_ok)
            (Packed53.rangeSplit 195
              (Packed53.rangeOne case8NBound_194_ok)
              (Packed53.rangeOne case8NBound_195_ok)))
          (Packed53.rangeSplit 198
            (Packed53.rangeSplit 197
              (Packed53.rangeOne case8NBound_196_ok)
              (Packed53.rangeOne case8NBound_197_ok))
            (Packed53.rangeSplit 199
              (Packed53.rangeOne case8NBound_198_ok)
              (Packed53.rangeOne case8NBound_199_ok)))))))

theorem case8MRow_bind_c3 (i : ℕ) (h1 : 150 ≤ i) (h2 : i < 200) :
    case8MRows_3.getD (i - 150) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 175
    (Packed53.rangeSplit 162
      (Packed53.rangeSplit 156
        (Packed53.rangeSplit 153
          (Packed53.rangeSplit 151
            (Packed53.rangeOne case8MRow_150_bind)
            (Packed53.rangeSplit 152
              (Packed53.rangeOne case8MRow_151_bind)
              (Packed53.rangeOne case8MRow_152_bind)))
          (Packed53.rangeSplit 154
            (Packed53.rangeOne case8MRow_153_bind)
            (Packed53.rangeSplit 155
              (Packed53.rangeOne case8MRow_154_bind)
              (Packed53.rangeOne case8MRow_155_bind))))
        (Packed53.rangeSplit 159
          (Packed53.rangeSplit 157
            (Packed53.rangeOne case8MRow_156_bind)
            (Packed53.rangeSplit 158
              (Packed53.rangeOne case8MRow_157_bind)
              (Packed53.rangeOne case8MRow_158_bind)))
          (Packed53.rangeSplit 160
            (Packed53.rangeOne case8MRow_159_bind)
            (Packed53.rangeSplit 161
              (Packed53.rangeOne case8MRow_160_bind)
              (Packed53.rangeOne case8MRow_161_bind)))))
      (Packed53.rangeSplit 168
        (Packed53.rangeSplit 165
          (Packed53.rangeSplit 163
            (Packed53.rangeOne case8MRow_162_bind)
            (Packed53.rangeSplit 164
              (Packed53.rangeOne case8MRow_163_bind)
              (Packed53.rangeOne case8MRow_164_bind)))
          (Packed53.rangeSplit 166
            (Packed53.rangeOne case8MRow_165_bind)
            (Packed53.rangeSplit 167
              (Packed53.rangeOne case8MRow_166_bind)
              (Packed53.rangeOne case8MRow_167_bind))))
        (Packed53.rangeSplit 171
          (Packed53.rangeSplit 169
            (Packed53.rangeOne case8MRow_168_bind)
            (Packed53.rangeSplit 170
              (Packed53.rangeOne case8MRow_169_bind)
              (Packed53.rangeOne case8MRow_170_bind)))
          (Packed53.rangeSplit 173
            (Packed53.rangeSplit 172
              (Packed53.rangeOne case8MRow_171_bind)
              (Packed53.rangeOne case8MRow_172_bind))
            (Packed53.rangeSplit 174
              (Packed53.rangeOne case8MRow_173_bind)
              (Packed53.rangeOne case8MRow_174_bind))))))
    (Packed53.rangeSplit 187
      (Packed53.rangeSplit 181
        (Packed53.rangeSplit 178
          (Packed53.rangeSplit 176
            (Packed53.rangeOne case8MRow_175_bind)
            (Packed53.rangeSplit 177
              (Packed53.rangeOne case8MRow_176_bind)
              (Packed53.rangeOne case8MRow_177_bind)))
          (Packed53.rangeSplit 179
            (Packed53.rangeOne case8MRow_178_bind)
            (Packed53.rangeSplit 180
              (Packed53.rangeOne case8MRow_179_bind)
              (Packed53.rangeOne case8MRow_180_bind))))
        (Packed53.rangeSplit 184
          (Packed53.rangeSplit 182
            (Packed53.rangeOne case8MRow_181_bind)
            (Packed53.rangeSplit 183
              (Packed53.rangeOne case8MRow_182_bind)
              (Packed53.rangeOne case8MRow_183_bind)))
          (Packed53.rangeSplit 185
            (Packed53.rangeOne case8MRow_184_bind)
            (Packed53.rangeSplit 186
              (Packed53.rangeOne case8MRow_185_bind)
              (Packed53.rangeOne case8MRow_186_bind)))))
      (Packed53.rangeSplit 193
        (Packed53.rangeSplit 190
          (Packed53.rangeSplit 188
            (Packed53.rangeOne case8MRow_187_bind)
            (Packed53.rangeSplit 189
              (Packed53.rangeOne case8MRow_188_bind)
              (Packed53.rangeOne case8MRow_189_bind)))
          (Packed53.rangeSplit 191
            (Packed53.rangeOne case8MRow_190_bind)
            (Packed53.rangeSplit 192
              (Packed53.rangeOne case8MRow_191_bind)
              (Packed53.rangeOne case8MRow_192_bind))))
        (Packed53.rangeSplit 196
          (Packed53.rangeSplit 194
            (Packed53.rangeOne case8MRow_193_bind)
            (Packed53.rangeSplit 195
              (Packed53.rangeOne case8MRow_194_bind)
              (Packed53.rangeOne case8MRow_195_bind)))
          (Packed53.rangeSplit 198
            (Packed53.rangeSplit 197
              (Packed53.rangeOne case8MRow_196_bind)
              (Packed53.rangeOne case8MRow_197_bind))
            (Packed53.rangeSplit 199
              (Packed53.rangeOne case8MRow_198_bind)
              (Packed53.rangeOne case8MRow_199_bind)))))))

theorem case8Row_ok_c3 (i : ℕ) (h1 : 150 ≤ i) (h2 : i < 200) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MRows_3.getD (i - 150) []) case8NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 175
    (Packed53.rangeSplit 162
      (Packed53.rangeSplit 156
        (Packed53.rangeSplit 153
          (Packed53.rangeSplit 151
            (Packed53.rangeOne case8Row_150_ok)
            (Packed53.rangeSplit 152
              (Packed53.rangeOne case8Row_151_ok)
              (Packed53.rangeOne case8Row_152_ok)))
          (Packed53.rangeSplit 154
            (Packed53.rangeOne case8Row_153_ok)
            (Packed53.rangeSplit 155
              (Packed53.rangeOne case8Row_154_ok)
              (Packed53.rangeOne case8Row_155_ok))))
        (Packed53.rangeSplit 159
          (Packed53.rangeSplit 157
            (Packed53.rangeOne case8Row_156_ok)
            (Packed53.rangeSplit 158
              (Packed53.rangeOne case8Row_157_ok)
              (Packed53.rangeOne case8Row_158_ok)))
          (Packed53.rangeSplit 160
            (Packed53.rangeOne case8Row_159_ok)
            (Packed53.rangeSplit 161
              (Packed53.rangeOne case8Row_160_ok)
              (Packed53.rangeOne case8Row_161_ok)))))
      (Packed53.rangeSplit 168
        (Packed53.rangeSplit 165
          (Packed53.rangeSplit 163
            (Packed53.rangeOne case8Row_162_ok)
            (Packed53.rangeSplit 164
              (Packed53.rangeOne case8Row_163_ok)
              (Packed53.rangeOne case8Row_164_ok)))
          (Packed53.rangeSplit 166
            (Packed53.rangeOne case8Row_165_ok)
            (Packed53.rangeSplit 167
              (Packed53.rangeOne case8Row_166_ok)
              (Packed53.rangeOne case8Row_167_ok))))
        (Packed53.rangeSplit 171
          (Packed53.rangeSplit 169
            (Packed53.rangeOne case8Row_168_ok)
            (Packed53.rangeSplit 170
              (Packed53.rangeOne case8Row_169_ok)
              (Packed53.rangeOne case8Row_170_ok)))
          (Packed53.rangeSplit 173
            (Packed53.rangeSplit 172
              (Packed53.rangeOne case8Row_171_ok)
              (Packed53.rangeOne case8Row_172_ok))
            (Packed53.rangeSplit 174
              (Packed53.rangeOne case8Row_173_ok)
              (Packed53.rangeOne case8Row_174_ok))))))
    (Packed53.rangeSplit 187
      (Packed53.rangeSplit 181
        (Packed53.rangeSplit 178
          (Packed53.rangeSplit 176
            (Packed53.rangeOne case8Row_175_ok)
            (Packed53.rangeSplit 177
              (Packed53.rangeOne case8Row_176_ok)
              (Packed53.rangeOne case8Row_177_ok)))
          (Packed53.rangeSplit 179
            (Packed53.rangeOne case8Row_178_ok)
            (Packed53.rangeSplit 180
              (Packed53.rangeOne case8Row_179_ok)
              (Packed53.rangeOne case8Row_180_ok))))
        (Packed53.rangeSplit 184
          (Packed53.rangeSplit 182
            (Packed53.rangeOne case8Row_181_ok)
            (Packed53.rangeSplit 183
              (Packed53.rangeOne case8Row_182_ok)
              (Packed53.rangeOne case8Row_183_ok)))
          (Packed53.rangeSplit 185
            (Packed53.rangeOne case8Row_184_ok)
            (Packed53.rangeSplit 186
              (Packed53.rangeOne case8Row_185_ok)
              (Packed53.rangeOne case8Row_186_ok)))))
      (Packed53.rangeSplit 193
        (Packed53.rangeSplit 190
          (Packed53.rangeSplit 188
            (Packed53.rangeOne case8Row_187_ok)
            (Packed53.rangeSplit 189
              (Packed53.rangeOne case8Row_188_ok)
              (Packed53.rangeOne case8Row_189_ok)))
          (Packed53.rangeSplit 191
            (Packed53.rangeOne case8Row_190_ok)
            (Packed53.rangeSplit 192
              (Packed53.rangeOne case8Row_191_ok)
              (Packed53.rangeOne case8Row_192_ok))))
        (Packed53.rangeSplit 196
          (Packed53.rangeSplit 194
            (Packed53.rangeOne case8Row_193_ok)
            (Packed53.rangeSplit 195
              (Packed53.rangeOne case8Row_194_ok)
              (Packed53.rangeOne case8Row_195_ok)))
          (Packed53.rangeSplit 198
            (Packed53.rangeSplit 197
              (Packed53.rangeOne case8Row_196_ok)
              (Packed53.rangeOne case8Row_197_ok))
            (Packed53.rangeSplit 199
              (Packed53.rangeOne case8Row_198_ok)
              (Packed53.rangeOne case8Row_199_ok)))))))

end Conjectures.Erdos.P931
