module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case5.FiveThreeCase5NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case5MRow_150 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 150 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_150_bind : case5MRow_150 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 150 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_150_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 150 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_150_ok : checkLimbsB 32 4294967296 1009 1397 150 0 (spComb 0 case5MRow_150 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_151 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 151 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_151_bind : case5MRow_151 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 151 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_151_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 151 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_151_ok : checkLimbsB 32 4294967296 1009 1397 151 0 (spComb 0 case5MRow_151 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_152 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 152 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_152_bind : case5MRow_152 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 152 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_152_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 152 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_152_ok : checkLimbsB 32 4294967296 1009 1397 152 0 (spComb 0 case5MRow_152 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_153 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 153 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_153_bind : case5MRow_153 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 153 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_153_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 153 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_153_ok : checkLimbsB 32 4294967296 1009 1397 153 0 (spComb 0 case5MRow_153 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_154 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 154 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_154_bind : case5MRow_154 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 154 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_154_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 154 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_154_ok : checkLimbsB 32 4294967296 1009 1397 154 0 (spComb 0 case5MRow_154 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_155 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 155 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_155_bind : case5MRow_155 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 155 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_155_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 155 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_155_ok : checkLimbsB 32 4294967296 1009 1397 155 0 (spComb 0 case5MRow_155 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_156 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 156 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_156_bind : case5MRow_156 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 156 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_156_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 156 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_156_ok : checkLimbsB 32 4294967296 1009 1397 156 0 (spComb 0 case5MRow_156 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_157 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 157 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_157_bind : case5MRow_157 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 157 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_157_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 157 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_157_ok : checkLimbsB 32 4294967296 1009 1397 157 0 (spComb 0 case5MRow_157 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_158 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 158 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_158_bind : case5MRow_158 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 158 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_158_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 158 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_158_ok : checkLimbsB 32 4294967296 1009 1397 158 0 (spComb 0 case5MRow_158 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_159 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 159 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_159_bind : case5MRow_159 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 159 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_159_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 159 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_159_ok : checkLimbsB 32 4294967296 1009 1397 159 0 (spComb 0 case5MRow_159 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_160 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 160 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_160_bind : case5MRow_160 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 160 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_160_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 160 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_160_ok : checkLimbsB 32 4294967296 1009 1397 160 0 (spComb 0 case5MRow_160 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_161 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 161 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_161_bind : case5MRow_161 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 161 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_161_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 161 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_161_ok : checkLimbsB 32 4294967296 1009 1397 161 0 (spComb 0 case5MRow_161 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_162 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 162 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_162_bind : case5MRow_162 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 162 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_162_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 162 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_162_ok : checkLimbsB 32 4294967296 1009 1397 162 0 (spComb 0 case5MRow_162 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_163 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 163 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_163_bind : case5MRow_163 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 163 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_163_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 163 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_163_ok : checkLimbsB 32 4294967296 1009 1397 163 0 (spComb 0 case5MRow_163 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_164 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 164 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_164_bind : case5MRow_164 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 164 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_164_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 164 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_164_ok : checkLimbsB 32 4294967296 1009 1397 164 0 (spComb 0 case5MRow_164 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_165 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 165 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_165_bind : case5MRow_165 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 165 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_165_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 165 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_165_ok : checkLimbsB 32 4294967296 1009 1397 165 0 (spComb 0 case5MRow_165 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_166 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 166 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_166_bind : case5MRow_166 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 166 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_166_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 166 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_166_ok : checkLimbsB 32 4294967296 1009 1397 166 0 (spComb 0 case5MRow_166 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_167 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 167 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_167_bind : case5MRow_167 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 167 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_167_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 167 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_167_ok : checkLimbsB 32 4294967296 1009 1397 167 0 (spComb 0 case5MRow_167 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_168 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 168 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_168_bind : case5MRow_168 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 168 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_168_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 168 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_168_ok : checkLimbsB 32 4294967296 1009 1397 168 0 (spComb 0 case5MRow_168 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_169 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 169 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_169_bind : case5MRow_169 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 169 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_169_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 169 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_169_ok : checkLimbsB 32 4294967296 1009 1397 169 0 (spComb 0 case5MRow_169 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_170 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 170 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_170_bind : case5MRow_170 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 170 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_170_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 170 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_170_ok : checkLimbsB 32 4294967296 1009 1397 170 0 (spComb 0 case5MRow_170 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_171 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 171 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_171_bind : case5MRow_171 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 171 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_171_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 171 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_171_ok : checkLimbsB 32 4294967296 1009 1397 171 0 (spComb 0 case5MRow_171 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_172 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 172 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_172_bind : case5MRow_172 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 172 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_172_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 172 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_172_ok : checkLimbsB 32 4294967296 1009 1397 172 0 (spComb 0 case5MRow_172 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_173 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 173 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_173_bind : case5MRow_173 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 173 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_173_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 173 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_173_ok : checkLimbsB 32 4294967296 1009 1397 173 0 (spComb 0 case5MRow_173 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_174 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 174 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_174_bind : case5MRow_174 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 174 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_174_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 174 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_174_ok : checkLimbsB 32 4294967296 1009 1397 174 0 (spComb 0 case5MRow_174 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_175 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 175 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_175_bind : case5MRow_175 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 175 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_175_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 175 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_175_ok : checkLimbsB 32 4294967296 1009 1397 175 0 (spComb 0 case5MRow_175 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_176 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 176 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_176_bind : case5MRow_176 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 176 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_176_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 176 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_176_ok : checkLimbsB 32 4294967296 1009 1397 176 0 (spComb 0 case5MRow_176 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_177 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 177 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_177_bind : case5MRow_177 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 177 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_177_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 177 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_177_ok : checkLimbsB 32 4294967296 1009 1397 177 0 (spComb 0 case5MRow_177 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_178 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 178 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_178_bind : case5MRow_178 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 178 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_178_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 178 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_178_ok : checkLimbsB 32 4294967296 1009 1397 178 0 (spComb 0 case5MRow_178 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_179 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 179 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_179_bind : case5MRow_179 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 179 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_179_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 179 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_179_ok : checkLimbsB 32 4294967296 1009 1397 179 0 (spComb 0 case5MRow_179 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_180 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 180 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_180_bind : case5MRow_180 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 180 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_180_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 180 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_180_ok : checkLimbsB 32 4294967296 1009 1397 180 0 (spComb 0 case5MRow_180 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_181 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 181 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_181_bind : case5MRow_181 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 181 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_181_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 181 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_181_ok : checkLimbsB 32 4294967296 1009 1397 181 0 (spComb 0 case5MRow_181 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_182 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 182 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_182_bind : case5MRow_182 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 182 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_182_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 182 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_182_ok : checkLimbsB 32 4294967296 1009 1397 182 0 (spComb 0 case5MRow_182 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_183 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 183 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_183_bind : case5MRow_183 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 183 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_183_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 183 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_183_ok : checkLimbsB 32 4294967296 1009 1397 183 0 (spComb 0 case5MRow_183 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_184 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 184 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_184_bind : case5MRow_184 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 184 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_184_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 184 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_184_ok : checkLimbsB 32 4294967296 1009 1397 184 0 (spComb 0 case5MRow_184 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_185 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 185 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_185_bind : case5MRow_185 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 185 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_185_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 185 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_185_ok : checkLimbsB 32 4294967296 1009 1397 185 0 (spComb 0 case5MRow_185 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_186 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 186 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_186_bind : case5MRow_186 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 186 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_186_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 186 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_186_ok : checkLimbsB 32 4294967296 1009 1397 186 0 (spComb 0 case5MRow_186 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_187 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 187 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_187_bind : case5MRow_187 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 187 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_187_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 187 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_187_ok : checkLimbsB 32 4294967296 1009 1397 187 0 (spComb 0 case5MRow_187 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_188 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 188 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_188_bind : case5MRow_188 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 188 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_188_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 188 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_188_ok : checkLimbsB 32 4294967296 1009 1397 188 0 (spComb 0 case5MRow_188 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_189 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 189 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_189_bind : case5MRow_189 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 189 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_189_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 189 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_189_ok : checkLimbsB 32 4294967296 1009 1397 189 0 (spComb 0 case5MRow_189 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_190 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 190 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_190_bind : case5MRow_190 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 190 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_190_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 190 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_190_ok : checkLimbsB 32 4294967296 1009 1397 190 0 (spComb 0 case5MRow_190 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_191 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 191 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_191_bind : case5MRow_191 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 191 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_191_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 191 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_191_ok : checkLimbsB 32 4294967296 1009 1397 191 0 (spComb 0 case5MRow_191 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_192 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 192 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_192_bind : case5MRow_192 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 192 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_192_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 192 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_192_ok : checkLimbsB 32 4294967296 1009 1397 192 0 (spComb 0 case5MRow_192 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_193 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 193 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_193_bind : case5MRow_193 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 193 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_193_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 193 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_193_ok : checkLimbsB 32 4294967296 1009 1397 193 0 (spComb 0 case5MRow_193 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_194 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 194 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_194_bind : case5MRow_194 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 194 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_194_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 194 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_194_ok : checkLimbsB 32 4294967296 1009 1397 194 0 (spComb 0 case5MRow_194 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_195 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 195 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_195_bind : case5MRow_195 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 195 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_195_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 195 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_195_ok : checkLimbsB 32 4294967296 1009 1397 195 0 (spComb 0 case5MRow_195 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_196 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 196 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_196_bind : case5MRow_196 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 196 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_196_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 196 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_196_ok : checkLimbsB 32 4294967296 1009 1397 196 0 (spComb 0 case5MRow_196 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_197 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 197 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_197_bind : case5MRow_197 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 197 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_197_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 197 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_197_ok : checkLimbsB 32 4294967296 1009 1397 197 0 (spComb 0 case5MRow_197 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_198 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 198 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_198_bind : case5MRow_198 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 198 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_198_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 198 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_198_ok : checkLimbsB 32 4294967296 1009 1397 198 0 (spComb 0 case5MRow_198 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_199 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 199 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_199_bind : case5MRow_199 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 199 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_199_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 199 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_199_ok : checkLimbsB 32 4294967296 1009 1397 199 0 (spComb 0 case5MRow_199 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRows_3 : List (List ℕ) := [
  case5MRow_150, case5MRow_151, case5MRow_152, case5MRow_153, case5MRow_154, case5MRow_155, case5MRow_156, case5MRow_157,
  case5MRow_158, case5MRow_159, case5MRow_160, case5MRow_161, case5MRow_162, case5MRow_163, case5MRow_164, case5MRow_165,
  case5MRow_166, case5MRow_167, case5MRow_168, case5MRow_169, case5MRow_170, case5MRow_171, case5MRow_172, case5MRow_173,
  case5MRow_174, case5MRow_175, case5MRow_176, case5MRow_177, case5MRow_178, case5MRow_179, case5MRow_180, case5MRow_181,
  case5MRow_182, case5MRow_183, case5MRow_184, case5MRow_185, case5MRow_186, case5MRow_187, case5MRow_188, case5MRow_189,
  case5MRow_190, case5MRow_191, case5MRow_192, case5MRow_193, case5MRow_194, case5MRow_195, case5MRow_196, case5MRow_197,
  case5MRow_198, case5MRow_199
]
theorem case5MRows_3_len : case5MRows_3.length = 50 := by simp only [case5MRows_3, List.length_cons, List.length_nil]

theorem case5NBound_c3 (i : ℕ) (h1 : 150 ≤ i) (h2 : i < 200) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 175
    (Packed53.rangeSplit 162
      (Packed53.rangeSplit 156
        (Packed53.rangeSplit 153
          (Packed53.rangeSplit 151
            (Packed53.rangeOne case5NBound_150_ok)
            (Packed53.rangeSplit 152
              (Packed53.rangeOne case5NBound_151_ok)
              (Packed53.rangeOne case5NBound_152_ok)))
          (Packed53.rangeSplit 154
            (Packed53.rangeOne case5NBound_153_ok)
            (Packed53.rangeSplit 155
              (Packed53.rangeOne case5NBound_154_ok)
              (Packed53.rangeOne case5NBound_155_ok))))
        (Packed53.rangeSplit 159
          (Packed53.rangeSplit 157
            (Packed53.rangeOne case5NBound_156_ok)
            (Packed53.rangeSplit 158
              (Packed53.rangeOne case5NBound_157_ok)
              (Packed53.rangeOne case5NBound_158_ok)))
          (Packed53.rangeSplit 160
            (Packed53.rangeOne case5NBound_159_ok)
            (Packed53.rangeSplit 161
              (Packed53.rangeOne case5NBound_160_ok)
              (Packed53.rangeOne case5NBound_161_ok)))))
      (Packed53.rangeSplit 168
        (Packed53.rangeSplit 165
          (Packed53.rangeSplit 163
            (Packed53.rangeOne case5NBound_162_ok)
            (Packed53.rangeSplit 164
              (Packed53.rangeOne case5NBound_163_ok)
              (Packed53.rangeOne case5NBound_164_ok)))
          (Packed53.rangeSplit 166
            (Packed53.rangeOne case5NBound_165_ok)
            (Packed53.rangeSplit 167
              (Packed53.rangeOne case5NBound_166_ok)
              (Packed53.rangeOne case5NBound_167_ok))))
        (Packed53.rangeSplit 171
          (Packed53.rangeSplit 169
            (Packed53.rangeOne case5NBound_168_ok)
            (Packed53.rangeSplit 170
              (Packed53.rangeOne case5NBound_169_ok)
              (Packed53.rangeOne case5NBound_170_ok)))
          (Packed53.rangeSplit 173
            (Packed53.rangeSplit 172
              (Packed53.rangeOne case5NBound_171_ok)
              (Packed53.rangeOne case5NBound_172_ok))
            (Packed53.rangeSplit 174
              (Packed53.rangeOne case5NBound_173_ok)
              (Packed53.rangeOne case5NBound_174_ok))))))
    (Packed53.rangeSplit 187
      (Packed53.rangeSplit 181
        (Packed53.rangeSplit 178
          (Packed53.rangeSplit 176
            (Packed53.rangeOne case5NBound_175_ok)
            (Packed53.rangeSplit 177
              (Packed53.rangeOne case5NBound_176_ok)
              (Packed53.rangeOne case5NBound_177_ok)))
          (Packed53.rangeSplit 179
            (Packed53.rangeOne case5NBound_178_ok)
            (Packed53.rangeSplit 180
              (Packed53.rangeOne case5NBound_179_ok)
              (Packed53.rangeOne case5NBound_180_ok))))
        (Packed53.rangeSplit 184
          (Packed53.rangeSplit 182
            (Packed53.rangeOne case5NBound_181_ok)
            (Packed53.rangeSplit 183
              (Packed53.rangeOne case5NBound_182_ok)
              (Packed53.rangeOne case5NBound_183_ok)))
          (Packed53.rangeSplit 185
            (Packed53.rangeOne case5NBound_184_ok)
            (Packed53.rangeSplit 186
              (Packed53.rangeOne case5NBound_185_ok)
              (Packed53.rangeOne case5NBound_186_ok)))))
      (Packed53.rangeSplit 193
        (Packed53.rangeSplit 190
          (Packed53.rangeSplit 188
            (Packed53.rangeOne case5NBound_187_ok)
            (Packed53.rangeSplit 189
              (Packed53.rangeOne case5NBound_188_ok)
              (Packed53.rangeOne case5NBound_189_ok)))
          (Packed53.rangeSplit 191
            (Packed53.rangeOne case5NBound_190_ok)
            (Packed53.rangeSplit 192
              (Packed53.rangeOne case5NBound_191_ok)
              (Packed53.rangeOne case5NBound_192_ok))))
        (Packed53.rangeSplit 196
          (Packed53.rangeSplit 194
            (Packed53.rangeOne case5NBound_193_ok)
            (Packed53.rangeSplit 195
              (Packed53.rangeOne case5NBound_194_ok)
              (Packed53.rangeOne case5NBound_195_ok)))
          (Packed53.rangeSplit 198
            (Packed53.rangeSplit 197
              (Packed53.rangeOne case5NBound_196_ok)
              (Packed53.rangeOne case5NBound_197_ok))
            (Packed53.rangeSplit 199
              (Packed53.rangeOne case5NBound_198_ok)
              (Packed53.rangeOne case5NBound_199_ok)))))))

theorem case5MRow_bind_c3 (i : ℕ) (h1 : 150 ≤ i) (h2 : i < 200) :
    case5MRows_3.getD (i - 150) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 175
    (Packed53.rangeSplit 162
      (Packed53.rangeSplit 156
        (Packed53.rangeSplit 153
          (Packed53.rangeSplit 151
            (Packed53.rangeOne case5MRow_150_bind)
            (Packed53.rangeSplit 152
              (Packed53.rangeOne case5MRow_151_bind)
              (Packed53.rangeOne case5MRow_152_bind)))
          (Packed53.rangeSplit 154
            (Packed53.rangeOne case5MRow_153_bind)
            (Packed53.rangeSplit 155
              (Packed53.rangeOne case5MRow_154_bind)
              (Packed53.rangeOne case5MRow_155_bind))))
        (Packed53.rangeSplit 159
          (Packed53.rangeSplit 157
            (Packed53.rangeOne case5MRow_156_bind)
            (Packed53.rangeSplit 158
              (Packed53.rangeOne case5MRow_157_bind)
              (Packed53.rangeOne case5MRow_158_bind)))
          (Packed53.rangeSplit 160
            (Packed53.rangeOne case5MRow_159_bind)
            (Packed53.rangeSplit 161
              (Packed53.rangeOne case5MRow_160_bind)
              (Packed53.rangeOne case5MRow_161_bind)))))
      (Packed53.rangeSplit 168
        (Packed53.rangeSplit 165
          (Packed53.rangeSplit 163
            (Packed53.rangeOne case5MRow_162_bind)
            (Packed53.rangeSplit 164
              (Packed53.rangeOne case5MRow_163_bind)
              (Packed53.rangeOne case5MRow_164_bind)))
          (Packed53.rangeSplit 166
            (Packed53.rangeOne case5MRow_165_bind)
            (Packed53.rangeSplit 167
              (Packed53.rangeOne case5MRow_166_bind)
              (Packed53.rangeOne case5MRow_167_bind))))
        (Packed53.rangeSplit 171
          (Packed53.rangeSplit 169
            (Packed53.rangeOne case5MRow_168_bind)
            (Packed53.rangeSplit 170
              (Packed53.rangeOne case5MRow_169_bind)
              (Packed53.rangeOne case5MRow_170_bind)))
          (Packed53.rangeSplit 173
            (Packed53.rangeSplit 172
              (Packed53.rangeOne case5MRow_171_bind)
              (Packed53.rangeOne case5MRow_172_bind))
            (Packed53.rangeSplit 174
              (Packed53.rangeOne case5MRow_173_bind)
              (Packed53.rangeOne case5MRow_174_bind))))))
    (Packed53.rangeSplit 187
      (Packed53.rangeSplit 181
        (Packed53.rangeSplit 178
          (Packed53.rangeSplit 176
            (Packed53.rangeOne case5MRow_175_bind)
            (Packed53.rangeSplit 177
              (Packed53.rangeOne case5MRow_176_bind)
              (Packed53.rangeOne case5MRow_177_bind)))
          (Packed53.rangeSplit 179
            (Packed53.rangeOne case5MRow_178_bind)
            (Packed53.rangeSplit 180
              (Packed53.rangeOne case5MRow_179_bind)
              (Packed53.rangeOne case5MRow_180_bind))))
        (Packed53.rangeSplit 184
          (Packed53.rangeSplit 182
            (Packed53.rangeOne case5MRow_181_bind)
            (Packed53.rangeSplit 183
              (Packed53.rangeOne case5MRow_182_bind)
              (Packed53.rangeOne case5MRow_183_bind)))
          (Packed53.rangeSplit 185
            (Packed53.rangeOne case5MRow_184_bind)
            (Packed53.rangeSplit 186
              (Packed53.rangeOne case5MRow_185_bind)
              (Packed53.rangeOne case5MRow_186_bind)))))
      (Packed53.rangeSplit 193
        (Packed53.rangeSplit 190
          (Packed53.rangeSplit 188
            (Packed53.rangeOne case5MRow_187_bind)
            (Packed53.rangeSplit 189
              (Packed53.rangeOne case5MRow_188_bind)
              (Packed53.rangeOne case5MRow_189_bind)))
          (Packed53.rangeSplit 191
            (Packed53.rangeOne case5MRow_190_bind)
            (Packed53.rangeSplit 192
              (Packed53.rangeOne case5MRow_191_bind)
              (Packed53.rangeOne case5MRow_192_bind))))
        (Packed53.rangeSplit 196
          (Packed53.rangeSplit 194
            (Packed53.rangeOne case5MRow_193_bind)
            (Packed53.rangeSplit 195
              (Packed53.rangeOne case5MRow_194_bind)
              (Packed53.rangeOne case5MRow_195_bind)))
          (Packed53.rangeSplit 198
            (Packed53.rangeSplit 197
              (Packed53.rangeOne case5MRow_196_bind)
              (Packed53.rangeOne case5MRow_197_bind))
            (Packed53.rangeSplit 199
              (Packed53.rangeOne case5MRow_198_bind)
              (Packed53.rangeOne case5MRow_199_bind)))))))

theorem case5Row_ok_c3 (i : ℕ) (h1 : 150 ≤ i) (h2 : i < 200) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MRows_3.getD (i - 150) []) case5NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 175
    (Packed53.rangeSplit 162
      (Packed53.rangeSplit 156
        (Packed53.rangeSplit 153
          (Packed53.rangeSplit 151
            (Packed53.rangeOne case5Row_150_ok)
            (Packed53.rangeSplit 152
              (Packed53.rangeOne case5Row_151_ok)
              (Packed53.rangeOne case5Row_152_ok)))
          (Packed53.rangeSplit 154
            (Packed53.rangeOne case5Row_153_ok)
            (Packed53.rangeSplit 155
              (Packed53.rangeOne case5Row_154_ok)
              (Packed53.rangeOne case5Row_155_ok))))
        (Packed53.rangeSplit 159
          (Packed53.rangeSplit 157
            (Packed53.rangeOne case5Row_156_ok)
            (Packed53.rangeSplit 158
              (Packed53.rangeOne case5Row_157_ok)
              (Packed53.rangeOne case5Row_158_ok)))
          (Packed53.rangeSplit 160
            (Packed53.rangeOne case5Row_159_ok)
            (Packed53.rangeSplit 161
              (Packed53.rangeOne case5Row_160_ok)
              (Packed53.rangeOne case5Row_161_ok)))))
      (Packed53.rangeSplit 168
        (Packed53.rangeSplit 165
          (Packed53.rangeSplit 163
            (Packed53.rangeOne case5Row_162_ok)
            (Packed53.rangeSplit 164
              (Packed53.rangeOne case5Row_163_ok)
              (Packed53.rangeOne case5Row_164_ok)))
          (Packed53.rangeSplit 166
            (Packed53.rangeOne case5Row_165_ok)
            (Packed53.rangeSplit 167
              (Packed53.rangeOne case5Row_166_ok)
              (Packed53.rangeOne case5Row_167_ok))))
        (Packed53.rangeSplit 171
          (Packed53.rangeSplit 169
            (Packed53.rangeOne case5Row_168_ok)
            (Packed53.rangeSplit 170
              (Packed53.rangeOne case5Row_169_ok)
              (Packed53.rangeOne case5Row_170_ok)))
          (Packed53.rangeSplit 173
            (Packed53.rangeSplit 172
              (Packed53.rangeOne case5Row_171_ok)
              (Packed53.rangeOne case5Row_172_ok))
            (Packed53.rangeSplit 174
              (Packed53.rangeOne case5Row_173_ok)
              (Packed53.rangeOne case5Row_174_ok))))))
    (Packed53.rangeSplit 187
      (Packed53.rangeSplit 181
        (Packed53.rangeSplit 178
          (Packed53.rangeSplit 176
            (Packed53.rangeOne case5Row_175_ok)
            (Packed53.rangeSplit 177
              (Packed53.rangeOne case5Row_176_ok)
              (Packed53.rangeOne case5Row_177_ok)))
          (Packed53.rangeSplit 179
            (Packed53.rangeOne case5Row_178_ok)
            (Packed53.rangeSplit 180
              (Packed53.rangeOne case5Row_179_ok)
              (Packed53.rangeOne case5Row_180_ok))))
        (Packed53.rangeSplit 184
          (Packed53.rangeSplit 182
            (Packed53.rangeOne case5Row_181_ok)
            (Packed53.rangeSplit 183
              (Packed53.rangeOne case5Row_182_ok)
              (Packed53.rangeOne case5Row_183_ok)))
          (Packed53.rangeSplit 185
            (Packed53.rangeOne case5Row_184_ok)
            (Packed53.rangeSplit 186
              (Packed53.rangeOne case5Row_185_ok)
              (Packed53.rangeOne case5Row_186_ok)))))
      (Packed53.rangeSplit 193
        (Packed53.rangeSplit 190
          (Packed53.rangeSplit 188
            (Packed53.rangeOne case5Row_187_ok)
            (Packed53.rangeSplit 189
              (Packed53.rangeOne case5Row_188_ok)
              (Packed53.rangeOne case5Row_189_ok)))
          (Packed53.rangeSplit 191
            (Packed53.rangeOne case5Row_190_ok)
            (Packed53.rangeSplit 192
              (Packed53.rangeOne case5Row_191_ok)
              (Packed53.rangeOne case5Row_192_ok))))
        (Packed53.rangeSplit 196
          (Packed53.rangeSplit 194
            (Packed53.rangeOne case5Row_193_ok)
            (Packed53.rangeSplit 195
              (Packed53.rangeOne case5Row_194_ok)
              (Packed53.rangeOne case5Row_195_ok)))
          (Packed53.rangeSplit 198
            (Packed53.rangeSplit 197
              (Packed53.rangeOne case5Row_196_ok)
              (Packed53.rangeOne case5Row_197_ok))
            (Packed53.rangeSplit 199
              (Packed53.rangeOne case5Row_198_ok)
              (Packed53.rangeOne case5Row_199_ok)))))))

end Conjectures.Erdos.P931
