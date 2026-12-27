module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case2.FiveThreeCase2NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case2MRow_150 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 150 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_150_bind : case2MRow_150 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 150 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_150_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 150 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_150_ok : checkLimbsB 32 4294967296 1009 1050 150 0 (spComb 0 case2MRow_150 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_151 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 151 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_151_bind : case2MRow_151 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 151 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_151_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 151 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_151_ok : checkLimbsB 32 4294967296 1009 1050 151 0 (spComb 0 case2MRow_151 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_152 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 152 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_152_bind : case2MRow_152 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 152 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_152_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 152 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_152_ok : checkLimbsB 32 4294967296 1009 1050 152 0 (spComb 0 case2MRow_152 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_153 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 153 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_153_bind : case2MRow_153 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 153 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_153_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 153 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_153_ok : checkLimbsB 32 4294967296 1009 1050 153 0 (spComb 0 case2MRow_153 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_154 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 154 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_154_bind : case2MRow_154 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 154 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_154_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 154 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_154_ok : checkLimbsB 32 4294967296 1009 1050 154 0 (spComb 0 case2MRow_154 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_155 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 155 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_155_bind : case2MRow_155 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 155 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_155_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 155 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_155_ok : checkLimbsB 32 4294967296 1009 1050 155 0 (spComb 0 case2MRow_155 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_156 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 156 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_156_bind : case2MRow_156 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 156 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_156_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 156 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_156_ok : checkLimbsB 32 4294967296 1009 1050 156 0 (spComb 0 case2MRow_156 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_157 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 157 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_157_bind : case2MRow_157 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 157 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_157_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 157 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_157_ok : checkLimbsB 32 4294967296 1009 1050 157 0 (spComb 0 case2MRow_157 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_158 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 158 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_158_bind : case2MRow_158 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 158 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_158_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 158 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_158_ok : checkLimbsB 32 4294967296 1009 1050 158 0 (spComb 0 case2MRow_158 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_159 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 159 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_159_bind : case2MRow_159 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 159 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_159_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 159 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_159_ok : checkLimbsB 32 4294967296 1009 1050 159 0 (spComb 0 case2MRow_159 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_160 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 160 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_160_bind : case2MRow_160 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 160 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_160_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 160 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_160_ok : checkLimbsB 32 4294967296 1009 1050 160 0 (spComb 0 case2MRow_160 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_161 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 161 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_161_bind : case2MRow_161 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 161 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_161_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 161 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_161_ok : checkLimbsB 32 4294967296 1009 1050 161 0 (spComb 0 case2MRow_161 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_162 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 162 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_162_bind : case2MRow_162 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 162 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_162_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 162 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_162_ok : checkLimbsB 32 4294967296 1009 1050 162 0 (spComb 0 case2MRow_162 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_163 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 163 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_163_bind : case2MRow_163 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 163 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_163_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 163 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_163_ok : checkLimbsB 32 4294967296 1009 1050 163 0 (spComb 0 case2MRow_163 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_164 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 164 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_164_bind : case2MRow_164 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 164 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_164_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 164 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_164_ok : checkLimbsB 32 4294967296 1009 1050 164 0 (spComb 0 case2MRow_164 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_165 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 165 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_165_bind : case2MRow_165 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 165 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_165_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 165 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_165_ok : checkLimbsB 32 4294967296 1009 1050 165 0 (spComb 0 case2MRow_165 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_166 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 166 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_166_bind : case2MRow_166 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 166 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_166_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 166 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_166_ok : checkLimbsB 32 4294967296 1009 1050 166 0 (spComb 0 case2MRow_166 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_167 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 167 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_167_bind : case2MRow_167 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 167 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_167_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 167 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_167_ok : checkLimbsB 32 4294967296 1009 1050 167 0 (spComb 0 case2MRow_167 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_168 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 168 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_168_bind : case2MRow_168 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 168 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_168_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 168 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_168_ok : checkLimbsB 32 4294967296 1009 1050 168 0 (spComb 0 case2MRow_168 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_169 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 169 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_169_bind : case2MRow_169 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 169 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_169_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 169 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_169_ok : checkLimbsB 32 4294967296 1009 1050 169 0 (spComb 0 case2MRow_169 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_170 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 170 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_170_bind : case2MRow_170 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 170 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_170_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 170 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_170_ok : checkLimbsB 32 4294967296 1009 1050 170 0 (spComb 0 case2MRow_170 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_171 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 171 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_171_bind : case2MRow_171 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 171 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_171_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 171 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_171_ok : checkLimbsB 32 4294967296 1009 1050 171 0 (spComb 0 case2MRow_171 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_172 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 172 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_172_bind : case2MRow_172 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 172 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_172_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 172 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_172_ok : checkLimbsB 32 4294967296 1009 1050 172 0 (spComb 0 case2MRow_172 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_173 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 173 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_173_bind : case2MRow_173 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 173 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_173_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 173 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_173_ok : checkLimbsB 32 4294967296 1009 1050 173 0 (spComb 0 case2MRow_173 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_174 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 174 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_174_bind : case2MRow_174 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 174 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_174_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 174 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_174_ok : checkLimbsB 32 4294967296 1009 1050 174 0 (spComb 0 case2MRow_174 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_175 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 175 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_175_bind : case2MRow_175 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 175 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_175_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 175 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_175_ok : checkLimbsB 32 4294967296 1009 1050 175 0 (spComb 0 case2MRow_175 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_176 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 176 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_176_bind : case2MRow_176 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 176 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_176_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 176 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_176_ok : checkLimbsB 32 4294967296 1009 1050 176 0 (spComb 0 case2MRow_176 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_177 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 177 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_177_bind : case2MRow_177 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 177 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_177_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 177 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_177_ok : checkLimbsB 32 4294967296 1009 1050 177 0 (spComb 0 case2MRow_177 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_178 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 178 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_178_bind : case2MRow_178 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 178 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_178_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 178 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_178_ok : checkLimbsB 32 4294967296 1009 1050 178 0 (spComb 0 case2MRow_178 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_179 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 179 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_179_bind : case2MRow_179 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 179 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_179_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 179 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_179_ok : checkLimbsB 32 4294967296 1009 1050 179 0 (spComb 0 case2MRow_179 case2NPacked) = true := case2Product (by decide +kernel)

end Conjectures.Erdos.P931
