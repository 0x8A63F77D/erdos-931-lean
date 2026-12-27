module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case2.FiveThreeCase2NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case2MRow_180 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 180 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_180_bind : case2MRow_180 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 180 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_180_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 180 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_180_ok : checkLimbsB 32 4294967296 1009 1050 180 0 (spComb 0 case2MRow_180 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_181 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 181 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_181_bind : case2MRow_181 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 181 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_181_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 181 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_181_ok : checkLimbsB 32 4294967296 1009 1050 181 0 (spComb 0 case2MRow_181 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_182 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 182 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_182_bind : case2MRow_182 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 182 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_182_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 182 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_182_ok : checkLimbsB 32 4294967296 1009 1050 182 0 (spComb 0 case2MRow_182 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_183 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 183 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_183_bind : case2MRow_183 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 183 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_183_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 183 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_183_ok : checkLimbsB 32 4294967296 1009 1050 183 0 (spComb 0 case2MRow_183 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_184 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 184 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_184_bind : case2MRow_184 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 184 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_184_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 184 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_184_ok : checkLimbsB 32 4294967296 1009 1050 184 0 (spComb 0 case2MRow_184 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_185 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 185 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_185_bind : case2MRow_185 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 185 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_185_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 185 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_185_ok : checkLimbsB 32 4294967296 1009 1050 185 0 (spComb 0 case2MRow_185 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_186 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 186 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_186_bind : case2MRow_186 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 186 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_186_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 186 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_186_ok : checkLimbsB 32 4294967296 1009 1050 186 0 (spComb 0 case2MRow_186 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_187 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 187 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_187_bind : case2MRow_187 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 187 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_187_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 187 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_187_ok : checkLimbsB 32 4294967296 1009 1050 187 0 (spComb 0 case2MRow_187 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_188 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 188 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_188_bind : case2MRow_188 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 188 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_188_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 188 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_188_ok : checkLimbsB 32 4294967296 1009 1050 188 0 (spComb 0 case2MRow_188 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_189 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 189 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_189_bind : case2MRow_189 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 189 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_189_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 189 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_189_ok : checkLimbsB 32 4294967296 1009 1050 189 0 (spComb 0 case2MRow_189 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_190 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 190 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_190_bind : case2MRow_190 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 190 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_190_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 190 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_190_ok : checkLimbsB 32 4294967296 1009 1050 190 0 (spComb 0 case2MRow_190 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_191 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 191 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_191_bind : case2MRow_191 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 191 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_191_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 191 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_191_ok : checkLimbsB 32 4294967296 1009 1050 191 0 (spComb 0 case2MRow_191 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_192 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 192 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_192_bind : case2MRow_192 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 192 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_192_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 192 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_192_ok : checkLimbsB 32 4294967296 1009 1050 192 0 (spComb 0 case2MRow_192 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_193 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 193 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_193_bind : case2MRow_193 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 193 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_193_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 193 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_193_ok : checkLimbsB 32 4294967296 1009 1050 193 0 (spComb 0 case2MRow_193 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_194 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 194 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_194_bind : case2MRow_194 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 194 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_194_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 194 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_194_ok : checkLimbsB 32 4294967296 1009 1050 194 0 (spComb 0 case2MRow_194 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_195 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 195 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_195_bind : case2MRow_195 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 195 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_195_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 195 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_195_ok : checkLimbsB 32 4294967296 1009 1050 195 0 (spComb 0 case2MRow_195 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_196 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 196 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_196_bind : case2MRow_196 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 196 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_196_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 196 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_196_ok : checkLimbsB 32 4294967296 1009 1050 196 0 (spComb 0 case2MRow_196 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_197 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 197 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_197_bind : case2MRow_197 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 197 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_197_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 197 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_197_ok : checkLimbsB 32 4294967296 1009 1050 197 0 (spComb 0 case2MRow_197 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_198 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 198 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_198_bind : case2MRow_198 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 198 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_198_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 198 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_198_ok : checkLimbsB 32 4294967296 1009 1050 198 0 (spComb 0 case2MRow_198 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_199 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 199 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_199_bind : case2MRow_199 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 199 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_199_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 199 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_199_ok : checkLimbsB 32 4294967296 1009 1050 199 0 (spComb 0 case2MRow_199 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_200 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 200 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_200_bind : case2MRow_200 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 200 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_200_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 200 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_200_ok : checkLimbsB 32 4294967296 1009 1050 200 0 (spComb 0 case2MRow_200 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_201 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 201 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_201_bind : case2MRow_201 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 201 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_201_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 201 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_201_ok : checkLimbsB 32 4294967296 1009 1050 201 0 (spComb 0 case2MRow_201 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_202 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 202 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_202_bind : case2MRow_202 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 202 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_202_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 202 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_202_ok : checkLimbsB 32 4294967296 1009 1050 202 0 (spComb 0 case2MRow_202 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_203 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 203 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_203_bind : case2MRow_203 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 203 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_203_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 203 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_203_ok : checkLimbsB 32 4294967296 1009 1050 203 0 (spComb 0 case2MRow_203 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_204 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 204 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_204_bind : case2MRow_204 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 204 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_204_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 204 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_204_ok : checkLimbsB 32 4294967296 1009 1050 204 0 (spComb 0 case2MRow_204 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_205 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 205 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_205_bind : case2MRow_205 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 205 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_205_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 205 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_205_ok : checkLimbsB 32 4294967296 1009 1050 205 0 (spComb 0 case2MRow_205 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_206 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 206 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_206_bind : case2MRow_206 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 206 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_206_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 206 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_206_ok : checkLimbsB 32 4294967296 1009 1050 206 0 (spComb 0 case2MRow_206 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_207 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 207 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_207_bind : case2MRow_207 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 207 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_207_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 207 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_207_ok : checkLimbsB 32 4294967296 1009 1050 207 0 (spComb 0 case2MRow_207 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_208 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 208 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_208_bind : case2MRow_208 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 208 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_208_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 208 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_208_ok : checkLimbsB 32 4294967296 1009 1050 208 0 (spComb 0 case2MRow_208 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_209 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 209 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_209_bind : case2MRow_209 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 209 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_209_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 209 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_209_ok : checkLimbsB 32 4294967296 1009 1050 209 0 (spComb 0 case2MRow_209 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_210 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 210 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_210_bind : case2MRow_210 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 210 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_210_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 210 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_210_ok : checkLimbsB 32 4294967296 1009 1050 210 0 (spComb 0 case2MRow_210 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_211 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 211 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_211_bind : case2MRow_211 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 211 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_211_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 211 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_211_ok : checkLimbsB 32 4294967296 1009 1050 211 0 (spComb 0 case2MRow_211 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_212 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 212 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_212_bind : case2MRow_212 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 212 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_212_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 212 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_212_ok : checkLimbsB 32 4294967296 1009 1050 212 0 (spComb 0 case2MRow_212 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_213 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 213 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_213_bind : case2MRow_213 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 213 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_213_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 213 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_213_ok : checkLimbsB 32 4294967296 1009 1050 213 0 (spComb 0 case2MRow_213 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_214 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 214 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_214_bind : case2MRow_214 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 214 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_214_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 214 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_214_ok : checkLimbsB 32 4294967296 1009 1050 214 0 (spComb 0 case2MRow_214 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_215 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 215 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_215_bind : case2MRow_215 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 215 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_215_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 215 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_215_ok : checkLimbsB 32 4294967296 1009 1050 215 0 (spComb 0 case2MRow_215 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_216 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 216 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_216_bind : case2MRow_216 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 216 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_216_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 216 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_216_ok : checkLimbsB 32 4294967296 1009 1050 216 0 (spComb 0 case2MRow_216 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_217 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 217 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_217_bind : case2MRow_217 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 217 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_217_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 217 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_217_ok : checkLimbsB 32 4294967296 1009 1050 217 0 (spComb 0 case2MRow_217 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_218 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 218 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_218_bind : case2MRow_218 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 218 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_218_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 218 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_218_ok : checkLimbsB 32 4294967296 1009 1050 218 0 (spComb 0 case2MRow_218 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_219 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 219 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_219_bind : case2MRow_219 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 219 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_219_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 219 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_219_ok : checkLimbsB 32 4294967296 1009 1050 219 0 (spComb 0 case2MRow_219 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_220 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 220 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_220_bind : case2MRow_220 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 220 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_220_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 220 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_220_ok : checkLimbsB 32 4294967296 1009 1050 220 0 (spComb 0 case2MRow_220 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_221 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 221 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_221_bind : case2MRow_221 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 221 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_221_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 221 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_221_ok : checkLimbsB 32 4294967296 1009 1050 221 0 (spComb 0 case2MRow_221 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_222 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 222 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_222_bind : case2MRow_222 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 222 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_222_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 222 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_222_ok : checkLimbsB 32 4294967296 1009 1050 222 0 (spComb 0 case2MRow_222 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_223 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 223 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_223_bind : case2MRow_223 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 223 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_223_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 223 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_223_ok : checkLimbsB 32 4294967296 1009 1050 223 0 (spComb 0 case2MRow_223 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_224 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 224 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_224_bind : case2MRow_224 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 224 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_224_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 224 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_224_ok : checkLimbsB 32 4294967296 1009 1050 224 0 (spComb 0 case2MRow_224 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_225 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 225 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_225_bind : case2MRow_225 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 225 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_225_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 225 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_225_ok : checkLimbsB 32 4294967296 1009 1050 225 0 (spComb 0 case2MRow_225 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_226 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 226 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_226_bind : case2MRow_226 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 226 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_226_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 226 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_226_ok : checkLimbsB 32 4294967296 1009 1050 226 0 (spComb 0 case2MRow_226 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_227 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 227 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_227_bind : case2MRow_227 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 227 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_227_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 227 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_227_ok : checkLimbsB 32 4294967296 1009 1050 227 0 (spComb 0 case2MRow_227 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_228 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 228 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_228_bind : case2MRow_228 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 228 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_228_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 228 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_228_ok : checkLimbsB 32 4294967296 1009 1050 228 0 (spComb 0 case2MRow_228 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_229 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 229 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_229_bind : case2MRow_229 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 229 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_229_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 229 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_229_ok : checkLimbsB 32 4294967296 1009 1050 229 0 (spComb 0 case2MRow_229 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_230 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 230 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_230_bind : case2MRow_230 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 230 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_230_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 230 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_230_ok : checkLimbsB 32 4294967296 1009 1050 230 0 (spComb 0 case2MRow_230 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_231 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 231 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_231_bind : case2MRow_231 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 231 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_231_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 231 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_231_ok : checkLimbsB 32 4294967296 1009 1050 231 0 (spComb 0 case2MRow_231 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_232 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 232 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_232_bind : case2MRow_232 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 232 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_232_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 232 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_232_ok : checkLimbsB 32 4294967296 1009 1050 232 0 (spComb 0 case2MRow_232 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_233 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 233 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_233_bind : case2MRow_233 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 233 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_233_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 233 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_233_ok : checkLimbsB 32 4294967296 1009 1050 233 0 (spComb 0 case2MRow_233 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_234 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 234 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_234_bind : case2MRow_234 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 234 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_234_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 234 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_234_ok : checkLimbsB 32 4294967296 1009 1050 234 0 (spComb 0 case2MRow_234 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_235 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 235 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_235_bind : case2MRow_235 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 235 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_235_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 235 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_235_ok : checkLimbsB 32 4294967296 1009 1050 235 0 (spComb 0 case2MRow_235 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_236 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 236 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_236_bind : case2MRow_236 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 236 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_236_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 236 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_236_ok : checkLimbsB 32 4294967296 1009 1050 236 0 (spComb 0 case2MRow_236 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_237 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 237 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_237_bind : case2MRow_237 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 237 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_237_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 237 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_237_ok : checkLimbsB 32 4294967296 1009 1050 237 0 (spComb 0 case2MRow_237 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_238 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 238 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_238_bind : case2MRow_238 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 238 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_238_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 238 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_238_ok : checkLimbsB 32 4294967296 1009 1050 238 0 (spComb 0 case2MRow_238 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_239 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 239 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_239_bind : case2MRow_239 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 239 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_239_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 239 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_239_ok : checkLimbsB 32 4294967296 1009 1050 239 0 (spComb 0 case2MRow_239 case2NPacked) = true := case2Product (by decide +kernel)

end Conjectures.Erdos.P931
