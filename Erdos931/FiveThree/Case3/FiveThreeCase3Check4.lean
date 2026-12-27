module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_180 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 180 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_180_bind : case3MRow_180 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 180 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_180_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 180 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_180_ok : checkLimbsB 32 4294967296 1009 1649 180 0 (spComb 0 case3MRow_180 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_181 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 181 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_181_bind : case3MRow_181 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 181 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_181_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 181 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_181_ok : checkLimbsB 32 4294967296 1009 1649 181 0 (spComb 0 case3MRow_181 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_182 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 182 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_182_bind : case3MRow_182 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 182 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_182_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 182 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_182_ok : checkLimbsB 32 4294967296 1009 1649 182 0 (spComb 0 case3MRow_182 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_183 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 183 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_183_bind : case3MRow_183 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 183 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_183_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 183 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_183_ok : checkLimbsB 32 4294967296 1009 1649 183 0 (spComb 0 case3MRow_183 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_184 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 184 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_184_bind : case3MRow_184 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 184 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_184_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 184 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_184_ok : checkLimbsB 32 4294967296 1009 1649 184 0 (spComb 0 case3MRow_184 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_185 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 185 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_185_bind : case3MRow_185 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 185 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_185_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 185 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_185_ok : checkLimbsB 32 4294967296 1009 1649 185 0 (spComb 0 case3MRow_185 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_186 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 186 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_186_bind : case3MRow_186 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 186 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_186_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 186 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_186_ok : checkLimbsB 32 4294967296 1009 1649 186 0 (spComb 0 case3MRow_186 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_187 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 187 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_187_bind : case3MRow_187 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 187 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_187_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 187 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_187_ok : checkLimbsB 32 4294967296 1009 1649 187 0 (spComb 0 case3MRow_187 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_188 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 188 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_188_bind : case3MRow_188 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 188 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_188_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 188 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_188_ok : checkLimbsB 32 4294967296 1009 1649 188 0 (spComb 0 case3MRow_188 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_189 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 189 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_189_bind : case3MRow_189 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 189 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_189_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 189 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_189_ok : checkLimbsB 32 4294967296 1009 1649 189 0 (spComb 0 case3MRow_189 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_190 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 190 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_190_bind : case3MRow_190 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 190 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_190_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 190 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_190_ok : checkLimbsB 32 4294967296 1009 1649 190 0 (spComb 0 case3MRow_190 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_191 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 191 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_191_bind : case3MRow_191 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 191 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_191_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 191 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_191_ok : checkLimbsB 32 4294967296 1009 1649 191 0 (spComb 0 case3MRow_191 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_192 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 192 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_192_bind : case3MRow_192 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 192 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_192_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 192 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_192_ok : checkLimbsB 32 4294967296 1009 1649 192 0 (spComb 0 case3MRow_192 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_193 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 193 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_193_bind : case3MRow_193 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 193 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_193_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 193 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_193_ok : checkLimbsB 32 4294967296 1009 1649 193 0 (spComb 0 case3MRow_193 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_194 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 194 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_194_bind : case3MRow_194 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 194 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_194_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 194 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_194_ok : checkLimbsB 32 4294967296 1009 1649 194 0 (spComb 0 case3MRow_194 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_195 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 195 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_195_bind : case3MRow_195 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 195 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_195_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 195 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_195_ok : checkLimbsB 32 4294967296 1009 1649 195 0 (spComb 0 case3MRow_195 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_196 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 196 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_196_bind : case3MRow_196 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 196 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_196_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 196 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_196_ok : checkLimbsB 32 4294967296 1009 1649 196 0 (spComb 0 case3MRow_196 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_197 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 197 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_197_bind : case3MRow_197 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 197 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_197_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 197 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_197_ok : checkLimbsB 32 4294967296 1009 1649 197 0 (spComb 0 case3MRow_197 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_198 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 198 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_198_bind : case3MRow_198 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 198 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_198_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 198 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_198_ok : checkLimbsB 32 4294967296 1009 1649 198 0 (spComb 0 case3MRow_198 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_199 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 199 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_199_bind : case3MRow_199 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 199 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_199_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 199 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_199_ok : checkLimbsB 32 4294967296 1009 1649 199 0 (spComb 0 case3MRow_199 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_200 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 200 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_200_bind : case3MRow_200 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 200 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_200_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 200 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_200_ok : checkLimbsB 32 4294967296 1009 1649 200 0 (spComb 0 case3MRow_200 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_201 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 201 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_201_bind : case3MRow_201 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 201 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_201_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 201 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_201_ok : checkLimbsB 32 4294967296 1009 1649 201 0 (spComb 0 case3MRow_201 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_202 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 202 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_202_bind : case3MRow_202 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 202 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_202_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 202 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_202_ok : checkLimbsB 32 4294967296 1009 1649 202 0 (spComb 0 case3MRow_202 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_203 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 203 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_203_bind : case3MRow_203 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 203 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_203_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 203 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_203_ok : checkLimbsB 32 4294967296 1009 1649 203 0 (spComb 0 case3MRow_203 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_204 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 204 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_204_bind : case3MRow_204 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 204 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_204_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 204 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_204_ok : checkLimbsB 32 4294967296 1009 1649 204 0 (spComb 0 case3MRow_204 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_205 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 205 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_205_bind : case3MRow_205 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 205 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_205_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 205 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_205_ok : checkLimbsB 32 4294967296 1009 1649 205 0 (spComb 0 case3MRow_205 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_206 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 206 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_206_bind : case3MRow_206 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 206 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_206_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 206 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_206_ok : checkLimbsB 32 4294967296 1009 1649 206 0 (spComb 0 case3MRow_206 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_207 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 207 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_207_bind : case3MRow_207 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 207 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_207_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 207 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_207_ok : checkLimbsB 32 4294967296 1009 1649 207 0 (spComb 0 case3MRow_207 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_208 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 208 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_208_bind : case3MRow_208 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 208 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_208_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 208 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_208_ok : checkLimbsB 32 4294967296 1009 1649 208 0 (spComb 0 case3MRow_208 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_209 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 209 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_209_bind : case3MRow_209 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 209 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_209_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 209 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_209_ok : checkLimbsB 32 4294967296 1009 1649 209 0 (spComb 0 case3MRow_209 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_210 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 210 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_210_bind : case3MRow_210 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 210 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_210_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 210 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_210_ok : checkLimbsB 32 4294967296 1009 1649 210 0 (spComb 0 case3MRow_210 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_211 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 211 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_211_bind : case3MRow_211 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 211 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_211_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 211 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_211_ok : checkLimbsB 32 4294967296 1009 1649 211 0 (spComb 0 case3MRow_211 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_212 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 212 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_212_bind : case3MRow_212 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 212 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_212_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 212 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_212_ok : checkLimbsB 32 4294967296 1009 1649 212 0 (spComb 0 case3MRow_212 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_213 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 213 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_213_bind : case3MRow_213 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 213 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_213_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 213 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_213_ok : checkLimbsB 32 4294967296 1009 1649 213 0 (spComb 0 case3MRow_213 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_214 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 214 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_214_bind : case3MRow_214 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 214 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_214_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 214 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_214_ok : checkLimbsB 32 4294967296 1009 1649 214 0 (spComb 0 case3MRow_214 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_215 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 215 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_215_bind : case3MRow_215 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 215 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_215_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 215 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_215_ok : checkLimbsB 32 4294967296 1009 1649 215 0 (spComb 0 case3MRow_215 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_216 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 216 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_216_bind : case3MRow_216 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 216 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_216_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 216 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_216_ok : checkLimbsB 32 4294967296 1009 1649 216 0 (spComb 0 case3MRow_216 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_217 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 217 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_217_bind : case3MRow_217 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 217 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_217_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 217 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_217_ok : checkLimbsB 32 4294967296 1009 1649 217 0 (spComb 0 case3MRow_217 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_218 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 218 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_218_bind : case3MRow_218 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 218 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_218_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 218 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_218_ok : checkLimbsB 32 4294967296 1009 1649 218 0 (spComb 0 case3MRow_218 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_219 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 219 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_219_bind : case3MRow_219 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 219 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_219_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 219 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_219_ok : checkLimbsB 32 4294967296 1009 1649 219 0 (spComb 0 case3MRow_219 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_220 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 220 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_220_bind : case3MRow_220 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 220 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_220_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 220 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_220_ok : checkLimbsB 32 4294967296 1009 1649 220 0 (spComb 0 case3MRow_220 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_221 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 221 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_221_bind : case3MRow_221 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 221 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_221_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 221 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_221_ok : checkLimbsB 32 4294967296 1009 1649 221 0 (spComb 0 case3MRow_221 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_222 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 222 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_222_bind : case3MRow_222 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 222 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_222_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 222 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_222_ok : checkLimbsB 32 4294967296 1009 1649 222 0 (spComb 0 case3MRow_222 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_223 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 223 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_223_bind : case3MRow_223 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 223 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_223_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 223 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_223_ok : checkLimbsB 32 4294967296 1009 1649 223 0 (spComb 0 case3MRow_223 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_224 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 224 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_224_bind : case3MRow_224 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 224 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_224_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 224 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_224_ok : checkLimbsB 32 4294967296 1009 1649 224 0 (spComb 0 case3MRow_224 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_4 : List (List ℕ) := [
  case3MRow_180, case3MRow_181, case3MRow_182, case3MRow_183, case3MRow_184, case3MRow_185, case3MRow_186, case3MRow_187,
  case3MRow_188, case3MRow_189, case3MRow_190, case3MRow_191, case3MRow_192, case3MRow_193, case3MRow_194, case3MRow_195,
  case3MRow_196, case3MRow_197, case3MRow_198, case3MRow_199, case3MRow_200, case3MRow_201, case3MRow_202, case3MRow_203,
  case3MRow_204, case3MRow_205, case3MRow_206, case3MRow_207, case3MRow_208, case3MRow_209, case3MRow_210, case3MRow_211,
  case3MRow_212, case3MRow_213, case3MRow_214, case3MRow_215, case3MRow_216, case3MRow_217, case3MRow_218, case3MRow_219,
  case3MRow_220, case3MRow_221, case3MRow_222, case3MRow_223, case3MRow_224
]
theorem case3MRows_4_len : case3MRows_4.length = 45 := by simp only [case3MRows_4, List.length_cons, List.length_nil]

theorem case3NBound_c4 (i : ℕ) (h1 : 180 ≤ i) (h2 : i < 225) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 202
    (Packed53.rangeSplit 191
      (Packed53.rangeSplit 185
        (Packed53.rangeSplit 182
          (Packed53.rangeSplit 181
            (Packed53.rangeOne case3NBound_180_ok)
            (Packed53.rangeOne case3NBound_181_ok))
          (Packed53.rangeSplit 183
            (Packed53.rangeOne case3NBound_182_ok)
            (Packed53.rangeSplit 184
              (Packed53.rangeOne case3NBound_183_ok)
              (Packed53.rangeOne case3NBound_184_ok))))
        (Packed53.rangeSplit 188
          (Packed53.rangeSplit 186
            (Packed53.rangeOne case3NBound_185_ok)
            (Packed53.rangeSplit 187
              (Packed53.rangeOne case3NBound_186_ok)
              (Packed53.rangeOne case3NBound_187_ok)))
          (Packed53.rangeSplit 189
            (Packed53.rangeOne case3NBound_188_ok)
            (Packed53.rangeSplit 190
              (Packed53.rangeOne case3NBound_189_ok)
              (Packed53.rangeOne case3NBound_190_ok)))))
      (Packed53.rangeSplit 196
        (Packed53.rangeSplit 193
          (Packed53.rangeSplit 192
            (Packed53.rangeOne case3NBound_191_ok)
            (Packed53.rangeOne case3NBound_192_ok))
          (Packed53.rangeSplit 194
            (Packed53.rangeOne case3NBound_193_ok)
            (Packed53.rangeSplit 195
              (Packed53.rangeOne case3NBound_194_ok)
              (Packed53.rangeOne case3NBound_195_ok))))
        (Packed53.rangeSplit 199
          (Packed53.rangeSplit 197
            (Packed53.rangeOne case3NBound_196_ok)
            (Packed53.rangeSplit 198
              (Packed53.rangeOne case3NBound_197_ok)
              (Packed53.rangeOne case3NBound_198_ok)))
          (Packed53.rangeSplit 200
            (Packed53.rangeOne case3NBound_199_ok)
            (Packed53.rangeSplit 201
              (Packed53.rangeOne case3NBound_200_ok)
              (Packed53.rangeOne case3NBound_201_ok))))))
    (Packed53.rangeSplit 213
      (Packed53.rangeSplit 207
        (Packed53.rangeSplit 204
          (Packed53.rangeSplit 203
            (Packed53.rangeOne case3NBound_202_ok)
            (Packed53.rangeOne case3NBound_203_ok))
          (Packed53.rangeSplit 205
            (Packed53.rangeOne case3NBound_204_ok)
            (Packed53.rangeSplit 206
              (Packed53.rangeOne case3NBound_205_ok)
              (Packed53.rangeOne case3NBound_206_ok))))
        (Packed53.rangeSplit 210
          (Packed53.rangeSplit 208
            (Packed53.rangeOne case3NBound_207_ok)
            (Packed53.rangeSplit 209
              (Packed53.rangeOne case3NBound_208_ok)
              (Packed53.rangeOne case3NBound_209_ok)))
          (Packed53.rangeSplit 211
            (Packed53.rangeOne case3NBound_210_ok)
            (Packed53.rangeSplit 212
              (Packed53.rangeOne case3NBound_211_ok)
              (Packed53.rangeOne case3NBound_212_ok)))))
      (Packed53.rangeSplit 219
        (Packed53.rangeSplit 216
          (Packed53.rangeSplit 214
            (Packed53.rangeOne case3NBound_213_ok)
            (Packed53.rangeSplit 215
              (Packed53.rangeOne case3NBound_214_ok)
              (Packed53.rangeOne case3NBound_215_ok)))
          (Packed53.rangeSplit 217
            (Packed53.rangeOne case3NBound_216_ok)
            (Packed53.rangeSplit 218
              (Packed53.rangeOne case3NBound_217_ok)
              (Packed53.rangeOne case3NBound_218_ok))))
        (Packed53.rangeSplit 222
          (Packed53.rangeSplit 220
            (Packed53.rangeOne case3NBound_219_ok)
            (Packed53.rangeSplit 221
              (Packed53.rangeOne case3NBound_220_ok)
              (Packed53.rangeOne case3NBound_221_ok)))
          (Packed53.rangeSplit 223
            (Packed53.rangeOne case3NBound_222_ok)
            (Packed53.rangeSplit 224
              (Packed53.rangeOne case3NBound_223_ok)
              (Packed53.rangeOne case3NBound_224_ok)))))))

theorem case3MRow_bind_c4 (i : ℕ) (h1 : 180 ≤ i) (h2 : i < 225) :
    case3MRows_4.getD (i - 180) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 202
    (Packed53.rangeSplit 191
      (Packed53.rangeSplit 185
        (Packed53.rangeSplit 182
          (Packed53.rangeSplit 181
            (Packed53.rangeOne case3MRow_180_bind)
            (Packed53.rangeOne case3MRow_181_bind))
          (Packed53.rangeSplit 183
            (Packed53.rangeOne case3MRow_182_bind)
            (Packed53.rangeSplit 184
              (Packed53.rangeOne case3MRow_183_bind)
              (Packed53.rangeOne case3MRow_184_bind))))
        (Packed53.rangeSplit 188
          (Packed53.rangeSplit 186
            (Packed53.rangeOne case3MRow_185_bind)
            (Packed53.rangeSplit 187
              (Packed53.rangeOne case3MRow_186_bind)
              (Packed53.rangeOne case3MRow_187_bind)))
          (Packed53.rangeSplit 189
            (Packed53.rangeOne case3MRow_188_bind)
            (Packed53.rangeSplit 190
              (Packed53.rangeOne case3MRow_189_bind)
              (Packed53.rangeOne case3MRow_190_bind)))))
      (Packed53.rangeSplit 196
        (Packed53.rangeSplit 193
          (Packed53.rangeSplit 192
            (Packed53.rangeOne case3MRow_191_bind)
            (Packed53.rangeOne case3MRow_192_bind))
          (Packed53.rangeSplit 194
            (Packed53.rangeOne case3MRow_193_bind)
            (Packed53.rangeSplit 195
              (Packed53.rangeOne case3MRow_194_bind)
              (Packed53.rangeOne case3MRow_195_bind))))
        (Packed53.rangeSplit 199
          (Packed53.rangeSplit 197
            (Packed53.rangeOne case3MRow_196_bind)
            (Packed53.rangeSplit 198
              (Packed53.rangeOne case3MRow_197_bind)
              (Packed53.rangeOne case3MRow_198_bind)))
          (Packed53.rangeSplit 200
            (Packed53.rangeOne case3MRow_199_bind)
            (Packed53.rangeSplit 201
              (Packed53.rangeOne case3MRow_200_bind)
              (Packed53.rangeOne case3MRow_201_bind))))))
    (Packed53.rangeSplit 213
      (Packed53.rangeSplit 207
        (Packed53.rangeSplit 204
          (Packed53.rangeSplit 203
            (Packed53.rangeOne case3MRow_202_bind)
            (Packed53.rangeOne case3MRow_203_bind))
          (Packed53.rangeSplit 205
            (Packed53.rangeOne case3MRow_204_bind)
            (Packed53.rangeSplit 206
              (Packed53.rangeOne case3MRow_205_bind)
              (Packed53.rangeOne case3MRow_206_bind))))
        (Packed53.rangeSplit 210
          (Packed53.rangeSplit 208
            (Packed53.rangeOne case3MRow_207_bind)
            (Packed53.rangeSplit 209
              (Packed53.rangeOne case3MRow_208_bind)
              (Packed53.rangeOne case3MRow_209_bind)))
          (Packed53.rangeSplit 211
            (Packed53.rangeOne case3MRow_210_bind)
            (Packed53.rangeSplit 212
              (Packed53.rangeOne case3MRow_211_bind)
              (Packed53.rangeOne case3MRow_212_bind)))))
      (Packed53.rangeSplit 219
        (Packed53.rangeSplit 216
          (Packed53.rangeSplit 214
            (Packed53.rangeOne case3MRow_213_bind)
            (Packed53.rangeSplit 215
              (Packed53.rangeOne case3MRow_214_bind)
              (Packed53.rangeOne case3MRow_215_bind)))
          (Packed53.rangeSplit 217
            (Packed53.rangeOne case3MRow_216_bind)
            (Packed53.rangeSplit 218
              (Packed53.rangeOne case3MRow_217_bind)
              (Packed53.rangeOne case3MRow_218_bind))))
        (Packed53.rangeSplit 222
          (Packed53.rangeSplit 220
            (Packed53.rangeOne case3MRow_219_bind)
            (Packed53.rangeSplit 221
              (Packed53.rangeOne case3MRow_220_bind)
              (Packed53.rangeOne case3MRow_221_bind)))
          (Packed53.rangeSplit 223
            (Packed53.rangeOne case3MRow_222_bind)
            (Packed53.rangeSplit 224
              (Packed53.rangeOne case3MRow_223_bind)
              (Packed53.rangeOne case3MRow_224_bind)))))))

theorem case3Row_ok_c4 (i : ℕ) (h1 : 180 ≤ i) (h2 : i < 225) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_4.getD (i - 180) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 202
    (Packed53.rangeSplit 191
      (Packed53.rangeSplit 185
        (Packed53.rangeSplit 182
          (Packed53.rangeSplit 181
            (Packed53.rangeOne case3Row_180_ok)
            (Packed53.rangeOne case3Row_181_ok))
          (Packed53.rangeSplit 183
            (Packed53.rangeOne case3Row_182_ok)
            (Packed53.rangeSplit 184
              (Packed53.rangeOne case3Row_183_ok)
              (Packed53.rangeOne case3Row_184_ok))))
        (Packed53.rangeSplit 188
          (Packed53.rangeSplit 186
            (Packed53.rangeOne case3Row_185_ok)
            (Packed53.rangeSplit 187
              (Packed53.rangeOne case3Row_186_ok)
              (Packed53.rangeOne case3Row_187_ok)))
          (Packed53.rangeSplit 189
            (Packed53.rangeOne case3Row_188_ok)
            (Packed53.rangeSplit 190
              (Packed53.rangeOne case3Row_189_ok)
              (Packed53.rangeOne case3Row_190_ok)))))
      (Packed53.rangeSplit 196
        (Packed53.rangeSplit 193
          (Packed53.rangeSplit 192
            (Packed53.rangeOne case3Row_191_ok)
            (Packed53.rangeOne case3Row_192_ok))
          (Packed53.rangeSplit 194
            (Packed53.rangeOne case3Row_193_ok)
            (Packed53.rangeSplit 195
              (Packed53.rangeOne case3Row_194_ok)
              (Packed53.rangeOne case3Row_195_ok))))
        (Packed53.rangeSplit 199
          (Packed53.rangeSplit 197
            (Packed53.rangeOne case3Row_196_ok)
            (Packed53.rangeSplit 198
              (Packed53.rangeOne case3Row_197_ok)
              (Packed53.rangeOne case3Row_198_ok)))
          (Packed53.rangeSplit 200
            (Packed53.rangeOne case3Row_199_ok)
            (Packed53.rangeSplit 201
              (Packed53.rangeOne case3Row_200_ok)
              (Packed53.rangeOne case3Row_201_ok))))))
    (Packed53.rangeSplit 213
      (Packed53.rangeSplit 207
        (Packed53.rangeSplit 204
          (Packed53.rangeSplit 203
            (Packed53.rangeOne case3Row_202_ok)
            (Packed53.rangeOne case3Row_203_ok))
          (Packed53.rangeSplit 205
            (Packed53.rangeOne case3Row_204_ok)
            (Packed53.rangeSplit 206
              (Packed53.rangeOne case3Row_205_ok)
              (Packed53.rangeOne case3Row_206_ok))))
        (Packed53.rangeSplit 210
          (Packed53.rangeSplit 208
            (Packed53.rangeOne case3Row_207_ok)
            (Packed53.rangeSplit 209
              (Packed53.rangeOne case3Row_208_ok)
              (Packed53.rangeOne case3Row_209_ok)))
          (Packed53.rangeSplit 211
            (Packed53.rangeOne case3Row_210_ok)
            (Packed53.rangeSplit 212
              (Packed53.rangeOne case3Row_211_ok)
              (Packed53.rangeOne case3Row_212_ok)))))
      (Packed53.rangeSplit 219
        (Packed53.rangeSplit 216
          (Packed53.rangeSplit 214
            (Packed53.rangeOne case3Row_213_ok)
            (Packed53.rangeSplit 215
              (Packed53.rangeOne case3Row_214_ok)
              (Packed53.rangeOne case3Row_215_ok)))
          (Packed53.rangeSplit 217
            (Packed53.rangeOne case3Row_216_ok)
            (Packed53.rangeSplit 218
              (Packed53.rangeOne case3Row_217_ok)
              (Packed53.rangeOne case3Row_218_ok))))
        (Packed53.rangeSplit 222
          (Packed53.rangeSplit 220
            (Packed53.rangeOne case3Row_219_ok)
            (Packed53.rangeSplit 221
              (Packed53.rangeOne case3Row_220_ok)
              (Packed53.rangeOne case3Row_221_ok)))
          (Packed53.rangeSplit 223
            (Packed53.rangeOne case3Row_222_ok)
            (Packed53.rangeSplit 224
              (Packed53.rangeOne case3Row_223_ok)
              (Packed53.rangeOne case3Row_224_ok)))))))

end Conjectures.Erdos.P931
