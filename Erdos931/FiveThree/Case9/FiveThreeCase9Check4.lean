module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_180 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 180 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_180_bind : case9MRow_180 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 180 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_180_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 180 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_180_ok : checkLimbsB 32 4294967296 1009 1919 180 0 (spComb 0 case9MRow_180 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_181 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 181 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_181_bind : case9MRow_181 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 181 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_181_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 181 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_181_ok : checkLimbsB 32 4294967296 1009 1919 181 0 (spComb 0 case9MRow_181 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_182 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 182 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_182_bind : case9MRow_182 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 182 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_182_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 182 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_182_ok : checkLimbsB 32 4294967296 1009 1919 182 0 (spComb 0 case9MRow_182 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_183 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 183 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_183_bind : case9MRow_183 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 183 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_183_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 183 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_183_ok : checkLimbsB 32 4294967296 1009 1919 183 0 (spComb 0 case9MRow_183 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_184 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 184 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_184_bind : case9MRow_184 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 184 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_184_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 184 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_184_ok : checkLimbsB 32 4294967296 1009 1919 184 0 (spComb 0 case9MRow_184 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_185 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 185 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_185_bind : case9MRow_185 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 185 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_185_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 185 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_185_ok : checkLimbsB 32 4294967296 1009 1919 185 0 (spComb 0 case9MRow_185 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_186 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 186 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_186_bind : case9MRow_186 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 186 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_186_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 186 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_186_ok : checkLimbsB 32 4294967296 1009 1919 186 0 (spComb 0 case9MRow_186 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_187 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 187 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_187_bind : case9MRow_187 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 187 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_187_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 187 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_187_ok : checkLimbsB 32 4294967296 1009 1919 187 0 (spComb 0 case9MRow_187 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_188 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 188 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_188_bind : case9MRow_188 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 188 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_188_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 188 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_188_ok : checkLimbsB 32 4294967296 1009 1919 188 0 (spComb 0 case9MRow_188 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_189 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 189 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_189_bind : case9MRow_189 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 189 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_189_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 189 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_189_ok : checkLimbsB 32 4294967296 1009 1919 189 0 (spComb 0 case9MRow_189 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_190 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 190 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_190_bind : case9MRow_190 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 190 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_190_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 190 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_190_ok : checkLimbsB 32 4294967296 1009 1919 190 0 (spComb 0 case9MRow_190 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_191 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 191 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_191_bind : case9MRow_191 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 191 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_191_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 191 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_191_ok : checkLimbsB 32 4294967296 1009 1919 191 0 (spComb 0 case9MRow_191 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_192 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 192 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_192_bind : case9MRow_192 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 192 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_192_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 192 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_192_ok : checkLimbsB 32 4294967296 1009 1919 192 0 (spComb 0 case9MRow_192 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_193 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 193 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_193_bind : case9MRow_193 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 193 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_193_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 193 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_193_ok : checkLimbsB 32 4294967296 1009 1919 193 0 (spComb 0 case9MRow_193 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_194 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 194 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_194_bind : case9MRow_194 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 194 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_194_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 194 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_194_ok : checkLimbsB 32 4294967296 1009 1919 194 0 (spComb 0 case9MRow_194 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_195 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 195 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_195_bind : case9MRow_195 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 195 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_195_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 195 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_195_ok : checkLimbsB 32 4294967296 1009 1919 195 0 (spComb 0 case9MRow_195 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_196 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 196 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_196_bind : case9MRow_196 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 196 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_196_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 196 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_196_ok : checkLimbsB 32 4294967296 1009 1919 196 0 (spComb 0 case9MRow_196 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_197 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 197 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_197_bind : case9MRow_197 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 197 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_197_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 197 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_197_ok : checkLimbsB 32 4294967296 1009 1919 197 0 (spComb 0 case9MRow_197 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_198 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 198 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_198_bind : case9MRow_198 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 198 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_198_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 198 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_198_ok : checkLimbsB 32 4294967296 1009 1919 198 0 (spComb 0 case9MRow_198 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_199 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 199 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_199_bind : case9MRow_199 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 199 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_199_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 199 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_199_ok : checkLimbsB 32 4294967296 1009 1919 199 0 (spComb 0 case9MRow_199 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_200 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 200 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_200_bind : case9MRow_200 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 200 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_200_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 200 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_200_ok : checkLimbsB 32 4294967296 1009 1919 200 0 (spComb 0 case9MRow_200 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_201 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 201 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_201_bind : case9MRow_201 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 201 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_201_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 201 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_201_ok : checkLimbsB 32 4294967296 1009 1919 201 0 (spComb 0 case9MRow_201 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_202 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 202 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_202_bind : case9MRow_202 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 202 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_202_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 202 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_202_ok : checkLimbsB 32 4294967296 1009 1919 202 0 (spComb 0 case9MRow_202 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_203 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 203 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_203_bind : case9MRow_203 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 203 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_203_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 203 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_203_ok : checkLimbsB 32 4294967296 1009 1919 203 0 (spComb 0 case9MRow_203 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_204 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 204 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_204_bind : case9MRow_204 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 204 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_204_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 204 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_204_ok : checkLimbsB 32 4294967296 1009 1919 204 0 (spComb 0 case9MRow_204 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_205 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 205 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_205_bind : case9MRow_205 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 205 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_205_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 205 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_205_ok : checkLimbsB 32 4294967296 1009 1919 205 0 (spComb 0 case9MRow_205 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_206 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 206 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_206_bind : case9MRow_206 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 206 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_206_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 206 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_206_ok : checkLimbsB 32 4294967296 1009 1919 206 0 (spComb 0 case9MRow_206 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_207 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 207 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_207_bind : case9MRow_207 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 207 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_207_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 207 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_207_ok : checkLimbsB 32 4294967296 1009 1919 207 0 (spComb 0 case9MRow_207 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_208 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 208 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_208_bind : case9MRow_208 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 208 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_208_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 208 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_208_ok : checkLimbsB 32 4294967296 1009 1919 208 0 (spComb 0 case9MRow_208 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_209 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 209 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_209_bind : case9MRow_209 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 209 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_209_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 209 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_209_ok : checkLimbsB 32 4294967296 1009 1919 209 0 (spComb 0 case9MRow_209 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_210 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 210 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_210_bind : case9MRow_210 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 210 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_210_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 210 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_210_ok : checkLimbsB 32 4294967296 1009 1919 210 0 (spComb 0 case9MRow_210 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_211 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 211 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_211_bind : case9MRow_211 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 211 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_211_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 211 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_211_ok : checkLimbsB 32 4294967296 1009 1919 211 0 (spComb 0 case9MRow_211 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_212 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 212 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_212_bind : case9MRow_212 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 212 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_212_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 212 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_212_ok : checkLimbsB 32 4294967296 1009 1919 212 0 (spComb 0 case9MRow_212 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_213 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 213 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_213_bind : case9MRow_213 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 213 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_213_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 213 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_213_ok : checkLimbsB 32 4294967296 1009 1919 213 0 (spComb 0 case9MRow_213 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_214 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 214 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_214_bind : case9MRow_214 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 214 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_214_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 214 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_214_ok : checkLimbsB 32 4294967296 1009 1919 214 0 (spComb 0 case9MRow_214 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_215 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 215 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_215_bind : case9MRow_215 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 215 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_215_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 215 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_215_ok : checkLimbsB 32 4294967296 1009 1919 215 0 (spComb 0 case9MRow_215 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_216 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 216 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_216_bind : case9MRow_216 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 216 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_216_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 216 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_216_ok : checkLimbsB 32 4294967296 1009 1919 216 0 (spComb 0 case9MRow_216 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_217 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 217 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_217_bind : case9MRow_217 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 217 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_217_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 217 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_217_ok : checkLimbsB 32 4294967296 1009 1919 217 0 (spComb 0 case9MRow_217 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_218 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 218 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_218_bind : case9MRow_218 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 218 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_218_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 218 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_218_ok : checkLimbsB 32 4294967296 1009 1919 218 0 (spComb 0 case9MRow_218 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_219 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 219 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_219_bind : case9MRow_219 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 219 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_219_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 219 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_219_ok : checkLimbsB 32 4294967296 1009 1919 219 0 (spComb 0 case9MRow_219 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_220 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 220 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_220_bind : case9MRow_220 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 220 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_220_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 220 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_220_ok : checkLimbsB 32 4294967296 1009 1919 220 0 (spComb 0 case9MRow_220 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_221 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 221 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_221_bind : case9MRow_221 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 221 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_221_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 221 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_221_ok : checkLimbsB 32 4294967296 1009 1919 221 0 (spComb 0 case9MRow_221 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_222 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 222 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_222_bind : case9MRow_222 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 222 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_222_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 222 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_222_ok : checkLimbsB 32 4294967296 1009 1919 222 0 (spComb 0 case9MRow_222 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_223 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 223 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_223_bind : case9MRow_223 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 223 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_223_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 223 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_223_ok : checkLimbsB 32 4294967296 1009 1919 223 0 (spComb 0 case9MRow_223 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_224 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 224 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_224_bind : case9MRow_224 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 224 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_224_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 224 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_224_ok : checkLimbsB 32 4294967296 1009 1919 224 0 (spComb 0 case9MRow_224 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
