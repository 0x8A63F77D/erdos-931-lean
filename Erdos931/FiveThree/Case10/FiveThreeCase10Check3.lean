module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case10.FiveThreeCase10NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case10MRow_180 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 180 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_180_bind : case10MRow_180 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 180 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_180_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 180 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_180_ok : checkLimbsB 32 4294967296 1009 1017 180 0 (spComb 0 case10MRow_180 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_181 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 181 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_181_bind : case10MRow_181 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 181 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_181_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 181 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_181_ok : checkLimbsB 32 4294967296 1009 1017 181 0 (spComb 0 case10MRow_181 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_182 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 182 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_182_bind : case10MRow_182 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 182 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_182_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 182 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_182_ok : checkLimbsB 32 4294967296 1009 1017 182 0 (spComb 0 case10MRow_182 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_183 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 183 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_183_bind : case10MRow_183 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 183 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_183_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 183 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_183_ok : checkLimbsB 32 4294967296 1009 1017 183 0 (spComb 0 case10MRow_183 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_184 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 184 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_184_bind : case10MRow_184 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 184 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_184_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 184 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_184_ok : checkLimbsB 32 4294967296 1009 1017 184 0 (spComb 0 case10MRow_184 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_185 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 185 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_185_bind : case10MRow_185 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 185 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_185_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 185 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_185_ok : checkLimbsB 32 4294967296 1009 1017 185 0 (spComb 0 case10MRow_185 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_186 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 186 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_186_bind : case10MRow_186 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 186 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_186_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 186 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_186_ok : checkLimbsB 32 4294967296 1009 1017 186 0 (spComb 0 case10MRow_186 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_187 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 187 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_187_bind : case10MRow_187 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 187 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_187_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 187 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_187_ok : checkLimbsB 32 4294967296 1009 1017 187 0 (spComb 0 case10MRow_187 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_188 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 188 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_188_bind : case10MRow_188 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 188 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_188_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 188 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_188_ok : checkLimbsB 32 4294967296 1009 1017 188 0 (spComb 0 case10MRow_188 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_189 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 189 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_189_bind : case10MRow_189 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 189 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_189_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 189 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_189_ok : checkLimbsB 32 4294967296 1009 1017 189 0 (spComb 0 case10MRow_189 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_190 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 190 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_190_bind : case10MRow_190 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 190 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_190_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 190 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_190_ok : checkLimbsB 32 4294967296 1009 1017 190 0 (spComb 0 case10MRow_190 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_191 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 191 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_191_bind : case10MRow_191 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 191 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_191_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 191 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_191_ok : checkLimbsB 32 4294967296 1009 1017 191 0 (spComb 0 case10MRow_191 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_192 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 192 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_192_bind : case10MRow_192 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 192 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_192_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 192 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_192_ok : checkLimbsB 32 4294967296 1009 1017 192 0 (spComb 0 case10MRow_192 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_193 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 193 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_193_bind : case10MRow_193 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 193 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_193_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 193 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_193_ok : checkLimbsB 32 4294967296 1009 1017 193 0 (spComb 0 case10MRow_193 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_194 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 194 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_194_bind : case10MRow_194 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 194 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_194_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 194 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_194_ok : checkLimbsB 32 4294967296 1009 1017 194 0 (spComb 0 case10MRow_194 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_195 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 195 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_195_bind : case10MRow_195 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 195 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_195_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 195 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_195_ok : checkLimbsB 32 4294967296 1009 1017 195 0 (spComb 0 case10MRow_195 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_196 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 196 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_196_bind : case10MRow_196 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 196 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_196_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 196 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_196_ok : checkLimbsB 32 4294967296 1009 1017 196 0 (spComb 0 case10MRow_196 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_197 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 197 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_197_bind : case10MRow_197 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 197 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_197_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 197 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_197_ok : checkLimbsB 32 4294967296 1009 1017 197 0 (spComb 0 case10MRow_197 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_198 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 198 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_198_bind : case10MRow_198 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 198 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_198_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 198 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_198_ok : checkLimbsB 32 4294967296 1009 1017 198 0 (spComb 0 case10MRow_198 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_199 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 199 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_199_bind : case10MRow_199 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 199 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_199_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 199 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_199_ok : checkLimbsB 32 4294967296 1009 1017 199 0 (spComb 0 case10MRow_199 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_200 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 200 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_200_bind : case10MRow_200 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 200 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_200_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 200 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_200_ok : checkLimbsB 32 4294967296 1009 1017 200 0 (spComb 0 case10MRow_200 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_201 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 201 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_201_bind : case10MRow_201 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 201 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_201_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 201 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_201_ok : checkLimbsB 32 4294967296 1009 1017 201 0 (spComb 0 case10MRow_201 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_202 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 202 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_202_bind : case10MRow_202 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 202 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_202_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 202 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_202_ok : checkLimbsB 32 4294967296 1009 1017 202 0 (spComb 0 case10MRow_202 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_203 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 203 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_203_bind : case10MRow_203 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 203 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_203_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 203 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_203_ok : checkLimbsB 32 4294967296 1009 1017 203 0 (spComb 0 case10MRow_203 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_204 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 204 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_204_bind : case10MRow_204 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 204 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_204_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 204 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_204_ok : checkLimbsB 32 4294967296 1009 1017 204 0 (spComb 0 case10MRow_204 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_205 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 205 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_205_bind : case10MRow_205 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 205 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_205_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 205 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_205_ok : checkLimbsB 32 4294967296 1009 1017 205 0 (spComb 0 case10MRow_205 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_206 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 206 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_206_bind : case10MRow_206 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 206 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_206_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 206 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_206_ok : checkLimbsB 32 4294967296 1009 1017 206 0 (spComb 0 case10MRow_206 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_207 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 207 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_207_bind : case10MRow_207 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 207 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_207_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 207 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_207_ok : checkLimbsB 32 4294967296 1009 1017 207 0 (spComb 0 case10MRow_207 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_208 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 208 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_208_bind : case10MRow_208 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 208 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_208_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 208 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_208_ok : checkLimbsB 32 4294967296 1009 1017 208 0 (spComb 0 case10MRow_208 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_209 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 209 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_209_bind : case10MRow_209 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 209 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_209_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 209 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_209_ok : checkLimbsB 32 4294967296 1009 1017 209 0 (spComb 0 case10MRow_209 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_210 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 210 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_210_bind : case10MRow_210 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 210 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_210_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 210 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_210_ok : checkLimbsB 32 4294967296 1009 1017 210 0 (spComb 0 case10MRow_210 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_211 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 211 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_211_bind : case10MRow_211 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 211 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_211_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 211 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_211_ok : checkLimbsB 32 4294967296 1009 1017 211 0 (spComb 0 case10MRow_211 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_212 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 212 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_212_bind : case10MRow_212 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 212 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_212_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 212 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_212_ok : checkLimbsB 32 4294967296 1009 1017 212 0 (spComb 0 case10MRow_212 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_213 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 213 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_213_bind : case10MRow_213 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 213 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_213_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 213 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_213_ok : checkLimbsB 32 4294967296 1009 1017 213 0 (spComb 0 case10MRow_213 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_214 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 214 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_214_bind : case10MRow_214 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 214 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_214_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 214 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_214_ok : checkLimbsB 32 4294967296 1009 1017 214 0 (spComb 0 case10MRow_214 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_215 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 215 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_215_bind : case10MRow_215 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 215 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_215_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 215 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_215_ok : checkLimbsB 32 4294967296 1009 1017 215 0 (spComb 0 case10MRow_215 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_216 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 216 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_216_bind : case10MRow_216 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 216 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_216_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 216 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_216_ok : checkLimbsB 32 4294967296 1009 1017 216 0 (spComb 0 case10MRow_216 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_217 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 217 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_217_bind : case10MRow_217 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 217 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_217_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 217 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_217_ok : checkLimbsB 32 4294967296 1009 1017 217 0 (spComb 0 case10MRow_217 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_218 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 218 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_218_bind : case10MRow_218 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 218 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_218_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 218 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_218_ok : checkLimbsB 32 4294967296 1009 1017 218 0 (spComb 0 case10MRow_218 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_219 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 219 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_219_bind : case10MRow_219 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 219 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_219_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 219 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_219_ok : checkLimbsB 32 4294967296 1009 1017 219 0 (spComb 0 case10MRow_219 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_220 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 220 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_220_bind : case10MRow_220 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 220 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_220_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 220 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_220_ok : checkLimbsB 32 4294967296 1009 1017 220 0 (spComb 0 case10MRow_220 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_221 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 221 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_221_bind : case10MRow_221 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 221 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_221_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 221 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_221_ok : checkLimbsB 32 4294967296 1009 1017 221 0 (spComb 0 case10MRow_221 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_222 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 222 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_222_bind : case10MRow_222 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 222 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_222_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 222 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_222_ok : checkLimbsB 32 4294967296 1009 1017 222 0 (spComb 0 case10MRow_222 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_223 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 223 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_223_bind : case10MRow_223 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 223 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_223_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 223 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_223_ok : checkLimbsB 32 4294967296 1009 1017 223 0 (spComb 0 case10MRow_223 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_224 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 224 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_224_bind : case10MRow_224 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 224 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_224_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 224 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_224_ok : checkLimbsB 32 4294967296 1009 1017 224 0 (spComb 0 case10MRow_224 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_225 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 225 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_225_bind : case10MRow_225 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 225 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_225_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 225 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_225_ok : checkLimbsB 32 4294967296 1009 1017 225 0 (spComb 0 case10MRow_225 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_226 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 226 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_226_bind : case10MRow_226 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 226 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_226_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 226 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_226_ok : checkLimbsB 32 4294967296 1009 1017 226 0 (spComb 0 case10MRow_226 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_227 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 227 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_227_bind : case10MRow_227 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 227 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_227_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 227 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_227_ok : checkLimbsB 32 4294967296 1009 1017 227 0 (spComb 0 case10MRow_227 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_228 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 228 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_228_bind : case10MRow_228 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 228 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_228_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 228 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_228_ok : checkLimbsB 32 4294967296 1009 1017 228 0 (spComb 0 case10MRow_228 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_229 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 229 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_229_bind : case10MRow_229 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 229 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_229_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 229 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_229_ok : checkLimbsB 32 4294967296 1009 1017 229 0 (spComb 0 case10MRow_229 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_230 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 230 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_230_bind : case10MRow_230 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 230 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_230_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 230 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_230_ok : checkLimbsB 32 4294967296 1009 1017 230 0 (spComb 0 case10MRow_230 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_231 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 231 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_231_bind : case10MRow_231 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 231 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_231_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 231 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_231_ok : checkLimbsB 32 4294967296 1009 1017 231 0 (spComb 0 case10MRow_231 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_232 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 232 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_232_bind : case10MRow_232 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 232 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_232_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 232 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_232_ok : checkLimbsB 32 4294967296 1009 1017 232 0 (spComb 0 case10MRow_232 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_233 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 233 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_233_bind : case10MRow_233 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 233 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_233_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 233 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_233_ok : checkLimbsB 32 4294967296 1009 1017 233 0 (spComb 0 case10MRow_233 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_234 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 234 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_234_bind : case10MRow_234 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 234 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_234_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 234 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_234_ok : checkLimbsB 32 4294967296 1009 1017 234 0 (spComb 0 case10MRow_234 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_235 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 235 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_235_bind : case10MRow_235 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 235 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_235_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 235 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_235_ok : checkLimbsB 32 4294967296 1009 1017 235 0 (spComb 0 case10MRow_235 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_236 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 236 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_236_bind : case10MRow_236 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 236 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_236_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 236 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_236_ok : checkLimbsB 32 4294967296 1009 1017 236 0 (spComb 0 case10MRow_236 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_237 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 237 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_237_bind : case10MRow_237 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 237 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_237_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 237 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_237_ok : checkLimbsB 32 4294967296 1009 1017 237 0 (spComb 0 case10MRow_237 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_238 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 238 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_238_bind : case10MRow_238 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 238 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_238_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 238 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_238_ok : checkLimbsB 32 4294967296 1009 1017 238 0 (spComb 0 case10MRow_238 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_239 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 239 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_239_bind : case10MRow_239 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 239 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_239_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 239 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_239_ok : checkLimbsB 32 4294967296 1009 1017 239 0 (spComb 0 case10MRow_239 case10NPacked) = true := case10Product (by decide +kernel)

end Conjectures.Erdos.P931
