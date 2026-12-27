module
public import Erdos931.FiveThree.Case12.FiveThreeCase12Data

@[expose] public section

namespace Conjectures.Erdos.P931
open Packed53.Width30

def case12MRow_186 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 186 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_186_bind : case12MRow_186 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 186 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_186_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 186 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_186_ok : checkLimbsB 30 1073741824 1009 372 186 0 (spComb 0 case12MRow_186 case12NPacked) = true := case12Product (cached tabU9 tabV2 tabS28 (by decide +kernel))

def case12MRow_187 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 187 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_187_bind : case12MRow_187 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 187 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_187_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 187 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_187_ok : checkLimbsB 30 1073741824 1009 372 187 0 (spComb 0 case12MRow_187 case12NPacked) = true := case12Product (cached tabU9 tabV2 tabS29 (by decide +kernel))

def case12MRow_188 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 188 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_188_bind : case12MRow_188 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 188 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_188_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 188 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_188_ok : checkLimbsB 30 1073741824 1009 372 188 0 (spComb 0 case12MRow_188 case12NPacked) = true := case12Product (cached tabU9 tabV2 tabS30 (by decide +kernel))

def case12MRow_189 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 189 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_189_bind : case12MRow_189 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 189 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_189_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 189 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_189_ok : checkLimbsB 30 1073741824 1009 372 189 0 (spComb 0 case12MRow_189 case12NPacked) = true := case12Product (cached tabU9 tabV2 tabS17 (by decide +kernel))

def case12MRow_190 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 190 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_190_bind : case12MRow_190 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 190 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_190_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 190 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_190_ok : checkLimbsB 30 1073741824 1009 372 190 0 (spComb 0 case12MRow_190 case12NPacked) = true := case12Product (cached tabU9 tabV3 tabS27 (by decide +kernel))

def case12MRow_191 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 191 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_191_bind : case12MRow_191 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 191 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_191_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 191 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_191_ok : checkLimbsB 30 1073741824 1009 372 191 0 (spComb 0 case12MRow_191 case12NPacked) = true := case12Product (cached tabU9 tabV3 tabS28 (by decide +kernel))

def case12MRow_192 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 192 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_192_bind : case12MRow_192 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 192 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_192_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 192 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_192_ok : checkLimbsB 30 1073741824 1009 372 192 0 (spComb 0 case12MRow_192 case12NPacked) = true := case12Product (cached tabU9 tabV3 tabS29 (by decide +kernel))

def case12MRow_193 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 193 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_193_bind : case12MRow_193 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 193 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_193_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 193 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_193_ok : checkLimbsB 30 1073741824 1009 372 193 0 (spComb 0 case12MRow_193 case12NPacked) = true := case12Product (cached tabU9 tabV3 tabS30 (by decide +kernel))

def case12MRow_194 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 194 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_194_bind : case12MRow_194 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 194 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_194_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 194 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_194_ok : checkLimbsB 30 1073741824 1009 372 194 0 (spComb 0 case12MRow_194 case12NPacked) = true := case12Product (cached tabU9 tabV3 tabS31 (by decide +kernel))

def case12MRow_195 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 195 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_195_bind : case12MRow_195 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 195 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_195_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 195 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_195_ok : checkLimbsB 30 1073741824 1009 372 195 0 (spComb 0 case12MRow_195 case12NPacked) = true := case12Product (cached tabU9 tabV3 tabS17 (by decide +kernel))

def case12MRow_196 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 196 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_196_bind : case12MRow_196 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 196 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_196_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 196 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_196_ok : checkLimbsB 30 1073741824 1009 372 196 0 (spComb 0 case12MRow_196 case12NPacked) = true := case12Product (cached tabU9 tabV3 tabS18 (by decide +kernel))

def case12MRow_197 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 197 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_197_bind : case12MRow_197 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 197 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_197_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 197 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_197_ok : checkLimbsB 30 1073741824 1009 372 197 0 (spComb 0 case12MRow_197 case12NPacked) = true := case12Product (cached tabU9 tabV3 tabS19 (by decide +kernel))

def case12MRow_198 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 198 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_198_bind : case12MRow_198 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 198 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_198_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 198 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_198_ok : checkLimbsB 30 1073741824 1009 372 198 0 (spComb 0 case12MRow_198 case12NPacked) = true := case12Product (cached tabU9 tabV3 tabS12 (by decide +kernel))

def case12MRow_199 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 199 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_199_bind : case12MRow_199 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 199 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_199_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 199 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_199_ok : checkLimbsB 30 1073741824 1009 372 199 0 (spComb 0 case12MRow_199 case12NPacked) = true := case12Product (cached tabU10 tabV0 tabS77 (by decide +kernel))

def case12MRow_200 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 200 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_200_bind : case12MRow_200 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 200 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_200_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 200 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_200_ok : checkLimbsB 30 1073741824 1009 372 200 0 (spComb 0 case12MRow_200 case12NPacked) = true := case12Product (cached tabU10 tabV0 tabS78 (by decide +kernel))

def case12MRow_201 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 201 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_201_bind : case12MRow_201 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 201 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_201_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 201 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_201_ok : checkLimbsB 30 1073741824 1009 372 201 0 (spComb 0 case12MRow_201 case12NPacked) = true := case12Product (cached tabU10 tabV0 tabS79 (by decide +kernel))

def case12MRow_202 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 202 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_202_bind : case12MRow_202 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 202 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_202_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 202 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_202_ok : checkLimbsB 30 1073741824 1009 372 202 0 (spComb 0 case12MRow_202 case12NPacked) = true := case12Product (cached tabU10 tabV0 tabS27 (by decide +kernel))

def case12MRow_203 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 203 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_203_bind : case12MRow_203 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 203 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_203_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 203 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_203_ok : checkLimbsB 30 1073741824 1009 372 203 0 (spComb 0 case12MRow_203 case12NPacked) = true := case12Product (cached tabU10 tabV1 tabS77 (by decide +kernel))

def case12MRow_204 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 204 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_204_bind : case12MRow_204 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 204 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_204_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 204 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_204_ok : checkLimbsB 30 1073741824 1009 372 204 0 (spComb 0 case12MRow_204 case12NPacked) = true := case12Product (cached tabU10 tabV1 tabS27 (by decide +kernel))

def case12MRow_205 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 205 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_205_bind : case12MRow_205 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 205 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_205_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 205 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_205_ok : checkLimbsB 30 1073741824 1009 372 205 0 (spComb 0 case12MRow_205 case12NPacked) = true := case12Product (cached tabU10 tabV1 tabS28 (by decide +kernel))

def case12MRow_206 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 206 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_206_bind : case12MRow_206 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 206 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_206_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 206 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_206_ok : checkLimbsB 30 1073741824 1009 372 206 0 (spComb 0 case12MRow_206 case12NPacked) = true := case12Product (cached tabU10 tabV2 tabS27 (by decide +kernel))

def case12MRow_207 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 207 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_207_bind : case12MRow_207 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 207 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_207_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 207 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_207_ok : checkLimbsB 30 1073741824 1009 372 207 0 (spComb 0 case12MRow_207 case12NPacked) = true := case12Product (cached tabU10 tabV2 tabS28 (by decide +kernel))

def case12MRow_208 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 208 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_208_bind : case12MRow_208 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 208 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_208_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 208 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_208_ok : checkLimbsB 30 1073741824 1009 372 208 0 (spComb 0 case12MRow_208 case12NPacked) = true := case12Product (cached tabU10 tabV2 tabS29 (by decide +kernel))

def case12MRow_209 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 209 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_209_bind : case12MRow_209 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 209 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_209_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 209 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_209_ok : checkLimbsB 30 1073741824 1009 372 209 0 (spComb 0 case12MRow_209 case12NPacked) = true := case12Product (cached tabU10 tabV3 tabS27 (by decide +kernel))

def case12MRow_210 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 210 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_210_bind : case12MRow_210 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 210 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_210_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 210 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_210_ok : checkLimbsB 30 1073741824 1009 372 210 0 (spComb 0 case12MRow_210 case12NPacked) = true := case12Product (cached tabU10 tabV3 tabS28 (by decide +kernel))

def case12MRow_211 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 211 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_211_bind : case12MRow_211 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 211 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_211_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 211 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_211_ok : checkLimbsB 30 1073741824 1009 372 211 0 (spComb 0 case12MRow_211 case12NPacked) = true := case12Product (cached tabU10 tabV3 tabS29 (by decide +kernel))

def case12MRow_212 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 212 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_212_bind : case12MRow_212 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 212 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_212_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 212 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_212_ok : checkLimbsB 30 1073741824 1009 372 212 0 (spComb 0 case12MRow_212 case12NPacked) = true := case12Product (cached tabU10 tabV3 tabS30 (by decide +kernel))

def case12MRow_213 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 213 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_213_bind : case12MRow_213 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 213 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_213_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 213 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_213_ok : checkLimbsB 30 1073741824 1009 372 213 0 (spComb 0 case12MRow_213 case12NPacked) = true := case12Product (cached tabU10 tabV3 tabS17 (by decide +kernel))

def case12MRow_214 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 214 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_214_bind : case12MRow_214 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 214 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_214_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 214 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_214_ok : checkLimbsB 30 1073741824 1009 372 214 0 (spComb 0 case12MRow_214 case12NPacked) = true := case12Product (cached tabU10 tabV3 tabS18 (by decide +kernel))

def case12MRow_215 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 215 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_215_bind : case12MRow_215 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 215 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_215_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 215 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_215_ok : checkLimbsB 30 1073741824 1009 372 215 0 (spComb 0 case12MRow_215 case12NPacked) = true := case12Product (cached tabU11 tabV0 tabS77 (by decide +kernel))

def case12MRow_216 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 216 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_216_bind : case12MRow_216 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 216 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_216_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 216 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_216_ok : checkLimbsB 30 1073741824 1009 372 216 0 (spComb 0 case12MRow_216 case12NPacked) = true := case12Product (cached tabU11 tabV0 tabS78 (by decide +kernel))

def case12MRow_217 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 217 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_217_bind : case12MRow_217 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 217 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_217_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 217 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_217_ok : checkLimbsB 30 1073741824 1009 372 217 0 (spComb 0 case12MRow_217 case12NPacked) = true := case12Product (cached tabU11 tabV1 tabS27 (by decide +kernel))

def case12MRow_218 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 218 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_218_bind : case12MRow_218 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 218 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_218_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 218 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_218_ok : checkLimbsB 30 1073741824 1009 372 218 0 (spComb 0 case12MRow_218 case12NPacked) = true := case12Product (cached tabU11 tabV2 tabS27 (by decide +kernel))

def case12MRow_219 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 219 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_219_bind : case12MRow_219 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 219 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_219_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 219 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_219_ok : checkLimbsB 30 1073741824 1009 372 219 0 (spComb 0 case12MRow_219 case12NPacked) = true := case12Product (cached tabU11 tabV2 tabS28 (by decide +kernel))

def case12MRow_220 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 220 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_220_bind : case12MRow_220 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 220 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_220_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 220 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_220_ok : checkLimbsB 30 1073741824 1009 372 220 0 (spComb 0 case12MRow_220 case12NPacked) = true := case12Product (cached tabU11 tabV3 tabS27 (by decide +kernel))

def case12MRow_221 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 221 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_221_bind : case12MRow_221 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 221 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_221_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 221 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_221_ok : checkLimbsB 30 1073741824 1009 372 221 0 (spComb 0 case12MRow_221 case12NPacked) = true := case12Product (cached tabU11 tabV3 tabS28 (by decide +kernel))

def case12MRow_222 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 222 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_222_bind : case12MRow_222 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 222 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_222_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 222 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_222_ok : checkLimbsB 30 1073741824 1009 372 222 0 (spComb 0 case12MRow_222 case12NPacked) = true := case12Product (cached tabU11 tabV3 tabS29 (by decide +kernel))

def case12MRow_223 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 223 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_223_bind : case12MRow_223 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 223 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_223_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 223 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_223_ok : checkLimbsB 30 1073741824 1009 372 223 0 (spComb 0 case12MRow_223 case12NPacked) = true := case12Product (cached tabU11 tabV3 tabS17 (by decide +kernel))

def case12MRow_224 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 224 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_224_bind : case12MRow_224 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 224 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_224_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 224 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_224_ok : checkLimbsB 30 1073741824 1009 372 224 0 (spComb 0 case12MRow_224 case12NPacked) = true := case12Product (cached tabU12 tabV0 tabS77 (by decide +kernel))

def case12MRow_225 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 225 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_225_bind : case12MRow_225 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 225 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_225_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 225 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_225_ok : checkLimbsB 30 1073741824 1009 372 225 0 (spComb 0 case12MRow_225 case12NPacked) = true := case12Product (cached tabU12 tabV2 tabS27 (by decide +kernel))

def case12MRow_226 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 226 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_226_bind : case12MRow_226 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 226 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_226_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 226 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_226_ok : checkLimbsB 30 1073741824 1009 372 226 0 (spComb 0 case12MRow_226 case12NPacked) = true := case12Product (cached tabU12 tabV3 tabS27 (by decide +kernel))

def case12MRow_227 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 227 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_227_bind : case12MRow_227 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 227 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_227_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 227 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_227_ok : checkLimbsB 30 1073741824 1009 372 227 0 (spComb 0 case12MRow_227 case12NPacked) = true := case12Product (cached tabU12 tabV3 tabS28 (by decide +kernel))

def case12MRow_228 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 228 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_228_bind : case12MRow_228 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 228 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_228_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 228 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_228_ok : checkLimbsB 30 1073741824 1009 372 228 0 (spComb 0 case12MRow_228 case12NPacked) = true := case12Product (cached tabU13 tabV3 tabS27 (by decide +kernel))

def case12MRow_229 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 229 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_229_bind : case12MRow_229 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 229 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_229_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 229 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_229_ok : checkLimbsB 30 1073741824 1009 372 229 0 (spComb 0 case12MRow_229 case12NPacked) = true := case12Product (cached tabU14 tabV0 tabS3 (by decide +kernel))

def case12MRow_230 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 230 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_230_bind : case12MRow_230 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 230 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_230_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 230 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_230_ok : checkLimbsB 30 1073741824 1009 372 230 0 (spComb 0 case12MRow_230 case12NPacked) = true := case12Product (cached tabU14 tabV0 tabS4 (by decide +kernel))

def case12MRow_231 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 231 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_231_bind : case12MRow_231 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 231 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_231_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 231 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_231_ok : checkLimbsB 30 1073741824 1009 372 231 0 (spComb 0 case12MRow_231 case12NPacked) = true := case12Product (cached tabU14 tabV0 tabS5 (by decide +kernel))

def case12MRow_232 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 232 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_232_bind : case12MRow_232 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 232 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_232_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 232 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_232_ok : checkLimbsB 30 1073741824 1009 372 232 0 (spComb 0 case12MRow_232 case12NPacked) = true := case12Product (cached tabU14 tabV0 tabS6 (by decide +kernel))

def case12MRow_233 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 233 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_233_bind : case12MRow_233 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 233 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_233_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 233 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_233_ok : checkLimbsB 30 1073741824 1009 372 233 0 (spComb 0 case12MRow_233 case12NPacked) = true := case12Product (cached tabU14 tabV0 tabS7 (by decide +kernel))

def case12MRow_234 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 234 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_234_bind : case12MRow_234 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 234 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_234_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 234 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_234_ok : checkLimbsB 30 1073741824 1009 372 234 0 (spComb 0 case12MRow_234 case12NPacked) = true := case12Product (cached tabU14 tabV0 tabS8 (by decide +kernel))

def case12MRow_235 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 235 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_235_bind : case12MRow_235 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 235 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_235_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 235 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_235_ok : checkLimbsB 30 1073741824 1009 372 235 0 (spComb 0 case12MRow_235 case12NPacked) = true := case12Product (cached tabU14 tabV0 tabS0 (by decide +kernel))

def case12MRow_236 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 236 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_236_bind : case12MRow_236 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 236 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_236_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 236 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_236_ok : checkLimbsB 30 1073741824 1009 372 236 0 (spComb 0 case12MRow_236 case12NPacked) = true := case12Product (cached tabU14 tabV0 tabS1 (by decide +kernel))

def case12MRow_237 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 237 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_237_bind : case12MRow_237 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 237 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_237_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 237 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_237_ok : checkLimbsB 30 1073741824 1009 372 237 0 (spComb 0 case12MRow_237 case12NPacked) = true := case12Product (cached tabU14 tabV0 tabS2 (by decide +kernel))

def case12MRow_238 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 238 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_238_bind : case12MRow_238 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 238 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_238_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 238 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_238_ok : checkLimbsB 30 1073741824 1009 372 238 0 (spComb 0 case12MRow_238 case12NPacked) = true := case12Product (cached tabU14 tabV0 tabS83 (by decide +kernel))

def case12MRow_239 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 239 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_239_bind : case12MRow_239 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 239 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_239_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 239 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_239_ok : checkLimbsB 30 1073741824 1009 372 239 0 (spComb 0 case12MRow_239 case12NPacked) = true := case12Product (cached tabU14 tabV0 tabS84 (by decide +kernel))

def case12MRow_240 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 240 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_240_bind : case12MRow_240 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 240 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_240_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 240 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_240_ok : checkLimbsB 30 1073741824 1009 372 240 0 (spComb 0 case12MRow_240 case12NPacked) = true := case12Product (cached tabU14 tabV0 tabS85 (by decide +kernel))

def case12MRow_241 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 241 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_241_bind : case12MRow_241 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 241 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_241_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 241 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_241_ok : checkLimbsB 30 1073741824 1009 372 241 0 (spComb 0 case12MRow_241 case12NPacked) = true := case12Product (cached tabU14 tabV0 tabS86 (by decide +kernel))

def case12MRow_242 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 242 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_242_bind : case12MRow_242 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 242 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_242_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 242 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_242_ok : checkLimbsB 30 1073741824 1009 372 242 0 (spComb 0 case12MRow_242 case12NPacked) = true := case12Product (cached tabU14 tabV1 tabS3 (by decide +kernel))

def case12MRow_243 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 243 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_243_bind : case12MRow_243 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 243 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_243_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 243 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_243_ok : checkLimbsB 30 1073741824 1009 372 243 0 (spComb 0 case12MRow_243 case12NPacked) = true := case12Product (cached tabU14 tabV1 tabS4 (by decide +kernel))

def case12MRow_244 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 244 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_244_bind : case12MRow_244 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 244 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_244_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 244 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_244_ok : checkLimbsB 30 1073741824 1009 372 244 0 (spComb 0 case12MRow_244 case12NPacked) = true := case12Product (cached tabU14 tabV1 tabS5 (by decide +kernel))

def case12MRow_245 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 245 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_245_bind : case12MRow_245 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 245 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_245_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 245 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_245_ok : checkLimbsB 30 1073741824 1009 372 245 0 (spComb 0 case12MRow_245 case12NPacked) = true := case12Product (cached tabU14 tabV1 tabS6 (by decide +kernel))

def case12MRow_246 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 246 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_246_bind : case12MRow_246 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 246 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_246_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 246 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_246_ok : checkLimbsB 30 1073741824 1009 372 246 0 (spComb 0 case12MRow_246 case12NPacked) = true := case12Product (cached tabU14 tabV1 tabS83 (by decide +kernel))

def case12MRow_247 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 247 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_247_bind : case12MRow_247 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 247 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_247_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 247 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_247_ok : checkLimbsB 30 1073741824 1009 372 247 0 (spComb 0 case12MRow_247 case12NPacked) = true := case12Product (cached tabU14 tabV1 tabS84 (by decide +kernel))

end Conjectures.Erdos.P931
