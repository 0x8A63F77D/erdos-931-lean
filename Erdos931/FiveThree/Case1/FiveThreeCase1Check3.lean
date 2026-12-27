module
public import Erdos931.FiveThree.Case1.FiveThreeCase1Data

@[expose] public section

/-! Kernel check of Case 1 matrix binding, inverse bounds, and `M * N = I mod 1009` for rows `186..247`. -/

namespace Conjectures.Erdos.P931
open Packed53.Width30

theorem case1NBound_186_ok : checkLimbBound 1009 367 (case1NPacked.getD 186 0) = true := case1Bound (by decide)
def case1MRow_186 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 186 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_186_bind : case1MRow_186 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 186 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_186_ok : checkLimbs 1009 367 186 0 (spComb 0 case1MRow_186 case1NPacked) = true := case1Product (cached tabU9 tabV8 tabS27 (by decide +kernel))

theorem case1NBound_187_ok : checkLimbBound 1009 367 (case1NPacked.getD 187 0) = true := case1Bound (by decide)
def case1MRow_187 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 187 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_187_bind : case1MRow_187 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 187 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_187_ok : checkLimbs 1009 367 187 0 (spComb 0 case1MRow_187 case1NPacked) = true := case1Product (cached tabU9 tabV8 tabS28 (by decide +kernel))

theorem case1NBound_188_ok : checkLimbBound 1009 367 (case1NPacked.getD 188 0) = true := case1Bound (by decide)
def case1MRow_188 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 188 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_188_bind : case1MRow_188 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 188 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_188_ok : checkLimbs 1009 367 188 0 (spComb 0 case1MRow_188 case1NPacked) = true := case1Product (cached tabU9 tabV9 tabS27 (by decide +kernel))

theorem case1NBound_189_ok : checkLimbBound 1009 367 (case1NPacked.getD 189 0) = true := case1Bound (by decide)
def case1MRow_189 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 189 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_189_bind : case1MRow_189 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 189 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_189_ok : checkLimbs 1009 367 189 0 (spComb 0 case1MRow_189 case1NPacked) = true := case1Product (cached tabU9 tabV9 tabS28 (by decide +kernel))

theorem case1NBound_190_ok : checkLimbBound 1009 367 (case1NPacked.getD 190 0) = true := case1Bound (by decide)
def case1MRow_190 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 190 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_190_bind : case1MRow_190 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 190 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_190_ok : checkLimbs 1009 367 190 0 (spComb 0 case1MRow_190 case1NPacked) = true := case1Product (cached tabU9 tabV9 tabS29 (by decide +kernel))

theorem case1NBound_191_ok : checkLimbBound 1009 367 (case1NPacked.getD 191 0) = true := case1Bound (by decide)
def case1MRow_191 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 191 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_191_bind : case1MRow_191 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 191 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_191_ok : checkLimbs 1009 367 191 0 (spComb 0 case1MRow_191 case1NPacked) = true := case1Product (cached tabU9 tabV10 tabS27 (by decide +kernel))

theorem case1NBound_192_ok : checkLimbBound 1009 367 (case1NPacked.getD 192 0) = true := case1Bound (by decide)
def case1MRow_192 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 192 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_192_bind : case1MRow_192 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 192 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_192_ok : checkLimbs 1009 367 192 0 (spComb 0 case1MRow_192 case1NPacked) = true := case1Product (cached tabU9 tabV10 tabS28 (by decide +kernel))

theorem case1NBound_193_ok : checkLimbBound 1009 367 (case1NPacked.getD 193 0) = true := case1Bound (by decide)
def case1MRow_193 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 193 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_193_bind : case1MRow_193 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 193 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_193_ok : checkLimbs 1009 367 193 0 (spComb 0 case1MRow_193 case1NPacked) = true := case1Product (cached tabU9 tabV10 tabS29 (by decide +kernel))

theorem case1NBound_194_ok : checkLimbBound 1009 367 (case1NPacked.getD 194 0) = true := case1Bound (by decide)
def case1MRow_194 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 194 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_194_bind : case1MRow_194 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 194 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_194_ok : checkLimbs 1009 367 194 0 (spComb 0 case1MRow_194 case1NPacked) = true := case1Product (cached tabU9 tabV10 tabS30 (by decide +kernel))

theorem case1NBound_195_ok : checkLimbBound 1009 367 (case1NPacked.getD 195 0) = true := case1Bound (by decide)
def case1MRow_195 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 195 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_195_bind : case1MRow_195 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 195 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_195_ok : checkLimbs 1009 367 195 0 (spComb 0 case1MRow_195 case1NPacked) = true := case1Product (cached tabU9 tabV11 tabS27 (by decide +kernel))

theorem case1NBound_196_ok : checkLimbBound 1009 367 (case1NPacked.getD 196 0) = true := case1Bound (by decide)
def case1MRow_196 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 196 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_196_bind : case1MRow_196 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 196 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_196_ok : checkLimbs 1009 367 196 0 (spComb 0 case1MRow_196 case1NPacked) = true := case1Product (cached tabU9 tabV11 tabS28 (by decide +kernel))

theorem case1NBound_197_ok : checkLimbBound 1009 367 (case1NPacked.getD 197 0) = true := case1Bound (by decide)
def case1MRow_197 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 197 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_197_bind : case1MRow_197 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 197 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_197_ok : checkLimbs 1009 367 197 0 (spComb 0 case1MRow_197 case1NPacked) = true := case1Product (cached tabU9 tabV11 tabS29 (by decide +kernel))

theorem case1NBound_198_ok : checkLimbBound 1009 367 (case1NPacked.getD 198 0) = true := case1Bound (by decide)
def case1MRow_198 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 198 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_198_bind : case1MRow_198 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 198 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_198_ok : checkLimbs 1009 367 198 0 (spComb 0 case1MRow_198 case1NPacked) = true := case1Product (cached tabU9 tabV11 tabS30 (by decide +kernel))

theorem case1NBound_199_ok : checkLimbBound 1009 367 (case1NPacked.getD 199 0) = true := case1Bound (by decide)
def case1MRow_199 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 199 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_199_bind : case1MRow_199 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 199 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_199_ok : checkLimbs 1009 367 199 0 (spComb 0 case1MRow_199 case1NPacked) = true := case1Product (cached tabU9 tabV11 tabS31 (by decide +kernel))

theorem case1NBound_200_ok : checkLimbBound 1009 367 (case1NPacked.getD 200 0) = true := case1Bound (by decide)
def case1MRow_200 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 200 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_200_bind : case1MRow_200 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 200 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_200_ok : checkLimbs 1009 367 200 0 (spComb 0 case1MRow_200 case1NPacked) = true := case1Product (cached tabU10 tabV4 tabS77 (by decide +kernel))

theorem case1NBound_201_ok : checkLimbBound 1009 367 (case1NPacked.getD 201 0) = true := case1Bound (by decide)
def case1MRow_201 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 201 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_201_bind : case1MRow_201 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 201 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_201_ok : checkLimbs 1009 367 201 0 (spComb 0 case1MRow_201 case1NPacked) = true := case1Product (cached tabU10 tabV4 tabS78 (by decide +kernel))

theorem case1NBound_202_ok : checkLimbBound 1009 367 (case1NPacked.getD 202 0) = true := case1Bound (by decide)
def case1MRow_202 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 202 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_202_bind : case1MRow_202 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 202 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_202_ok : checkLimbs 1009 367 202 0 (spComb 0 case1MRow_202 case1NPacked) = true := case1Product (cached tabU10 tabV4 tabS79 (by decide +kernel))

theorem case1NBound_203_ok : checkLimbBound 1009 367 (case1NPacked.getD 203 0) = true := case1Bound (by decide)
def case1MRow_203 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 203 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_203_bind : case1MRow_203 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 203 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_203_ok : checkLimbs 1009 367 203 0 (spComb 0 case1MRow_203 case1NPacked) = true := case1Product (cached tabU10 tabV5 tabS77 (by decide +kernel))

theorem case1NBound_204_ok : checkLimbBound 1009 367 (case1NPacked.getD 204 0) = true := case1Bound (by decide)
def case1MRow_204 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 204 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_204_bind : case1MRow_204 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 204 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_204_ok : checkLimbs 1009 367 204 0 (spComb 0 case1MRow_204 case1NPacked) = true := case1Product (cached tabU10 tabV8 tabS27 (by decide +kernel))

theorem case1NBound_205_ok : checkLimbBound 1009 367 (case1NPacked.getD 205 0) = true := case1Bound (by decide)
def case1MRow_205 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 205 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_205_bind : case1MRow_205 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 205 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_205_ok : checkLimbs 1009 367 205 0 (spComb 0 case1MRow_205 case1NPacked) = true := case1Product (cached tabU10 tabV9 tabS27 (by decide +kernel))

theorem case1NBound_206_ok : checkLimbBound 1009 367 (case1NPacked.getD 206 0) = true := case1Bound (by decide)
def case1MRow_206 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 206 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_206_bind : case1MRow_206 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 206 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_206_ok : checkLimbs 1009 367 206 0 (spComb 0 case1MRow_206 case1NPacked) = true := case1Product (cached tabU10 tabV9 tabS28 (by decide +kernel))

theorem case1NBound_207_ok : checkLimbBound 1009 367 (case1NPacked.getD 207 0) = true := case1Bound (by decide)
def case1MRow_207 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 207 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_207_bind : case1MRow_207 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 207 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_207_ok : checkLimbs 1009 367 207 0 (spComb 0 case1MRow_207 case1NPacked) = true := case1Product (cached tabU10 tabV10 tabS27 (by decide +kernel))

theorem case1NBound_208_ok : checkLimbBound 1009 367 (case1NPacked.getD 208 0) = true := case1Bound (by decide)
def case1MRow_208 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 208 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_208_bind : case1MRow_208 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 208 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_208_ok : checkLimbs 1009 367 208 0 (spComb 0 case1MRow_208 case1NPacked) = true := case1Product (cached tabU10 tabV10 tabS28 (by decide +kernel))

theorem case1NBound_209_ok : checkLimbBound 1009 367 (case1NPacked.getD 209 0) = true := case1Bound (by decide)
def case1MRow_209 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 209 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_209_bind : case1MRow_209 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 209 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_209_ok : checkLimbs 1009 367 209 0 (spComb 0 case1MRow_209 case1NPacked) = true := case1Product (cached tabU10 tabV10 tabS29 (by decide +kernel))

theorem case1NBound_210_ok : checkLimbBound 1009 367 (case1NPacked.getD 210 0) = true := case1Bound (by decide)
def case1MRow_210 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 210 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_210_bind : case1MRow_210 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 210 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_210_ok : checkLimbs 1009 367 210 0 (spComb 0 case1MRow_210 case1NPacked) = true := case1Product (cached tabU10 tabV11 tabS27 (by decide +kernel))

theorem case1NBound_211_ok : checkLimbBound 1009 367 (case1NPacked.getD 211 0) = true := case1Bound (by decide)
def case1MRow_211 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 211 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_211_bind : case1MRow_211 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 211 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_211_ok : checkLimbs 1009 367 211 0 (spComb 0 case1MRow_211 case1NPacked) = true := case1Product (cached tabU10 tabV11 tabS28 (by decide +kernel))

theorem case1NBound_212_ok : checkLimbBound 1009 367 (case1NPacked.getD 212 0) = true := case1Bound (by decide)
def case1MRow_212 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 212 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_212_bind : case1MRow_212 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 212 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_212_ok : checkLimbs 1009 367 212 0 (spComb 0 case1MRow_212 case1NPacked) = true := case1Product (cached tabU10 tabV11 tabS29 (by decide +kernel))

theorem case1NBound_213_ok : checkLimbBound 1009 367 (case1NPacked.getD 213 0) = true := case1Bound (by decide)
def case1MRow_213 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 213 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_213_bind : case1MRow_213 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 213 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_213_ok : checkLimbs 1009 367 213 0 (spComb 0 case1MRow_213 case1NPacked) = true := case1Product (cached tabU10 tabV11 tabS30 (by decide +kernel))

theorem case1NBound_214_ok : checkLimbBound 1009 367 (case1NPacked.getD 214 0) = true := case1Bound (by decide)
def case1MRow_214 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 214 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_214_bind : case1MRow_214 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 214 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_214_ok : checkLimbs 1009 367 214 0 (spComb 0 case1MRow_214 case1NPacked) = true := case1Product (cached tabU11 tabV4 tabS77 (by decide +kernel))

theorem case1NBound_215_ok : checkLimbBound 1009 367 (case1NPacked.getD 215 0) = true := case1Bound (by decide)
def case1MRow_215 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 215 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_215_bind : case1MRow_215 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 215 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_215_ok : checkLimbs 1009 367 215 0 (spComb 0 case1MRow_215 case1NPacked) = true := case1Product (cached tabU11 tabV4 tabS78 (by decide +kernel))

theorem case1NBound_216_ok : checkLimbBound 1009 367 (case1NPacked.getD 216 0) = true := case1Bound (by decide)
def case1MRow_216 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 216 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_216_bind : case1MRow_216 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 216 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_216_ok : checkLimbs 1009 367 216 0 (spComb 0 case1MRow_216 case1NPacked) = true := case1Product (cached tabU11 tabV9 tabS27 (by decide +kernel))

theorem case1NBound_217_ok : checkLimbBound 1009 367 (case1NPacked.getD 217 0) = true := case1Bound (by decide)
def case1MRow_217 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 217 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_217_bind : case1MRow_217 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 217 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_217_ok : checkLimbs 1009 367 217 0 (spComb 0 case1MRow_217 case1NPacked) = true := case1Product (cached tabU11 tabV10 tabS27 (by decide +kernel))

theorem case1NBound_218_ok : checkLimbBound 1009 367 (case1NPacked.getD 218 0) = true := case1Bound (by decide)
def case1MRow_218 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 218 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_218_bind : case1MRow_218 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 218 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_218_ok : checkLimbs 1009 367 218 0 (spComb 0 case1MRow_218 case1NPacked) = true := case1Product (cached tabU11 tabV10 tabS28 (by decide +kernel))

theorem case1NBound_219_ok : checkLimbBound 1009 367 (case1NPacked.getD 219 0) = true := case1Bound (by decide)
def case1MRow_219 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 219 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_219_bind : case1MRow_219 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 219 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_219_ok : checkLimbs 1009 367 219 0 (spComb 0 case1MRow_219 case1NPacked) = true := case1Product (cached tabU11 tabV11 tabS27 (by decide +kernel))

theorem case1NBound_220_ok : checkLimbBound 1009 367 (case1NPacked.getD 220 0) = true := case1Bound (by decide)
def case1MRow_220 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 220 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_220_bind : case1MRow_220 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 220 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_220_ok : checkLimbs 1009 367 220 0 (spComb 0 case1MRow_220 case1NPacked) = true := case1Product (cached tabU11 tabV11 tabS28 (by decide +kernel))

theorem case1NBound_221_ok : checkLimbBound 1009 367 (case1NPacked.getD 221 0) = true := case1Bound (by decide)
def case1MRow_221 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 221 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_221_bind : case1MRow_221 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 221 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_221_ok : checkLimbs 1009 367 221 0 (spComb 0 case1MRow_221 case1NPacked) = true := case1Product (cached tabU11 tabV11 tabS29 (by decide +kernel))

theorem case1NBound_222_ok : checkLimbBound 1009 367 (case1NPacked.getD 222 0) = true := case1Bound (by decide)
def case1MRow_222 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 222 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_222_bind : case1MRow_222 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 222 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_222_ok : checkLimbs 1009 367 222 0 (spComb 0 case1MRow_222 case1NPacked) = true := case1Product (cached tabU12 tabV4 tabS77 (by decide +kernel))

theorem case1NBound_223_ok : checkLimbBound 1009 367 (case1NPacked.getD 223 0) = true := case1Bound (by decide)
def case1MRow_223 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 223 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_223_bind : case1MRow_223 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 223 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_223_ok : checkLimbs 1009 367 223 0 (spComb 0 case1MRow_223 case1NPacked) = true := case1Product (cached tabU12 tabV10 tabS27 (by decide +kernel))

theorem case1NBound_224_ok : checkLimbBound 1009 367 (case1NPacked.getD 224 0) = true := case1Bound (by decide)
def case1MRow_224 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 224 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_224_bind : case1MRow_224 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 224 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_224_ok : checkLimbs 1009 367 224 0 (spComb 0 case1MRow_224 case1NPacked) = true := case1Product (cached tabU12 tabV11 tabS27 (by decide +kernel))

theorem case1NBound_225_ok : checkLimbBound 1009 367 (case1NPacked.getD 225 0) = true := case1Bound (by decide)
def case1MRow_225 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 225 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_225_bind : case1MRow_225 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 225 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_225_ok : checkLimbs 1009 367 225 0 (spComb 0 case1MRow_225 case1NPacked) = true := case1Product (cached tabU12 tabV11 tabS28 (by decide +kernel))

theorem case1NBound_226_ok : checkLimbBound 1009 367 (case1NPacked.getD 226 0) = true := case1Bound (by decide)
def case1MRow_226 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 226 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_226_bind : case1MRow_226 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 226 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_226_ok : checkLimbs 1009 367 226 0 (spComb 0 case1MRow_226 case1NPacked) = true := case1Product (cached tabU13 tabV11 tabS27 (by decide +kernel))

theorem case1NBound_227_ok : checkLimbBound 1009 367 (case1NPacked.getD 227 0) = true := case1Bound (by decide)
def case1MRow_227 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 227 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_227_bind : case1MRow_227 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 227 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_227_ok : checkLimbs 1009 367 227 0 (spComb 0 case1MRow_227 case1NPacked) = true := case1Product (cached tabU14 tabV4 tabS3 (by decide +kernel))

theorem case1NBound_228_ok : checkLimbBound 1009 367 (case1NPacked.getD 228 0) = true := case1Bound (by decide)
def case1MRow_228 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 228 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_228_bind : case1MRow_228 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 228 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_228_ok : checkLimbs 1009 367 228 0 (spComb 0 case1MRow_228 case1NPacked) = true := case1Product (cached tabU14 tabV4 tabS4 (by decide +kernel))

theorem case1NBound_229_ok : checkLimbBound 1009 367 (case1NPacked.getD 229 0) = true := case1Bound (by decide)
def case1MRow_229 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 229 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_229_bind : case1MRow_229 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 229 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_229_ok : checkLimbs 1009 367 229 0 (spComb 0 case1MRow_229 case1NPacked) = true := case1Product (cached tabU14 tabV4 tabS5 (by decide +kernel))

theorem case1NBound_230_ok : checkLimbBound 1009 367 (case1NPacked.getD 230 0) = true := case1Bound (by decide)
def case1MRow_230 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 230 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_230_bind : case1MRow_230 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 230 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_230_ok : checkLimbs 1009 367 230 0 (spComb 0 case1MRow_230 case1NPacked) = true := case1Product (cached tabU14 tabV4 tabS6 (by decide +kernel))

theorem case1NBound_231_ok : checkLimbBound 1009 367 (case1NPacked.getD 231 0) = true := case1Bound (by decide)
def case1MRow_231 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 231 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_231_bind : case1MRow_231 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 231 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_231_ok : checkLimbs 1009 367 231 0 (spComb 0 case1MRow_231 case1NPacked) = true := case1Product (cached tabU14 tabV4 tabS7 (by decide +kernel))

theorem case1NBound_232_ok : checkLimbBound 1009 367 (case1NPacked.getD 232 0) = true := case1Bound (by decide)
def case1MRow_232 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 232 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_232_bind : case1MRow_232 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 232 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_232_ok : checkLimbs 1009 367 232 0 (spComb 0 case1MRow_232 case1NPacked) = true := case1Product (cached tabU14 tabV4 tabS8 (by decide +kernel))

theorem case1NBound_233_ok : checkLimbBound 1009 367 (case1NPacked.getD 233 0) = true := case1Bound (by decide)
def case1MRow_233 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 233 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_233_bind : case1MRow_233 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 233 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_233_ok : checkLimbs 1009 367 233 0 (spComb 0 case1MRow_233 case1NPacked) = true := case1Product (cached tabU14 tabV4 tabS9 (by decide +kernel))

theorem case1NBound_234_ok : checkLimbBound 1009 367 (case1NPacked.getD 234 0) = true := case1Bound (by decide)
def case1MRow_234 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 234 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_234_bind : case1MRow_234 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 234 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_234_ok : checkLimbs 1009 367 234 0 (spComb 0 case1MRow_234 case1NPacked) = true := case1Product (cached tabU14 tabV4 tabS10 (by decide +kernel))

theorem case1NBound_235_ok : checkLimbBound 1009 367 (case1NPacked.getD 235 0) = true := case1Bound (by decide)
def case1MRow_235 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 235 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_235_bind : case1MRow_235 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 235 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_235_ok : checkLimbs 1009 367 235 0 (spComb 0 case1MRow_235 case1NPacked) = true := case1Product (cached tabU14 tabV4 tabS11 (by decide +kernel))

theorem case1NBound_236_ok : checkLimbBound 1009 367 (case1NPacked.getD 236 0) = true := case1Bound (by decide)
def case1MRow_236 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 236 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_236_bind : case1MRow_236 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 236 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_236_ok : checkLimbs 1009 367 236 0 (spComb 0 case1MRow_236 case1NPacked) = true := case1Product (cached tabU14 tabV5 tabS3 (by decide +kernel))

theorem case1NBound_237_ok : checkLimbBound 1009 367 (case1NPacked.getD 237 0) = true := case1Bound (by decide)
def case1MRow_237 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 237 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_237_bind : case1MRow_237 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 237 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_237_ok : checkLimbs 1009 367 237 0 (spComb 0 case1MRow_237 case1NPacked) = true := case1Product (cached tabU14 tabV5 tabS4 (by decide +kernel))

theorem case1NBound_238_ok : checkLimbBound 1009 367 (case1NPacked.getD 238 0) = true := case1Bound (by decide)
def case1MRow_238 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 238 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_238_bind : case1MRow_238 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 238 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_238_ok : checkLimbs 1009 367 238 0 (spComb 0 case1MRow_238 case1NPacked) = true := case1Product (cached tabU14 tabV5 tabS5 (by decide +kernel))

theorem case1NBound_239_ok : checkLimbBound 1009 367 (case1NPacked.getD 239 0) = true := case1Bound (by decide)
def case1MRow_239 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 239 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_239_bind : case1MRow_239 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 239 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_239_ok : checkLimbs 1009 367 239 0 (spComb 0 case1MRow_239 case1NPacked) = true := case1Product (cached tabU14 tabV5 tabS6 (by decide +kernel))

theorem case1NBound_240_ok : checkLimbBound 1009 367 (case1NPacked.getD 240 0) = true := case1Bound (by decide)
def case1MRow_240 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 240 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_240_bind : case1MRow_240 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 240 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_240_ok : checkLimbs 1009 367 240 0 (spComb 0 case1MRow_240 case1NPacked) = true := case1Product (cached tabU14 tabV5 tabS9 (by decide +kernel))

theorem case1NBound_241_ok : checkLimbBound 1009 367 (case1NPacked.getD 241 0) = true := case1Bound (by decide)
def case1MRow_241 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 241 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_241_bind : case1MRow_241 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 241 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_241_ok : checkLimbs 1009 367 241 0 (spComb 0 case1MRow_241 case1NPacked) = true := case1Product (cached tabU14 tabV5 tabS83 (by decide +kernel))

theorem case1NBound_242_ok : checkLimbBound 1009 367 (case1NPacked.getD 242 0) = true := case1Bound (by decide)
def case1MRow_242 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 242 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_242_bind : case1MRow_242 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 242 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_242_ok : checkLimbs 1009 367 242 0 (spComb 0 case1MRow_242 case1NPacked) = true := case1Product (cached tabU14 tabV6 tabS3 (by decide +kernel))

theorem case1NBound_243_ok : checkLimbBound 1009 367 (case1NPacked.getD 243 0) = true := case1Bound (by decide)
def case1MRow_243 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 243 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_243_bind : case1MRow_243 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 243 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_243_ok : checkLimbs 1009 367 243 0 (spComb 0 case1MRow_243 case1NPacked) = true := case1Product (cached tabU14 tabV6 tabS4 (by decide +kernel))

theorem case1NBound_244_ok : checkLimbBound 1009 367 (case1NPacked.getD 244 0) = true := case1Bound (by decide)
def case1MRow_244 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 244 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_244_bind : case1MRow_244 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 244 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_244_ok : checkLimbs 1009 367 244 0 (spComb 0 case1MRow_244 case1NPacked) = true := case1Product (cached tabU14 tabV6 tabS83 (by decide +kernel))

theorem case1NBound_245_ok : checkLimbBound 1009 367 (case1NPacked.getD 245 0) = true := case1Bound (by decide)
def case1MRow_245 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 245 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_245_bind : case1MRow_245 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 245 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_245_ok : checkLimbs 1009 367 245 0 (spComb 0 case1MRow_245 case1NPacked) = true := case1Product (cached tabU14 tabV6 tabS84 (by decide +kernel))

theorem case1NBound_246_ok : checkLimbBound 1009 367 (case1NPacked.getD 246 0) = true := case1Bound (by decide)
def case1MRow_246 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 246 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_246_bind : case1MRow_246 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 246 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_246_ok : checkLimbs 1009 367 246 0 (spComb 0 case1MRow_246 case1NPacked) = true := case1Product (cached tabU14 tabV7 tabS83 (by decide +kernel))

theorem case1NBound_247_ok : checkLimbBound 1009 367 (case1NPacked.getD 247 0) = true := case1Bound (by decide)
def case1MRow_247 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 247 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_247_bind : case1MRow_247 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 247 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_247_ok : checkLimbs 1009 367 247 0 (spComb 0 case1MRow_247 case1NPacked) = true := case1Product (cached tabU14 tabV7 tabS84 (by decide +kernel))

end Conjectures.Erdos.P931
