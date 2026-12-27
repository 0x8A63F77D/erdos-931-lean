module
public import Erdos931.FiveThree.Case11.FiveThreeCase11Data

@[expose] public section

namespace Conjectures.Erdos.P931
open Packed53.Width30

def case11MRow_174 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 174 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_174_bind : case11MRow_174 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 174 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_174_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 174 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_174_ok : checkLimbsB 30 1073741824 1009 343 174 0 (spComb 0 case11MRow_174 case11NPacked) = true := case11Product (cached tabU10 tabV1 tabS77 (by decide +kernel))

def case11MRow_175 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 175 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_175_bind : case11MRow_175 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 175 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_175_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 175 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_175_ok : checkLimbsB 30 1073741824 1009 343 175 0 (spComb 0 case11MRow_175 case11NPacked) = true := case11Product (cached tabU10 tabV1 tabS27 (by decide +kernel))

def case11MRow_176 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 176 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_176_bind : case11MRow_176 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 176 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_176_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 176 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_176_ok : checkLimbsB 30 1073741824 1009 343 176 0 (spComb 0 case11MRow_176 case11NPacked) = true := case11Product (cached tabU10 tabV1 tabS28 (by decide +kernel))

def case11MRow_177 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 177 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_177_bind : case11MRow_177 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 177 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_177_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 177 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_177_ok : checkLimbsB 30 1073741824 1009 343 177 0 (spComb 0 case11MRow_177 case11NPacked) = true := case11Product (cached tabU10 tabV2 tabS27 (by decide +kernel))

def case11MRow_178 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 178 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_178_bind : case11MRow_178 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 178 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_178_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 178 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_178_ok : checkLimbsB 30 1073741824 1009 343 178 0 (spComb 0 case11MRow_178 case11NPacked) = true := case11Product (cached tabU10 tabV2 tabS28 (by decide +kernel))

def case11MRow_179 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 179 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_179_bind : case11MRow_179 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 179 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_179_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 179 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_179_ok : checkLimbsB 30 1073741824 1009 343 179 0 (spComb 0 case11MRow_179 case11NPacked) = true := case11Product (cached tabU10 tabV2 tabS29 (by decide +kernel))

def case11MRow_180 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 180 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_180_bind : case11MRow_180 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 180 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_180_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 180 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_180_ok : checkLimbsB 30 1073741824 1009 343 180 0 (spComb 0 case11MRow_180 case11NPacked) = true := case11Product (cached tabU10 tabV3 tabS27 (by decide +kernel))

def case11MRow_181 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 181 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_181_bind : case11MRow_181 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 181 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_181_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 181 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_181_ok : checkLimbsB 30 1073741824 1009 343 181 0 (spComb 0 case11MRow_181 case11NPacked) = true := case11Product (cached tabU10 tabV3 tabS28 (by decide +kernel))

def case11MRow_182 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 182 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_182_bind : case11MRow_182 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 182 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_182_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 182 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_182_ok : checkLimbsB 30 1073741824 1009 343 182 0 (spComb 0 case11MRow_182 case11NPacked) = true := case11Product (cached tabU10 tabV3 tabS29 (by decide +kernel))

def case11MRow_183 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 183 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_183_bind : case11MRow_183 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 183 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_183_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 183 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_183_ok : checkLimbsB 30 1073741824 1009 343 183 0 (spComb 0 case11MRow_183 case11NPacked) = true := case11Product (cached tabU10 tabV3 tabS30 (by decide +kernel))

def case11MRow_184 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 184 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_184_bind : case11MRow_184 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 184 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_184_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 184 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_184_ok : checkLimbsB 30 1073741824 1009 343 184 0 (spComb 0 case11MRow_184 case11NPacked) = true := case11Product (cached tabU10 tabV3 tabS17 (by decide +kernel))

def case11MRow_185 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 185 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_185_bind : case11MRow_185 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 185 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_185_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 185 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_185_ok : checkLimbsB 30 1073741824 1009 343 185 0 (spComb 0 case11MRow_185 case11NPacked) = true := case11Product (cached tabU10 tabV3 tabS18 (by decide +kernel))

def case11MRow_186 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 186 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_186_bind : case11MRow_186 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 186 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_186_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 186 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_186_ok : checkLimbsB 30 1073741824 1009 343 186 0 (spComb 0 case11MRow_186 case11NPacked) = true := case11Product (cached tabU11 tabV0 tabS77 (by decide +kernel))

def case11MRow_187 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 187 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_187_bind : case11MRow_187 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 187 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_187_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 187 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_187_ok : checkLimbsB 30 1073741824 1009 343 187 0 (spComb 0 case11MRow_187 case11NPacked) = true := case11Product (cached tabU11 tabV0 tabS78 (by decide +kernel))

def case11MRow_188 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 188 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_188_bind : case11MRow_188 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 188 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_188_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 188 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_188_ok : checkLimbsB 30 1073741824 1009 343 188 0 (spComb 0 case11MRow_188 case11NPacked) = true := case11Product (cached tabU11 tabV1 tabS27 (by decide +kernel))

def case11MRow_189 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 189 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_189_bind : case11MRow_189 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 189 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_189_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 189 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_189_ok : checkLimbsB 30 1073741824 1009 343 189 0 (spComb 0 case11MRow_189 case11NPacked) = true := case11Product (cached tabU11 tabV2 tabS27 (by decide +kernel))

def case11MRow_190 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 190 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_190_bind : case11MRow_190 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 190 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_190_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 190 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_190_ok : checkLimbsB 30 1073741824 1009 343 190 0 (spComb 0 case11MRow_190 case11NPacked) = true := case11Product (cached tabU11 tabV2 tabS28 (by decide +kernel))

def case11MRow_191 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 191 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_191_bind : case11MRow_191 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 191 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_191_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 191 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_191_ok : checkLimbsB 30 1073741824 1009 343 191 0 (spComb 0 case11MRow_191 case11NPacked) = true := case11Product (cached tabU11 tabV3 tabS27 (by decide +kernel))

def case11MRow_192 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 192 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_192_bind : case11MRow_192 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 192 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_192_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 192 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_192_ok : checkLimbsB 30 1073741824 1009 343 192 0 (spComb 0 case11MRow_192 case11NPacked) = true := case11Product (cached tabU11 tabV3 tabS28 (by decide +kernel))

def case11MRow_193 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 193 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_193_bind : case11MRow_193 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 193 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_193_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 193 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_193_ok : checkLimbsB 30 1073741824 1009 343 193 0 (spComb 0 case11MRow_193 case11NPacked) = true := case11Product (cached tabU11 tabV3 tabS29 (by decide +kernel))

def case11MRow_194 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 194 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_194_bind : case11MRow_194 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 194 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_194_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 194 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_194_ok : checkLimbsB 30 1073741824 1009 343 194 0 (spComb 0 case11MRow_194 case11NPacked) = true := case11Product (cached tabU11 tabV3 tabS17 (by decide +kernel))

def case11MRow_195 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 195 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_195_bind : case11MRow_195 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 195 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_195_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 195 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_195_ok : checkLimbsB 30 1073741824 1009 343 195 0 (spComb 0 case11MRow_195 case11NPacked) = true := case11Product (cached tabU12 tabV0 tabS77 (by decide +kernel))

def case11MRow_196 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 196 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_196_bind : case11MRow_196 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 196 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_196_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 196 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_196_ok : checkLimbsB 30 1073741824 1009 343 196 0 (spComb 0 case11MRow_196 case11NPacked) = true := case11Product (cached tabU12 tabV2 tabS27 (by decide +kernel))

def case11MRow_197 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 197 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_197_bind : case11MRow_197 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 197 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_197_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 197 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_197_ok : checkLimbsB 30 1073741824 1009 343 197 0 (spComb 0 case11MRow_197 case11NPacked) = true := case11Product (cached tabU12 tabV3 tabS27 (by decide +kernel))

def case11MRow_198 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 198 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_198_bind : case11MRow_198 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 198 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_198_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 198 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_198_ok : checkLimbsB 30 1073741824 1009 343 198 0 (spComb 0 case11MRow_198 case11NPacked) = true := case11Product (cached tabU12 tabV3 tabS28 (by decide +kernel))

def case11MRow_199 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 199 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_199_bind : case11MRow_199 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 199 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_199_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 199 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_199_ok : checkLimbsB 30 1073741824 1009 343 199 0 (spComb 0 case11MRow_199 case11NPacked) = true := case11Product (cached tabU13 tabV3 tabS27 (by decide +kernel))

def case11MRow_200 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 200 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_200_bind : case11MRow_200 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 200 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_200_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 200 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_200_ok : checkLimbsB 30 1073741824 1009 343 200 0 (spComb 0 case11MRow_200 case11NPacked) = true := case11Product (cached tabU14 tabV0 tabS3 (by decide +kernel))

def case11MRow_201 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 201 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_201_bind : case11MRow_201 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 201 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_201_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 201 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_201_ok : checkLimbsB 30 1073741824 1009 343 201 0 (spComb 0 case11MRow_201 case11NPacked) = true := case11Product (cached tabU14 tabV0 tabS4 (by decide +kernel))

def case11MRow_202 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 202 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_202_bind : case11MRow_202 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 202 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_202_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 202 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_202_ok : checkLimbsB 30 1073741824 1009 343 202 0 (spComb 0 case11MRow_202 case11NPacked) = true := case11Product (cached tabU14 tabV0 tabS5 (by decide +kernel))

def case11MRow_203 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 203 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_203_bind : case11MRow_203 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 203 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_203_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 203 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_203_ok : checkLimbsB 30 1073741824 1009 343 203 0 (spComb 0 case11MRow_203 case11NPacked) = true := case11Product (cached tabU14 tabV0 tabS6 (by decide +kernel))

def case11MRow_204 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 204 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_204_bind : case11MRow_204 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 204 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_204_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 204 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_204_ok : checkLimbsB 30 1073741824 1009 343 204 0 (spComb 0 case11MRow_204 case11NPacked) = true := case11Product (cached tabU14 tabV0 tabS7 (by decide +kernel))

def case11MRow_205 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 205 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_205_bind : case11MRow_205 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 205 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_205_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 205 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_205_ok : checkLimbsB 30 1073741824 1009 343 205 0 (spComb 0 case11MRow_205 case11NPacked) = true := case11Product (cached tabU14 tabV0 tabS8 (by decide +kernel))

def case11MRow_206 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 206 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_206_bind : case11MRow_206 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 206 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_206_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 206 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_206_ok : checkLimbsB 30 1073741824 1009 343 206 0 (spComb 0 case11MRow_206 case11NPacked) = true := case11Product (cached tabU14 tabV0 tabS0 (by decide +kernel))

def case11MRow_207 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 207 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_207_bind : case11MRow_207 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 207 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_207_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 207 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_207_ok : checkLimbsB 30 1073741824 1009 343 207 0 (spComb 0 case11MRow_207 case11NPacked) = true := case11Product (cached tabU14 tabV0 tabS1 (by decide +kernel))

def case11MRow_208 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 208 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_208_bind : case11MRow_208 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 208 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_208_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 208 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_208_ok : checkLimbsB 30 1073741824 1009 343 208 0 (spComb 0 case11MRow_208 case11NPacked) = true := case11Product (cached tabU14 tabV0 tabS2 (by decide +kernel))

def case11MRow_209 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 209 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_209_bind : case11MRow_209 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 209 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_209_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 209 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_209_ok : checkLimbsB 30 1073741824 1009 343 209 0 (spComb 0 case11MRow_209 case11NPacked) = true := case11Product (cached tabU14 tabV0 tabS83 (by decide +kernel))

def case11MRow_210 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 210 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_210_bind : case11MRow_210 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 210 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_210_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 210 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_210_ok : checkLimbsB 30 1073741824 1009 343 210 0 (spComb 0 case11MRow_210 case11NPacked) = true := case11Product (cached tabU14 tabV0 tabS84 (by decide +kernel))

def case11MRow_211 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 211 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_211_bind : case11MRow_211 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 211 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_211_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 211 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_211_ok : checkLimbsB 30 1073741824 1009 343 211 0 (spComb 0 case11MRow_211 case11NPacked) = true := case11Product (cached tabU14 tabV0 tabS85 (by decide +kernel))

def case11MRow_212 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 212 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_212_bind : case11MRow_212 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 212 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_212_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 212 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_212_ok : checkLimbsB 30 1073741824 1009 343 212 0 (spComb 0 case11MRow_212 case11NPacked) = true := case11Product (cached tabU14 tabV0 tabS86 (by decide +kernel))

def case11MRow_213 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 213 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_213_bind : case11MRow_213 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 213 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_213_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 213 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_213_ok : checkLimbsB 30 1073741824 1009 343 213 0 (spComb 0 case11MRow_213 case11NPacked) = true := case11Product (cached tabU14 tabV1 tabS3 (by decide +kernel))

def case11MRow_214 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 214 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_214_bind : case11MRow_214 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 214 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_214_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 214 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_214_ok : checkLimbsB 30 1073741824 1009 343 214 0 (spComb 0 case11MRow_214 case11NPacked) = true := case11Product (cached tabU14 tabV1 tabS4 (by decide +kernel))

def case11MRow_215 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 215 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_215_bind : case11MRow_215 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 215 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_215_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 215 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_215_ok : checkLimbsB 30 1073741824 1009 343 215 0 (spComb 0 case11MRow_215 case11NPacked) = true := case11Product (cached tabU14 tabV1 tabS5 (by decide +kernel))

def case11MRow_216 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 216 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_216_bind : case11MRow_216 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 216 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_216_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 216 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_216_ok : checkLimbsB 30 1073741824 1009 343 216 0 (spComb 0 case11MRow_216 case11NPacked) = true := case11Product (cached tabU14 tabV1 tabS6 (by decide +kernel))

def case11MRow_217 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 217 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_217_bind : case11MRow_217 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 217 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_217_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 217 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_217_ok : checkLimbsB 30 1073741824 1009 343 217 0 (spComb 0 case11MRow_217 case11NPacked) = true := case11Product (cached tabU14 tabV1 tabS83 (by decide +kernel))

def case11MRow_218 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 218 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_218_bind : case11MRow_218 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 218 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_218_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 218 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_218_ok : checkLimbsB 30 1073741824 1009 343 218 0 (spComb 0 case11MRow_218 case11NPacked) = true := case11Product (cached tabU14 tabV1 tabS84 (by decide +kernel))

def case11MRow_219 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 219 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_219_bind : case11MRow_219 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 219 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_219_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 219 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_219_ok : checkLimbsB 30 1073741824 1009 343 219 0 (spComb 0 case11MRow_219 case11NPacked) = true := case11Product (cached tabU14 tabV1 tabS85 (by decide +kernel))

def case11MRow_220 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 220 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_220_bind : case11MRow_220 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 220 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_220_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 220 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_220_ok : checkLimbsB 30 1073741824 1009 343 220 0 (spComb 0 case11MRow_220 case11NPacked) = true := case11Product (cached tabU14 tabV1 tabS86 (by decide +kernel))

def case11MRow_221 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 221 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_221_bind : case11MRow_221 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 221 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_221_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 221 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_221_ok : checkLimbsB 30 1073741824 1009 343 221 0 (spComb 0 case11MRow_221 case11NPacked) = true := case11Product (cached tabU14 tabV1 tabS87 (by decide +kernel))

def case11MRow_222 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 222 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_222_bind : case11MRow_222 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 222 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_222_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 222 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_222_ok : checkLimbsB 30 1073741824 1009 343 222 0 (spComb 0 case11MRow_222 case11NPacked) = true := case11Product (cached tabU14 tabV1 tabS90 (by decide +kernel))

def case11MRow_223 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 223 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_223_bind : case11MRow_223 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 223 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_223_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 223 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_223_ok : checkLimbsB 30 1073741824 1009 343 223 0 (spComb 0 case11MRow_223 case11NPacked) = true := case11Product (cached tabU14 tabV2 tabS3 (by decide +kernel))

def case11MRow_224 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 224 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_224_bind : case11MRow_224 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 224 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_224_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 224 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_224_ok : checkLimbsB 30 1073741824 1009 343 224 0 (spComb 0 case11MRow_224 case11NPacked) = true := case11Product (cached tabU14 tabV2 tabS4 (by decide +kernel))

def case11MRow_225 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 225 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_225_bind : case11MRow_225 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 225 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_225_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 225 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_225_ok : checkLimbsB 30 1073741824 1009 343 225 0 (spComb 0 case11MRow_225 case11NPacked) = true := case11Product (cached tabU14 tabV2 tabS83 (by decide +kernel))

def case11MRow_226 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 226 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_226_bind : case11MRow_226 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 226 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_226_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 226 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_226_ok : checkLimbsB 30 1073741824 1009 343 226 0 (spComb 0 case11MRow_226 case11NPacked) = true := case11Product (cached tabU14 tabV2 tabS84 (by decide +kernel))

def case11MRow_227 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 227 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_227_bind : case11MRow_227 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 227 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_227_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 227 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_227_ok : checkLimbsB 30 1073741824 1009 343 227 0 (spComb 0 case11MRow_227 case11NPacked) = true := case11Product (cached tabU14 tabV2 tabS85 (by decide +kernel))

def case11MRow_228 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 228 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_228_bind : case11MRow_228 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 228 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_228_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 228 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_228_ok : checkLimbsB 30 1073741824 1009 343 228 0 (spComb 0 case11MRow_228 case11NPacked) = true := case11Product (cached tabU14 tabV2 tabS86 (by decide +kernel))

def case11MRow_229 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 229 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_229_bind : case11MRow_229 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 229 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_229_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 229 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_229_ok : checkLimbsB 30 1073741824 1009 343 229 0 (spComb 0 case11MRow_229 case11NPacked) = true := case11Product (cached tabU14 tabV2 tabS87 (by decide +kernel))

def case11MRow_230 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 230 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_230_bind : case11MRow_230 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 230 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_230_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 230 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_230_ok : checkLimbsB 30 1073741824 1009 343 230 0 (spComb 0 case11MRow_230 case11NPacked) = true := case11Product (cached tabU14 tabV2 tabS88 (by decide +kernel))

def case11MRow_231 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 231 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_231_bind : case11MRow_231 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 231 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_231_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 231 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_231_ok : checkLimbsB 30 1073741824 1009 343 231 0 (spComb 0 case11MRow_231 case11NPacked) = true := case11Product (cached tabU14 tabV2 tabS90 (by decide +kernel))

end Conjectures.Erdos.P931
