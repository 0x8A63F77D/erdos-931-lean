module
public import Erdos931.FiveThree.Case11.FiveThreeCase11Data

@[expose] public section

namespace Conjectures.Erdos.P931
open Packed53.Width30

def case11MRow_232 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 232 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_232_bind : case11MRow_232 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 232 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_232_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 232 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_232_ok : checkLimbsB 30 1073741824 1009 343 232 0 (spComb 0 case11MRow_232 case11NPacked) = true := case11Product (cached tabU14 tabV2 tabS91 (by decide +kernel))

def case11MRow_233 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 233 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_233_bind : case11MRow_233 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 233 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_233_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 233 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_233_ok : checkLimbsB 30 1073741824 1009 343 233 0 (spComb 0 case11MRow_233 case11NPacked) = true := case11Product (cached tabU14 tabV2 tabS92 (by decide +kernel))

def case11MRow_234 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 234 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_234_bind : case11MRow_234 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 234 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_234_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 234 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_234_ok : checkLimbsB 30 1073741824 1009 343 234 0 (spComb 0 case11MRow_234 case11NPacked) = true := case11Product (cached tabU14 tabV3 tabS42 (by decide +kernel))

def case11MRow_235 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 235 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_235_bind : case11MRow_235 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 235 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_235_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 235 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_235_ok : checkLimbsB 30 1073741824 1009 343 235 0 (spComb 0 case11MRow_235 case11NPacked) = true := case11Product (cached tabU14 tabV3 tabS43 (by decide +kernel))

def case11MRow_236 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 236 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_236_bind : case11MRow_236 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 236 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_236_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 236 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_236_ok : checkLimbsB 30 1073741824 1009 343 236 0 (spComb 0 case11MRow_236 case11NPacked) = true := case11Product (cached tabU14 tabV3 tabS44 (by decide +kernel))

def case11MRow_237 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 237 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_237_bind : case11MRow_237 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 237 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_237_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 237 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_237_ok : checkLimbsB 30 1073741824 1009 343 237 0 (spComb 0 case11MRow_237 case11NPacked) = true := case11Product (cached tabU14 tabV3 tabS45 (by decide +kernel))

def case11MRow_238 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 238 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_238_bind : case11MRow_238 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 238 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_238_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 238 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_238_ok : checkLimbsB 30 1073741824 1009 343 238 0 (spComb 0 case11MRow_238 case11NPacked) = true := case11Product (cached tabU14 tabV3 tabS46 (by decide +kernel))

def case11MRow_239 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 239 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_239_bind : case11MRow_239 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 239 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_239_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 239 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_239_ok : checkLimbsB 30 1073741824 1009 343 239 0 (spComb 0 case11MRow_239 case11NPacked) = true := case11Product (cached tabU14 tabV3 tabS47 (by decide +kernel))

def case11MRow_240 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 240 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_240_bind : case11MRow_240 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 240 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_240_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 240 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_240_ok : checkLimbsB 30 1073741824 1009 343 240 0 (spComb 0 case11MRow_240 case11NPacked) = true := case11Product (cached tabU14 tabV3 tabS48 (by decide +kernel))

def case11MRow_241 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 241 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_241_bind : case11MRow_241 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 241 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_241_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 241 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_241_ok : checkLimbsB 30 1073741824 1009 343 241 0 (spComb 0 case11MRow_241 case11NPacked) = true := case11Product (cached tabU14 tabV3 tabS49 (by decide +kernel))

def case11MRow_242 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 242 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_242_bind : case11MRow_242 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 242 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_242_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 242 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_242_ok : checkLimbsB 30 1073741824 1009 343 242 0 (spComb 0 case11MRow_242 case11NPacked) = true := case11Product (cached tabU14 tabV3 tabS50 (by decide +kernel))

def case11MRow_243 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 243 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_243_bind : case11MRow_243 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 243 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_243_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 243 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_243_ok : checkLimbsB 30 1073741824 1009 343 243 0 (spComb 0 case11MRow_243 case11NPacked) = true := case11Product (cached tabU14 tabV3 tabS51 (by decide +kernel))

def case11MRow_244 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 244 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_244_bind : case11MRow_244 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 244 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_244_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 244 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_244_ok : checkLimbsB 30 1073741824 1009 343 244 0 (spComb 0 case11MRow_244 case11NPacked) = true := case11Product (cached tabU14 tabV3 tabS52 (by decide +kernel))

def case11MRow_245 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 245 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_245_bind : case11MRow_245 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 245 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_245_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 245 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_245_ok : checkLimbsB 30 1073741824 1009 343 245 0 (spComb 0 case11MRow_245 case11NPacked) = true := case11Product (cached tabU14 tabV3 tabS53 (by decide +kernel))

def case11MRow_246 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 246 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_246_bind : case11MRow_246 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 246 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_246_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 246 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_246_ok : checkLimbsB 30 1073741824 1009 343 246 0 (spComb 0 case11MRow_246 case11NPacked) = true := case11Product (cached tabU14 tabV3 tabS54 (by decide +kernel))

def case11MRow_247 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 247 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_247_bind : case11MRow_247 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 247 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_247_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 247 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_247_ok : checkLimbsB 30 1073741824 1009 343 247 0 (spComb 0 case11MRow_247 case11NPacked) = true := case11Product (cached tabU14 tabV3 tabS55 (by decide +kernel))

def case11MRow_248 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 248 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_248_bind : case11MRow_248 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 248 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_248_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 248 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_248_ok : checkLimbsB 30 1073741824 1009 343 248 0 (spComb 0 case11MRow_248 case11NPacked) = true := case11Product (cached tabU14 tabV3 tabS56 (by decide +kernel))

def case11MRow_249 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 249 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_249_bind : case11MRow_249 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 249 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_249_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 249 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_249_ok : checkLimbsB 30 1073741824 1009 343 249 0 (spComb 0 case11MRow_249 case11NPacked) = true := case11Product (cached tabU14 tabV3 tabS57 (by decide +kernel))

def case11MRow_250 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 250 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_250_bind : case11MRow_250 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 250 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_250_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 250 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_250_ok : checkLimbsB 30 1073741824 1009 343 250 0 (spComb 0 case11MRow_250 case11NPacked) = true := case11Product (cached tabU15 tabV0 tabS3 (by decide +kernel))

def case11MRow_251 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 251 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_251_bind : case11MRow_251 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 251 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_251_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 251 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_251_ok : checkLimbsB 30 1073741824 1009 343 251 0 (spComb 0 case11MRow_251 case11NPacked) = true := case11Product (cached tabU15 tabV0 tabS4 (by decide +kernel))

def case11MRow_252 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 252 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_252_bind : case11MRow_252 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 252 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_252_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 252 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_252_ok : checkLimbsB 30 1073741824 1009 343 252 0 (spComb 0 case11MRow_252 case11NPacked) = true := case11Product (cached tabU15 tabV0 tabS5 (by decide +kernel))

def case11MRow_253 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 253 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_253_bind : case11MRow_253 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 253 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_253_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 253 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_253_ok : checkLimbsB 30 1073741824 1009 343 253 0 (spComb 0 case11MRow_253 case11NPacked) = true := case11Product (cached tabU15 tabV0 tabS6 (by decide +kernel))

def case11MRow_254 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 254 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_254_bind : case11MRow_254 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 254 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_254_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 254 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_254_ok : checkLimbsB 30 1073741824 1009 343 254 0 (spComb 0 case11MRow_254 case11NPacked) = true := case11Product (cached tabU15 tabV0 tabS7 (by decide +kernel))

def case11MRow_255 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 255 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_255_bind : case11MRow_255 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 255 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_255_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 255 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_255_ok : checkLimbsB 30 1073741824 1009 343 255 0 (spComb 0 case11MRow_255 case11NPacked) = true := case11Product (cached tabU15 tabV0 tabS0 (by decide +kernel))

def case11MRow_256 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 256 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_256_bind : case11MRow_256 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 256 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_256_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 256 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_256_ok : checkLimbsB 30 1073741824 1009 343 256 0 (spComb 0 case11MRow_256 case11NPacked) = true := case11Product (cached tabU15 tabV0 tabS1 (by decide +kernel))

def case11MRow_257 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 257 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_257_bind : case11MRow_257 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 257 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_257_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 257 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_257_ok : checkLimbsB 30 1073741824 1009 343 257 0 (spComb 0 case11MRow_257 case11NPacked) = true := case11Product (cached tabU15 tabV0 tabS83 (by decide +kernel))

def case11MRow_258 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 258 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_258_bind : case11MRow_258 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 258 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_258_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 258 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_258_ok : checkLimbsB 30 1073741824 1009 343 258 0 (spComb 0 case11MRow_258 case11NPacked) = true := case11Product (cached tabU15 tabV0 tabS84 (by decide +kernel))

def case11MRow_259 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 259 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_259_bind : case11MRow_259 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 259 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_259_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 259 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_259_ok : checkLimbsB 30 1073741824 1009 343 259 0 (spComb 0 case11MRow_259 case11NPacked) = true := case11Product (cached tabU15 tabV0 tabS85 (by decide +kernel))

def case11MRow_260 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 260 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_260_bind : case11MRow_260 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 260 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_260_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 260 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_260_ok : checkLimbsB 30 1073741824 1009 343 260 0 (spComb 0 case11MRow_260 case11NPacked) = true := case11Product (cached tabU15 tabV1 tabS3 (by decide +kernel))

def case11MRow_261 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 261 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_261_bind : case11MRow_261 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 261 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_261_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 261 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_261_ok : checkLimbsB 30 1073741824 1009 343 261 0 (spComb 0 case11MRow_261 case11NPacked) = true := case11Product (cached tabU15 tabV1 tabS4 (by decide +kernel))

def case11MRow_262 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 262 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_262_bind : case11MRow_262 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 262 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_262_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 262 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_262_ok : checkLimbsB 30 1073741824 1009 343 262 0 (spComb 0 case11MRow_262 case11NPacked) = true := case11Product (cached tabU15 tabV1 tabS5 (by decide +kernel))

def case11MRow_263 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 263 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_263_bind : case11MRow_263 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 263 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_263_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 263 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_263_ok : checkLimbsB 30 1073741824 1009 343 263 0 (spComb 0 case11MRow_263 case11NPacked) = true := case11Product (cached tabU15 tabV1 tabS83 (by decide +kernel))

def case11MRow_264 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 264 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_264_bind : case11MRow_264 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 264 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_264_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 264 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_264_ok : checkLimbsB 30 1073741824 1009 343 264 0 (spComb 0 case11MRow_264 case11NPacked) = true := case11Product (cached tabU15 tabV1 tabS84 (by decide +kernel))

def case11MRow_265 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 265 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_265_bind : case11MRow_265 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 265 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_265_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 265 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_265_ok : checkLimbsB 30 1073741824 1009 343 265 0 (spComb 0 case11MRow_265 case11NPacked) = true := case11Product (cached tabU15 tabV1 tabS85 (by decide +kernel))

def case11MRow_266 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 266 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_266_bind : case11MRow_266 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 266 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_266_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 266 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_266_ok : checkLimbsB 30 1073741824 1009 343 266 0 (spComb 0 case11MRow_266 case11NPacked) = true := case11Product (cached tabU15 tabV1 tabS86 (by decide +kernel))

def case11MRow_267 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 267 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_267_bind : case11MRow_267 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 267 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_267_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 267 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_267_ok : checkLimbsB 30 1073741824 1009 343 267 0 (spComb 0 case11MRow_267 case11NPacked) = true := case11Product (cached tabU15 tabV2 tabS3 (by decide +kernel))

def case11MRow_268 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 268 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_268_bind : case11MRow_268 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 268 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_268_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 268 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_268_ok : checkLimbsB 30 1073741824 1009 343 268 0 (spComb 0 case11MRow_268 case11NPacked) = true := case11Product (cached tabU15 tabV2 tabS83 (by decide +kernel))

def case11MRow_269 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 269 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_269_bind : case11MRow_269 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 269 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_269_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 269 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_269_ok : checkLimbsB 30 1073741824 1009 343 269 0 (spComb 0 case11MRow_269 case11NPacked) = true := case11Product (cached tabU15 tabV2 tabS84 (by decide +kernel))

def case11MRow_270 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_270_bind : case11MRow_270 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_270_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 270 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_270_ok : checkLimbsB 30 1073741824 1009 343 270 0 (spComb 0 case11MRow_270 case11NPacked) = true := case11Product (cached tabU15 tabV2 tabS85 (by decide +kernel))

def case11MRow_271 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_271_bind : case11MRow_271 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_271_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 271 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_271_ok : checkLimbsB 30 1073741824 1009 343 271 0 (spComb 0 case11MRow_271 case11NPacked) = true := case11Product (cached tabU15 tabV2 tabS86 (by decide +kernel))

def case11MRow_272 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_272_bind : case11MRow_272 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_272_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 272 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_272_ok : checkLimbsB 30 1073741824 1009 343 272 0 (spComb 0 case11MRow_272 case11NPacked) = true := case11Product (cached tabU15 tabV2 tabS87 (by decide +kernel))

def case11MRow_273 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_273_bind : case11MRow_273 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_273_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 273 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_273_ok : checkLimbsB 30 1073741824 1009 343 273 0 (spComb 0 case11MRow_273 case11NPacked) = true := case11Product (cached tabU15 tabV2 tabS90 (by decide +kernel))

def case11MRow_274 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_274_bind : case11MRow_274 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_274_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 274 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_274_ok : checkLimbsB 30 1073741824 1009 343 274 0 (spComb 0 case11MRow_274 case11NPacked) = true := case11Product (cached tabU15 tabV2 tabS91 (by decide +kernel))

def case11MRow_275 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_275_bind : case11MRow_275 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_275_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 275 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_275_ok : checkLimbsB 30 1073741824 1009 343 275 0 (spComb 0 case11MRow_275 case11NPacked) = true := case11Product (cached tabU15 tabV3 tabS83 (by decide +kernel))

def case11MRow_276 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_276_bind : case11MRow_276 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_276_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 276 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_276_ok : checkLimbsB 30 1073741824 1009 343 276 0 (spComb 0 case11MRow_276 case11NPacked) = true := case11Product (cached tabU15 tabV3 tabS84 (by decide +kernel))

def case11MRow_277 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_277_bind : case11MRow_277 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_277_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 277 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_277_ok : checkLimbsB 30 1073741824 1009 343 277 0 (spComb 0 case11MRow_277 case11NPacked) = true := case11Product (cached tabU15 tabV3 tabS85 (by decide +kernel))

def case11MRow_278 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_278_bind : case11MRow_278 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_278_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 278 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_278_ok : checkLimbsB 30 1073741824 1009 343 278 0 (spComb 0 case11MRow_278 case11NPacked) = true := case11Product (cached tabU15 tabV3 tabS86 (by decide +kernel))

def case11MRow_279 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_279_bind : case11MRow_279 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_279_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 279 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_279_ok : checkLimbsB 30 1073741824 1009 343 279 0 (spComb 0 case11MRow_279 case11NPacked) = true := case11Product (cached tabU15 tabV3 tabS87 (by decide +kernel))

def case11MRow_280 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_280_bind : case11MRow_280 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_280_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 280 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_280_ok : checkLimbsB 30 1073741824 1009 343 280 0 (spComb 0 case11MRow_280 case11NPacked) = true := case11Product (cached tabU15 tabV3 tabS88 (by decide +kernel))

def case11MRow_281 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_281_bind : case11MRow_281 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_281_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 281 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_281_ok : checkLimbsB 30 1073741824 1009 343 281 0 (spComb 0 case11MRow_281 case11NPacked) = true := case11Product (cached tabU15 tabV3 tabS90 (by decide +kernel))

def case11MRow_282 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_282_bind : case11MRow_282 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_282_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 282 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_282_ok : checkLimbsB 30 1073741824 1009 343 282 0 (spComb 0 case11MRow_282 case11NPacked) = true := case11Product (cached tabU15 tabV3 tabS91 (by decide +kernel))

def case11MRow_283 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_283_bind : case11MRow_283 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_283_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 283 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_283_ok : checkLimbsB 30 1073741824 1009 343 283 0 (spComb 0 case11MRow_283 case11NPacked) = true := case11Product (cached tabU15 tabV3 tabS92 (by decide +kernel))

def case11MRow_284 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_284_bind : case11MRow_284 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_284_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 284 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_284_ok : checkLimbsB 30 1073741824 1009 343 284 0 (spComb 0 case11MRow_284 case11NPacked) = true := case11Product (cached tabU15 tabV3 tabS93 (by decide +kernel))

def case11MRow_285 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_285_bind : case11MRow_285 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_285_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 285 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_285_ok : checkLimbsB 30 1073741824 1009 343 285 0 (spComb 0 case11MRow_285 case11NPacked) = true := case11Product (cached tabU15 tabV3 tabS94 (by decide +kernel))

def case11MRow_286 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_286_bind : case11MRow_286 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_286_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 286 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_286_ok : checkLimbsB 30 1073741824 1009 343 286 0 (spComb 0 case11MRow_286 case11NPacked) = true := case11Product (cached tabU15 tabV3 tabS95 (by decide +kernel))

def case11MRow_287 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_287_bind : case11MRow_287 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_287_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 287 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_287_ok : checkLimbsB 30 1073741824 1009 343 287 0 (spComb 0 case11MRow_287 case11NPacked) = true := case11Product (cached tabU16 tabV0 tabS3 (by decide +kernel))

def case11MRow_288 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_288_bind : case11MRow_288 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_288_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 288 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_288_ok : checkLimbsB 30 1073741824 1009 343 288 0 (spComb 0 case11MRow_288 case11NPacked) = true := case11Product (cached tabU16 tabV0 tabS4 (by decide +kernel))

def case11MRow_289 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_289_bind : case11MRow_289 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_289_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 289 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_289_ok : checkLimbsB 30 1073741824 1009 343 289 0 (spComb 0 case11MRow_289 case11NPacked) = true := case11Product (cached tabU16 tabV0 tabS5 (by decide +kernel))

end Conjectures.Erdos.P931
