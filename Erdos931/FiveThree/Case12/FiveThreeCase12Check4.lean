module
public import Erdos931.FiveThree.Case12.FiveThreeCase12Data

@[expose] public section

namespace Conjectures.Erdos.P931
open Packed53.Width30

def case12MRow_248 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 248 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_248_bind : case12MRow_248 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 248 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_248_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 248 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_248_ok : checkLimbsB 30 1073741824 1009 372 248 0 (spComb 0 case12MRow_248 case12NPacked) = true := case12Product (cached tabU14 tabV1 tabS85 (by decide +kernel))

def case12MRow_249 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 249 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_249_bind : case12MRow_249 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 249 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_249_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 249 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_249_ok : checkLimbsB 30 1073741824 1009 372 249 0 (spComb 0 case12MRow_249 case12NPacked) = true := case12Product (cached tabU14 tabV1 tabS86 (by decide +kernel))

def case12MRow_250 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 250 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_250_bind : case12MRow_250 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 250 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_250_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 250 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_250_ok : checkLimbsB 30 1073741824 1009 372 250 0 (spComb 0 case12MRow_250 case12NPacked) = true := case12Product (cached tabU14 tabV1 tabS87 (by decide +kernel))

def case12MRow_251 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 251 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_251_bind : case12MRow_251 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 251 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_251_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 251 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_251_ok : checkLimbsB 30 1073741824 1009 372 251 0 (spComb 0 case12MRow_251 case12NPacked) = true := case12Product (cached tabU14 tabV1 tabS90 (by decide +kernel))

def case12MRow_252 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 252 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_252_bind : case12MRow_252 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 252 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_252_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 252 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_252_ok : checkLimbsB 30 1073741824 1009 372 252 0 (spComb 0 case12MRow_252 case12NPacked) = true := case12Product (cached tabU14 tabV2 tabS3 (by decide +kernel))

def case12MRow_253 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 253 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_253_bind : case12MRow_253 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 253 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_253_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 253 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_253_ok : checkLimbsB 30 1073741824 1009 372 253 0 (spComb 0 case12MRow_253 case12NPacked) = true := case12Product (cached tabU14 tabV2 tabS4 (by decide +kernel))

def case12MRow_254 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 254 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_254_bind : case12MRow_254 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 254 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_254_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 254 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_254_ok : checkLimbsB 30 1073741824 1009 372 254 0 (spComb 0 case12MRow_254 case12NPacked) = true := case12Product (cached tabU14 tabV2 tabS83 (by decide +kernel))

def case12MRow_255 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 255 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_255_bind : case12MRow_255 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 255 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_255_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 255 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_255_ok : checkLimbsB 30 1073741824 1009 372 255 0 (spComb 0 case12MRow_255 case12NPacked) = true := case12Product (cached tabU14 tabV2 tabS84 (by decide +kernel))

def case12MRow_256 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 256 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_256_bind : case12MRow_256 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 256 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_256_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 256 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_256_ok : checkLimbsB 30 1073741824 1009 372 256 0 (spComb 0 case12MRow_256 case12NPacked) = true := case12Product (cached tabU14 tabV2 tabS85 (by decide +kernel))

def case12MRow_257 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 257 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_257_bind : case12MRow_257 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 257 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_257_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 257 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_257_ok : checkLimbsB 30 1073741824 1009 372 257 0 (spComb 0 case12MRow_257 case12NPacked) = true := case12Product (cached tabU14 tabV2 tabS86 (by decide +kernel))

def case12MRow_258 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 258 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_258_bind : case12MRow_258 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 258 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_258_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 258 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_258_ok : checkLimbsB 30 1073741824 1009 372 258 0 (spComb 0 case12MRow_258 case12NPacked) = true := case12Product (cached tabU14 tabV2 tabS87 (by decide +kernel))

def case12MRow_259 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 259 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_259_bind : case12MRow_259 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 259 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_259_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 259 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_259_ok : checkLimbsB 30 1073741824 1009 372 259 0 (spComb 0 case12MRow_259 case12NPacked) = true := case12Product (cached tabU14 tabV2 tabS88 (by decide +kernel))

def case12MRow_260 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 260 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_260_bind : case12MRow_260 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 260 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_260_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 260 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_260_ok : checkLimbsB 30 1073741824 1009 372 260 0 (spComb 0 case12MRow_260 case12NPacked) = true := case12Product (cached tabU14 tabV2 tabS90 (by decide +kernel))

def case12MRow_261 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 261 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_261_bind : case12MRow_261 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 261 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_261_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 261 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_261_ok : checkLimbsB 30 1073741824 1009 372 261 0 (spComb 0 case12MRow_261 case12NPacked) = true := case12Product (cached tabU14 tabV2 tabS91 (by decide +kernel))

def case12MRow_262 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 262 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_262_bind : case12MRow_262 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 262 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_262_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 262 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_262_ok : checkLimbsB 30 1073741824 1009 372 262 0 (spComb 0 case12MRow_262 case12NPacked) = true := case12Product (cached tabU14 tabV2 tabS92 (by decide +kernel))

def case12MRow_263 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 263 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_263_bind : case12MRow_263 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 263 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_263_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 263 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_263_ok : checkLimbsB 30 1073741824 1009 372 263 0 (spComb 0 case12MRow_263 case12NPacked) = true := case12Product (cached tabU14 tabV3 tabS42 (by decide +kernel))

def case12MRow_264 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 264 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_264_bind : case12MRow_264 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 264 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_264_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 264 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_264_ok : checkLimbsB 30 1073741824 1009 372 264 0 (spComb 0 case12MRow_264 case12NPacked) = true := case12Product (cached tabU14 tabV3 tabS43 (by decide +kernel))

def case12MRow_265 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 265 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_265_bind : case12MRow_265 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 265 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_265_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 265 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_265_ok : checkLimbsB 30 1073741824 1009 372 265 0 (spComb 0 case12MRow_265 case12NPacked) = true := case12Product (cached tabU14 tabV3 tabS44 (by decide +kernel))

def case12MRow_266 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 266 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_266_bind : case12MRow_266 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 266 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_266_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 266 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_266_ok : checkLimbsB 30 1073741824 1009 372 266 0 (spComb 0 case12MRow_266 case12NPacked) = true := case12Product (cached tabU14 tabV3 tabS45 (by decide +kernel))

def case12MRow_267 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 267 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_267_bind : case12MRow_267 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 267 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_267_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 267 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_267_ok : checkLimbsB 30 1073741824 1009 372 267 0 (spComb 0 case12MRow_267 case12NPacked) = true := case12Product (cached tabU14 tabV3 tabS46 (by decide +kernel))

def case12MRow_268 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 268 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_268_bind : case12MRow_268 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 268 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_268_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 268 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_268_ok : checkLimbsB 30 1073741824 1009 372 268 0 (spComb 0 case12MRow_268 case12NPacked) = true := case12Product (cached tabU14 tabV3 tabS47 (by decide +kernel))

def case12MRow_269 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 269 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_269_bind : case12MRow_269 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 269 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_269_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 269 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_269_ok : checkLimbsB 30 1073741824 1009 372 269 0 (spComb 0 case12MRow_269 case12NPacked) = true := case12Product (cached tabU14 tabV3 tabS48 (by decide +kernel))

def case12MRow_270 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_270_bind : case12MRow_270 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_270_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 270 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_270_ok : checkLimbsB 30 1073741824 1009 372 270 0 (spComb 0 case12MRow_270 case12NPacked) = true := case12Product (cached tabU14 tabV3 tabS49 (by decide +kernel))

def case12MRow_271 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_271_bind : case12MRow_271 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_271_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 271 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_271_ok : checkLimbsB 30 1073741824 1009 372 271 0 (spComb 0 case12MRow_271 case12NPacked) = true := case12Product (cached tabU14 tabV3 tabS50 (by decide +kernel))

def case12MRow_272 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_272_bind : case12MRow_272 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_272_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 272 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_272_ok : checkLimbsB 30 1073741824 1009 372 272 0 (spComb 0 case12MRow_272 case12NPacked) = true := case12Product (cached tabU14 tabV3 tabS51 (by decide +kernel))

def case12MRow_273 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_273_bind : case12MRow_273 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_273_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 273 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_273_ok : checkLimbsB 30 1073741824 1009 372 273 0 (spComb 0 case12MRow_273 case12NPacked) = true := case12Product (cached tabU14 tabV3 tabS52 (by decide +kernel))

def case12MRow_274 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_274_bind : case12MRow_274 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_274_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 274 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_274_ok : checkLimbsB 30 1073741824 1009 372 274 0 (spComb 0 case12MRow_274 case12NPacked) = true := case12Product (cached tabU14 tabV3 tabS53 (by decide +kernel))

def case12MRow_275 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_275_bind : case12MRow_275 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_275_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 275 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_275_ok : checkLimbsB 30 1073741824 1009 372 275 0 (spComb 0 case12MRow_275 case12NPacked) = true := case12Product (cached tabU14 tabV3 tabS54 (by decide +kernel))

def case12MRow_276 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_276_bind : case12MRow_276 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_276_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 276 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_276_ok : checkLimbsB 30 1073741824 1009 372 276 0 (spComb 0 case12MRow_276 case12NPacked) = true := case12Product (cached tabU14 tabV3 tabS55 (by decide +kernel))

def case12MRow_277 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_277_bind : case12MRow_277 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_277_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 277 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_277_ok : checkLimbsB 30 1073741824 1009 372 277 0 (spComb 0 case12MRow_277 case12NPacked) = true := case12Product (cached tabU14 tabV3 tabS56 (by decide +kernel))

def case12MRow_278 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_278_bind : case12MRow_278 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_278_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 278 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_278_ok : checkLimbsB 30 1073741824 1009 372 278 0 (spComb 0 case12MRow_278 case12NPacked) = true := case12Product (cached tabU14 tabV3 tabS57 (by decide +kernel))

def case12MRow_279 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_279_bind : case12MRow_279 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_279_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 279 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_279_ok : checkLimbsB 30 1073741824 1009 372 279 0 (spComb 0 case12MRow_279 case12NPacked) = true := case12Product (cached tabU15 tabV0 tabS3 (by decide +kernel))

def case12MRow_280 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_280_bind : case12MRow_280 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_280_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 280 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_280_ok : checkLimbsB 30 1073741824 1009 372 280 0 (spComb 0 case12MRow_280 case12NPacked) = true := case12Product (cached tabU15 tabV0 tabS4 (by decide +kernel))

def case12MRow_281 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_281_bind : case12MRow_281 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_281_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 281 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_281_ok : checkLimbsB 30 1073741824 1009 372 281 0 (spComb 0 case12MRow_281 case12NPacked) = true := case12Product (cached tabU15 tabV0 tabS5 (by decide +kernel))

def case12MRow_282 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_282_bind : case12MRow_282 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_282_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 282 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_282_ok : checkLimbsB 30 1073741824 1009 372 282 0 (spComb 0 case12MRow_282 case12NPacked) = true := case12Product (cached tabU15 tabV0 tabS6 (by decide +kernel))

def case12MRow_283 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_283_bind : case12MRow_283 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_283_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 283 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_283_ok : checkLimbsB 30 1073741824 1009 372 283 0 (spComb 0 case12MRow_283 case12NPacked) = true := case12Product (cached tabU15 tabV0 tabS7 (by decide +kernel))

def case12MRow_284 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_284_bind : case12MRow_284 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_284_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 284 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_284_ok : checkLimbsB 30 1073741824 1009 372 284 0 (spComb 0 case12MRow_284 case12NPacked) = true := case12Product (cached tabU15 tabV0 tabS0 (by decide +kernel))

def case12MRow_285 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_285_bind : case12MRow_285 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_285_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 285 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_285_ok : checkLimbsB 30 1073741824 1009 372 285 0 (spComb 0 case12MRow_285 case12NPacked) = true := case12Product (cached tabU15 tabV0 tabS1 (by decide +kernel))

def case12MRow_286 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_286_bind : case12MRow_286 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_286_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 286 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_286_ok : checkLimbsB 30 1073741824 1009 372 286 0 (spComb 0 case12MRow_286 case12NPacked) = true := case12Product (cached tabU15 tabV0 tabS83 (by decide +kernel))

def case12MRow_287 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_287_bind : case12MRow_287 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_287_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 287 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_287_ok : checkLimbsB 30 1073741824 1009 372 287 0 (spComb 0 case12MRow_287 case12NPacked) = true := case12Product (cached tabU15 tabV0 tabS84 (by decide +kernel))

def case12MRow_288 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_288_bind : case12MRow_288 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_288_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 288 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_288_ok : checkLimbsB 30 1073741824 1009 372 288 0 (spComb 0 case12MRow_288 case12NPacked) = true := case12Product (cached tabU15 tabV0 tabS85 (by decide +kernel))

def case12MRow_289 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_289_bind : case12MRow_289 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_289_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 289 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_289_ok : checkLimbsB 30 1073741824 1009 372 289 0 (spComb 0 case12MRow_289 case12NPacked) = true := case12Product (cached tabU15 tabV1 tabS3 (by decide +kernel))

def case12MRow_290 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_290_bind : case12MRow_290 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_290_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 290 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_290_ok : checkLimbsB 30 1073741824 1009 372 290 0 (spComb 0 case12MRow_290 case12NPacked) = true := case12Product (cached tabU15 tabV1 tabS4 (by decide +kernel))

def case12MRow_291 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_291_bind : case12MRow_291 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_291_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 291 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_291_ok : checkLimbsB 30 1073741824 1009 372 291 0 (spComb 0 case12MRow_291 case12NPacked) = true := case12Product (cached tabU15 tabV1 tabS5 (by decide +kernel))

def case12MRow_292 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_292_bind : case12MRow_292 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_292_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 292 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_292_ok : checkLimbsB 30 1073741824 1009 372 292 0 (spComb 0 case12MRow_292 case12NPacked) = true := case12Product (cached tabU15 tabV1 tabS83 (by decide +kernel))

def case12MRow_293 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_293_bind : case12MRow_293 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_293_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 293 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_293_ok : checkLimbsB 30 1073741824 1009 372 293 0 (spComb 0 case12MRow_293 case12NPacked) = true := case12Product (cached tabU15 tabV1 tabS84 (by decide +kernel))

def case12MRow_294 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_294_bind : case12MRow_294 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_294_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 294 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_294_ok : checkLimbsB 30 1073741824 1009 372 294 0 (spComb 0 case12MRow_294 case12NPacked) = true := case12Product (cached tabU15 tabV1 tabS85 (by decide +kernel))

def case12MRow_295 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_295_bind : case12MRow_295 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_295_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 295 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_295_ok : checkLimbsB 30 1073741824 1009 372 295 0 (spComb 0 case12MRow_295 case12NPacked) = true := case12Product (cached tabU15 tabV1 tabS86 (by decide +kernel))

def case12MRow_296 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_296_bind : case12MRow_296 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_296_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 296 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_296_ok : checkLimbsB 30 1073741824 1009 372 296 0 (spComb 0 case12MRow_296 case12NPacked) = true := case12Product (cached tabU15 tabV2 tabS3 (by decide +kernel))

def case12MRow_297 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_297_bind : case12MRow_297 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_297_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 297 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_297_ok : checkLimbsB 30 1073741824 1009 372 297 0 (spComb 0 case12MRow_297 case12NPacked) = true := case12Product (cached tabU15 tabV2 tabS83 (by decide +kernel))

def case12MRow_298 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_298_bind : case12MRow_298 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_298_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 298 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_298_ok : checkLimbsB 30 1073741824 1009 372 298 0 (spComb 0 case12MRow_298 case12NPacked) = true := case12Product (cached tabU15 tabV2 tabS84 (by decide +kernel))

def case12MRow_299 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_299_bind : case12MRow_299 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_299_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 299 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_299_ok : checkLimbsB 30 1073741824 1009 372 299 0 (spComb 0 case12MRow_299 case12NPacked) = true := case12Product (cached tabU15 tabV2 tabS85 (by decide +kernel))

def case12MRow_300 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_300_bind : case12MRow_300 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_300_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 300 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_300_ok : checkLimbsB 30 1073741824 1009 372 300 0 (spComb 0 case12MRow_300 case12NPacked) = true := case12Product (cached tabU15 tabV2 tabS86 (by decide +kernel))

def case12MRow_301 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_301_bind : case12MRow_301 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_301_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 301 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_301_ok : checkLimbsB 30 1073741824 1009 372 301 0 (spComb 0 case12MRow_301 case12NPacked) = true := case12Product (cached tabU15 tabV2 tabS87 (by decide +kernel))

def case12MRow_302 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_302_bind : case12MRow_302 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_302_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 302 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_302_ok : checkLimbsB 30 1073741824 1009 372 302 0 (spComb 0 case12MRow_302 case12NPacked) = true := case12Product (cached tabU15 tabV2 tabS90 (by decide +kernel))

def case12MRow_303 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_303_bind : case12MRow_303 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_303_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 303 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_303_ok : checkLimbsB 30 1073741824 1009 372 303 0 (spComb 0 case12MRow_303 case12NPacked) = true := case12Product (cached tabU15 tabV2 tabS91 (by decide +kernel))

def case12MRow_304 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_304_bind : case12MRow_304 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_304_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 304 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_304_ok : checkLimbsB 30 1073741824 1009 372 304 0 (spComb 0 case12MRow_304 case12NPacked) = true := case12Product (cached tabU15 tabV3 tabS83 (by decide +kernel))

def case12MRow_305 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_305_bind : case12MRow_305 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_305_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 305 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_305_ok : checkLimbsB 30 1073741824 1009 372 305 0 (spComb 0 case12MRow_305 case12NPacked) = true := case12Product (cached tabU15 tabV3 tabS84 (by decide +kernel))

def case12MRow_306 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_306_bind : case12MRow_306 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_306_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 306 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_306_ok : checkLimbsB 30 1073741824 1009 372 306 0 (spComb 0 case12MRow_306 case12NPacked) = true := case12Product (cached tabU15 tabV3 tabS85 (by decide +kernel))

def case12MRow_307 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_307_bind : case12MRow_307 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_307_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 307 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_307_ok : checkLimbsB 30 1073741824 1009 372 307 0 (spComb 0 case12MRow_307 case12NPacked) = true := case12Product (cached tabU15 tabV3 tabS86 (by decide +kernel))

def case12MRow_308 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_308_bind : case12MRow_308 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_308_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 308 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_308_ok : checkLimbsB 30 1073741824 1009 372 308 0 (spComb 0 case12MRow_308 case12NPacked) = true := case12Product (cached tabU15 tabV3 tabS87 (by decide +kernel))

def case12MRow_309 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_309_bind : case12MRow_309 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_309_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 309 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_309_ok : checkLimbsB 30 1073741824 1009 372 309 0 (spComb 0 case12MRow_309 case12NPacked) = true := case12Product (cached tabU15 tabV3 tabS88 (by decide +kernel))

end Conjectures.Erdos.P931
