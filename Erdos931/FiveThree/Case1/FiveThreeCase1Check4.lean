module
public import Erdos931.FiveThree.Case1.FiveThreeCase1Data

@[expose] public section

/-! Kernel check of Case 1 matrix binding, inverse bounds, and `M * N = I mod 1009` for rows `248..309`. -/

namespace Conjectures.Erdos.P931
open Packed53.Width30

theorem case1NBound_248_ok : checkLimbBound 1009 367 (case1NPacked.getD 248 0) = true := case1Bound (by decide)
def case1MRow_248 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 248 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_248_bind : case1MRow_248 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 248 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_248_ok : checkLimbs 1009 367 248 0 (spComb 0 case1MRow_248 case1NPacked) = true := case1Product (cached tabU14 tabV7 tabS85 (by decide +kernel))

theorem case1NBound_249_ok : checkLimbBound 1009 367 (case1NPacked.getD 249 0) = true := case1Bound (by decide)
def case1MRow_249 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 249 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_249_bind : case1MRow_249 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 249 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_249_ok : checkLimbs 1009 367 249 0 (spComb 0 case1MRow_249 case1NPacked) = true := case1Product (cached tabU14 tabV8 tabS83 (by decide +kernel))

theorem case1NBound_250_ok : checkLimbBound 1009 367 (case1NPacked.getD 250 0) = true := case1Bound (by decide)
def case1MRow_250 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 250 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_250_bind : case1MRow_250 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 250 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_250_ok : checkLimbs 1009 367 250 0 (spComb 0 case1MRow_250 case1NPacked) = true := case1Product (cached tabU14 tabV8 tabS84 (by decide +kernel))

theorem case1NBound_251_ok : checkLimbBound 1009 367 (case1NPacked.getD 251 0) = true := case1Bound (by decide)
def case1MRow_251 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 251 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_251_bind : case1MRow_251 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 251 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_251_ok : checkLimbs 1009 367 251 0 (spComb 0 case1MRow_251 case1NPacked) = true := case1Product (cached tabU14 tabV8 tabS85 (by decide +kernel))

theorem case1NBound_252_ok : checkLimbBound 1009 367 (case1NPacked.getD 252 0) = true := case1Bound (by decide)
def case1MRow_252 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 252 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_252_bind : case1MRow_252 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 252 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_252_ok : checkLimbs 1009 367 252 0 (spComb 0 case1MRow_252 case1NPacked) = true := case1Product (cached tabU14 tabV8 tabS86 (by decide +kernel))

theorem case1NBound_253_ok : checkLimbBound 1009 367 (case1NPacked.getD 253 0) = true := case1Bound (by decide)
def case1MRow_253 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 253 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_253_bind : case1MRow_253 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 253 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_253_ok : checkLimbs 1009 367 253 0 (spComb 0 case1MRow_253 case1NPacked) = true := case1Product (cached tabU14 tabV8 tabS77 (by decide +kernel))

theorem case1NBound_254_ok : checkLimbBound 1009 367 (case1NPacked.getD 254 0) = true := case1Bound (by decide)
def case1MRow_254 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 254 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_254_bind : case1MRow_254 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 254 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_254_ok : checkLimbs 1009 367 254 0 (spComb 0 case1MRow_254 case1NPacked) = true := case1Product (cached tabU14 tabV9 tabS83 (by decide +kernel))

theorem case1NBound_255_ok : checkLimbBound 1009 367 (case1NPacked.getD 255 0) = true := case1Bound (by decide)
def case1MRow_255 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 255 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_255_bind : case1MRow_255 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 255 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_255_ok : checkLimbs 1009 367 255 0 (spComb 0 case1MRow_255 case1NPacked) = true := case1Product (cached tabU14 tabV9 tabS84 (by decide +kernel))

theorem case1NBound_256_ok : checkLimbBound 1009 367 (case1NPacked.getD 256 0) = true := case1Bound (by decide)
def case1MRow_256 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 256 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_256_bind : case1MRow_256 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 256 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_256_ok : checkLimbs 1009 367 256 0 (spComb 0 case1MRow_256 case1NPacked) = true := case1Product (cached tabU14 tabV9 tabS85 (by decide +kernel))

theorem case1NBound_257_ok : checkLimbBound 1009 367 (case1NPacked.getD 257 0) = true := case1Bound (by decide)
def case1MRow_257 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 257 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_257_bind : case1MRow_257 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 257 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_257_ok : checkLimbs 1009 367 257 0 (spComb 0 case1MRow_257 case1NPacked) = true := case1Product (cached tabU14 tabV9 tabS86 (by decide +kernel))

theorem case1NBound_258_ok : checkLimbBound 1009 367 (case1NPacked.getD 258 0) = true := case1Bound (by decide)
def case1MRow_258 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 258 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_258_bind : case1MRow_258 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 258 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_258_ok : checkLimbs 1009 367 258 0 (spComb 0 case1MRow_258 case1NPacked) = true := case1Product (cached tabU14 tabV9 tabS87 (by decide +kernel))

theorem case1NBound_259_ok : checkLimbBound 1009 367 (case1NPacked.getD 259 0) = true := case1Bound (by decide)
def case1MRow_259 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 259 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_259_bind : case1MRow_259 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 259 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_259_ok : checkLimbs 1009 367 259 0 (spComb 0 case1MRow_259 case1NPacked) = true := case1Product (cached tabU14 tabV9 tabS77 (by decide +kernel))

theorem case1NBound_260_ok : checkLimbBound 1009 367 (case1NPacked.getD 260 0) = true := case1Bound (by decide)
def case1MRow_260 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 260 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_260_bind : case1MRow_260 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 260 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_260_ok : checkLimbs 1009 367 260 0 (spComb 0 case1MRow_260 case1NPacked) = true := case1Product (cached tabU14 tabV9 tabS78 (by decide +kernel))

theorem case1NBound_261_ok : checkLimbBound 1009 367 (case1NPacked.getD 261 0) = true := case1Bound (by decide)
def case1MRow_261 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 261 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_261_bind : case1MRow_261 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 261 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_261_ok : checkLimbs 1009 367 261 0 (spComb 0 case1MRow_261 case1NPacked) = true := case1Product (cached tabU14 tabV10 tabS83 (by decide +kernel))

theorem case1NBound_262_ok : checkLimbBound 1009 367 (case1NPacked.getD 262 0) = true := case1Bound (by decide)
def case1MRow_262 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 262 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_262_bind : case1MRow_262 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 262 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_262_ok : checkLimbs 1009 367 262 0 (spComb 0 case1MRow_262 case1NPacked) = true := case1Product (cached tabU14 tabV10 tabS84 (by decide +kernel))

theorem case1NBound_263_ok : checkLimbBound 1009 367 (case1NPacked.getD 263 0) = true := case1Bound (by decide)
def case1MRow_263 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 263 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_263_bind : case1MRow_263 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 263 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_263_ok : checkLimbs 1009 367 263 0 (spComb 0 case1MRow_263 case1NPacked) = true := case1Product (cached tabU14 tabV10 tabS85 (by decide +kernel))

theorem case1NBound_264_ok : checkLimbBound 1009 367 (case1NPacked.getD 264 0) = true := case1Bound (by decide)
def case1MRow_264 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 264 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_264_bind : case1MRow_264 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 264 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_264_ok : checkLimbs 1009 367 264 0 (spComb 0 case1MRow_264 case1NPacked) = true := case1Product (cached tabU14 tabV10 tabS86 (by decide +kernel))

theorem case1NBound_265_ok : checkLimbBound 1009 367 (case1NPacked.getD 265 0) = true := case1Bound (by decide)
def case1MRow_265 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 265 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_265_bind : case1MRow_265 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 265 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_265_ok : checkLimbs 1009 367 265 0 (spComb 0 case1MRow_265 case1NPacked) = true := case1Product (cached tabU14 tabV10 tabS87 (by decide +kernel))

theorem case1NBound_266_ok : checkLimbBound 1009 367 (case1NPacked.getD 266 0) = true := case1Bound (by decide)
def case1MRow_266 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 266 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_266_bind : case1MRow_266 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 266 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_266_ok : checkLimbs 1009 367 266 0 (spComb 0 case1MRow_266 case1NPacked) = true := case1Product (cached tabU14 tabV10 tabS88 (by decide +kernel))

theorem case1NBound_267_ok : checkLimbBound 1009 367 (case1NPacked.getD 267 0) = true := case1Bound (by decide)
def case1MRow_267 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 267 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_267_bind : case1MRow_267 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 267 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_267_ok : checkLimbs 1009 367 267 0 (spComb 0 case1MRow_267 case1NPacked) = true := case1Product (cached tabU14 tabV10 tabS77 (by decide +kernel))

theorem case1NBound_268_ok : checkLimbBound 1009 367 (case1NPacked.getD 268 0) = true := case1Bound (by decide)
def case1MRow_268 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 268 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_268_bind : case1MRow_268 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 268 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_268_ok : checkLimbs 1009 367 268 0 (spComb 0 case1MRow_268 case1NPacked) = true := case1Product (cached tabU14 tabV10 tabS78 (by decide +kernel))

theorem case1NBound_269_ok : checkLimbBound 1009 367 (case1NPacked.getD 269 0) = true := case1Bound (by decide)
def case1MRow_269 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 269 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_269_bind : case1MRow_269 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 269 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_269_ok : checkLimbs 1009 367 269 0 (spComb 0 case1MRow_269 case1NPacked) = true := case1Product (cached tabU14 tabV10 tabS79 (by decide +kernel))

theorem case1NBound_270_ok : checkLimbBound 1009 367 (case1NPacked.getD 270 0) = true := case1Bound (by decide)
def case1MRow_270 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_270_bind : case1MRow_270 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_270_ok : checkLimbs 1009 367 270 0 (spComb 0 case1MRow_270 case1NPacked) = true := case1Product (cached tabU14 tabV11 tabS83 (by decide +kernel))

theorem case1NBound_271_ok : checkLimbBound 1009 367 (case1NPacked.getD 271 0) = true := case1Bound (by decide)
def case1MRow_271 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_271_bind : case1MRow_271 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_271_ok : checkLimbs 1009 367 271 0 (spComb 0 case1MRow_271 case1NPacked) = true := case1Product (cached tabU14 tabV11 tabS84 (by decide +kernel))

theorem case1NBound_272_ok : checkLimbBound 1009 367 (case1NPacked.getD 272 0) = true := case1Bound (by decide)
def case1MRow_272 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_272_bind : case1MRow_272 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_272_ok : checkLimbs 1009 367 272 0 (spComb 0 case1MRow_272 case1NPacked) = true := case1Product (cached tabU14 tabV11 tabS85 (by decide +kernel))

theorem case1NBound_273_ok : checkLimbBound 1009 367 (case1NPacked.getD 273 0) = true := case1Bound (by decide)
def case1MRow_273 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_273_bind : case1MRow_273 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_273_ok : checkLimbs 1009 367 273 0 (spComb 0 case1MRow_273 case1NPacked) = true := case1Product (cached tabU14 tabV11 tabS86 (by decide +kernel))

theorem case1NBound_274_ok : checkLimbBound 1009 367 (case1NPacked.getD 274 0) = true := case1Bound (by decide)
def case1MRow_274 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_274_bind : case1MRow_274 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_274_ok : checkLimbs 1009 367 274 0 (spComb 0 case1MRow_274 case1NPacked) = true := case1Product (cached tabU14 tabV11 tabS87 (by decide +kernel))

theorem case1NBound_275_ok : checkLimbBound 1009 367 (case1NPacked.getD 275 0) = true := case1Bound (by decide)
def case1MRow_275 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_275_bind : case1MRow_275 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_275_ok : checkLimbs 1009 367 275 0 (spComb 0 case1MRow_275 case1NPacked) = true := case1Product (cached tabU14 tabV11 tabS88 (by decide +kernel))

theorem case1NBound_276_ok : checkLimbBound 1009 367 (case1NPacked.getD 276 0) = true := case1Bound (by decide)
def case1MRow_276 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_276_bind : case1MRow_276 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_276_ok : checkLimbs 1009 367 276 0 (spComb 0 case1MRow_276 case1NPacked) = true := case1Product (cached tabU14 tabV11 tabS89 (by decide +kernel))

theorem case1NBound_277_ok : checkLimbBound 1009 367 (case1NPacked.getD 277 0) = true := case1Bound (by decide)
def case1MRow_277 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_277_bind : case1MRow_277 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_277_ok : checkLimbs 1009 367 277 0 (spComb 0 case1MRow_277 case1NPacked) = true := case1Product (cached tabU14 tabV11 tabS90 (by decide +kernel))

theorem case1NBound_278_ok : checkLimbBound 1009 367 (case1NPacked.getD 278 0) = true := case1Bound (by decide)
def case1MRow_278 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_278_bind : case1MRow_278 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_278_ok : checkLimbs 1009 367 278 0 (spComb 0 case1MRow_278 case1NPacked) = true := case1Product (cached tabU14 tabV11 tabS91 (by decide +kernel))

theorem case1NBound_279_ok : checkLimbBound 1009 367 (case1NPacked.getD 279 0) = true := case1Bound (by decide)
def case1MRow_279 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_279_bind : case1MRow_279 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_279_ok : checkLimbs 1009 367 279 0 (spComb 0 case1MRow_279 case1NPacked) = true := case1Product (cached tabU14 tabV11 tabS77 (by decide +kernel))

theorem case1NBound_280_ok : checkLimbBound 1009 367 (case1NPacked.getD 280 0) = true := case1Bound (by decide)
def case1MRow_280 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_280_bind : case1MRow_280 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_280_ok : checkLimbs 1009 367 280 0 (spComb 0 case1MRow_280 case1NPacked) = true := case1Product (cached tabU14 tabV11 tabS78 (by decide +kernel))

theorem case1NBound_281_ok : checkLimbBound 1009 367 (case1NPacked.getD 281 0) = true := case1Bound (by decide)
def case1MRow_281 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_281_bind : case1MRow_281 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_281_ok : checkLimbs 1009 367 281 0 (spComb 0 case1MRow_281 case1NPacked) = true := case1Product (cached tabU14 tabV11 tabS79 (by decide +kernel))

theorem case1NBound_282_ok : checkLimbBound 1009 367 (case1NPacked.getD 282 0) = true := case1Bound (by decide)
def case1MRow_282 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_282_bind : case1MRow_282 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_282_ok : checkLimbs 1009 367 282 0 (spComb 0 case1MRow_282 case1NPacked) = true := case1Product (cached tabU14 tabV11 tabS80 (by decide +kernel))

theorem case1NBound_283_ok : checkLimbBound 1009 367 (case1NPacked.getD 283 0) = true := case1Bound (by decide)
def case1MRow_283 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_283_bind : case1MRow_283 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_283_ok : checkLimbs 1009 367 283 0 (spComb 0 case1MRow_283 case1NPacked) = true := case1Product (cached tabU14 tabV11 tabS73 (by decide +kernel))

theorem case1NBound_284_ok : checkLimbBound 1009 367 (case1NPacked.getD 284 0) = true := case1Bound (by decide)
def case1MRow_284 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_284_bind : case1MRow_284 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_284_ok : checkLimbs 1009 367 284 0 (spComb 0 case1MRow_284 case1NPacked) = true := case1Product (cached tabU15 tabV4 tabS3 (by decide +kernel))

theorem case1NBound_285_ok : checkLimbBound 1009 367 (case1NPacked.getD 285 0) = true := case1Bound (by decide)
def case1MRow_285 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_285_bind : case1MRow_285 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_285_ok : checkLimbs 1009 367 285 0 (spComb 0 case1MRow_285 case1NPacked) = true := case1Product (cached tabU15 tabV4 tabS4 (by decide +kernel))

theorem case1NBound_286_ok : checkLimbBound 1009 367 (case1NPacked.getD 286 0) = true := case1Bound (by decide)
def case1MRow_286 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_286_bind : case1MRow_286 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_286_ok : checkLimbs 1009 367 286 0 (spComb 0 case1MRow_286 case1NPacked) = true := case1Product (cached tabU15 tabV4 tabS5 (by decide +kernel))

theorem case1NBound_287_ok : checkLimbBound 1009 367 (case1NPacked.getD 287 0) = true := case1Bound (by decide)
def case1MRow_287 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_287_bind : case1MRow_287 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_287_ok : checkLimbs 1009 367 287 0 (spComb 0 case1MRow_287 case1NPacked) = true := case1Product (cached tabU15 tabV4 tabS6 (by decide +kernel))

theorem case1NBound_288_ok : checkLimbBound 1009 367 (case1NPacked.getD 288 0) = true := case1Bound (by decide)
def case1MRow_288 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_288_bind : case1MRow_288 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_288_ok : checkLimbs 1009 367 288 0 (spComb 0 case1MRow_288 case1NPacked) = true := case1Product (cached tabU15 tabV4 tabS7 (by decide +kernel))

theorem case1NBound_289_ok : checkLimbBound 1009 367 (case1NPacked.getD 289 0) = true := case1Bound (by decide)
def case1MRow_289 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_289_bind : case1MRow_289 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_289_ok : checkLimbs 1009 367 289 0 (spComb 0 case1MRow_289 case1NPacked) = true := case1Product (cached tabU15 tabV4 tabS9 (by decide +kernel))

theorem case1NBound_290_ok : checkLimbBound 1009 367 (case1NPacked.getD 290 0) = true := case1Bound (by decide)
def case1MRow_290 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_290_bind : case1MRow_290 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_290_ok : checkLimbs 1009 367 290 0 (spComb 0 case1MRow_290 case1NPacked) = true := case1Product (cached tabU15 tabV5 tabS3 (by decide +kernel))

theorem case1NBound_291_ok : checkLimbBound 1009 367 (case1NPacked.getD 291 0) = true := case1Bound (by decide)
def case1MRow_291 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_291_bind : case1MRow_291 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_291_ok : checkLimbs 1009 367 291 0 (spComb 0 case1MRow_291 case1NPacked) = true := case1Product (cached tabU15 tabV5 tabS4 (by decide +kernel))

theorem case1NBound_292_ok : checkLimbBound 1009 367 (case1NPacked.getD 292 0) = true := case1Bound (by decide)
def case1MRow_292 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_292_bind : case1MRow_292 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_292_ok : checkLimbs 1009 367 292 0 (spComb 0 case1MRow_292 case1NPacked) = true := case1Product (cached tabU15 tabV5 tabS5 (by decide +kernel))

theorem case1NBound_293_ok : checkLimbBound 1009 367 (case1NPacked.getD 293 0) = true := case1Bound (by decide)
def case1MRow_293 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_293_bind : case1MRow_293 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_293_ok : checkLimbs 1009 367 293 0 (spComb 0 case1MRow_293 case1NPacked) = true := case1Product (cached tabU15 tabV6 tabS3 (by decide +kernel))

theorem case1NBound_294_ok : checkLimbBound 1009 367 (case1NPacked.getD 294 0) = true := case1Bound (by decide)
def case1MRow_294 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_294_bind : case1MRow_294 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_294_ok : checkLimbs 1009 367 294 0 (spComb 0 case1MRow_294 case1NPacked) = true := case1Product (cached tabU15 tabV6 tabS83 (by decide +kernel))

theorem case1NBound_295_ok : checkLimbBound 1009 367 (case1NPacked.getD 295 0) = true := case1Bound (by decide)
def case1MRow_295 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_295_bind : case1MRow_295 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_295_ok : checkLimbs 1009 367 295 0 (spComb 0 case1MRow_295 case1NPacked) = true := case1Product (cached tabU15 tabV7 tabS83 (by decide +kernel))

theorem case1NBound_296_ok : checkLimbBound 1009 367 (case1NPacked.getD 296 0) = true := case1Bound (by decide)
def case1MRow_296 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_296_bind : case1MRow_296 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_296_ok : checkLimbs 1009 367 296 0 (spComb 0 case1MRow_296 case1NPacked) = true := case1Product (cached tabU15 tabV7 tabS84 (by decide +kernel))

theorem case1NBound_297_ok : checkLimbBound 1009 367 (case1NPacked.getD 297 0) = true := case1Bound (by decide)
def case1MRow_297 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_297_bind : case1MRow_297 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_297_ok : checkLimbs 1009 367 297 0 (spComb 0 case1MRow_297 case1NPacked) = true := case1Product (cached tabU15 tabV8 tabS83 (by decide +kernel))

theorem case1NBound_298_ok : checkLimbBound 1009 367 (case1NPacked.getD 298 0) = true := case1Bound (by decide)
def case1MRow_298 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_298_bind : case1MRow_298 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_298_ok : checkLimbs 1009 367 298 0 (spComb 0 case1MRow_298 case1NPacked) = true := case1Product (cached tabU15 tabV8 tabS84 (by decide +kernel))

theorem case1NBound_299_ok : checkLimbBound 1009 367 (case1NPacked.getD 299 0) = true := case1Bound (by decide)
def case1MRow_299 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_299_bind : case1MRow_299 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_299_ok : checkLimbs 1009 367 299 0 (spComb 0 case1MRow_299 case1NPacked) = true := case1Product (cached tabU15 tabV8 tabS85 (by decide +kernel))

theorem case1NBound_300_ok : checkLimbBound 1009 367 (case1NPacked.getD 300 0) = true := case1Bound (by decide)
def case1MRow_300 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_300_bind : case1MRow_300 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_300_ok : checkLimbs 1009 367 300 0 (spComb 0 case1MRow_300 case1NPacked) = true := case1Product (cached tabU15 tabV9 tabS83 (by decide +kernel))

theorem case1NBound_301_ok : checkLimbBound 1009 367 (case1NPacked.getD 301 0) = true := case1Bound (by decide)
def case1MRow_301 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_301_bind : case1MRow_301 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_301_ok : checkLimbs 1009 367 301 0 (spComb 0 case1MRow_301 case1NPacked) = true := case1Product (cached tabU15 tabV9 tabS84 (by decide +kernel))

theorem case1NBound_302_ok : checkLimbBound 1009 367 (case1NPacked.getD 302 0) = true := case1Bound (by decide)
def case1MRow_302 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_302_bind : case1MRow_302 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_302_ok : checkLimbs 1009 367 302 0 (spComb 0 case1MRow_302 case1NPacked) = true := case1Product (cached tabU15 tabV9 tabS85 (by decide +kernel))

theorem case1NBound_303_ok : checkLimbBound 1009 367 (case1NPacked.getD 303 0) = true := case1Bound (by decide)
def case1MRow_303 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_303_bind : case1MRow_303 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_303_ok : checkLimbs 1009 367 303 0 (spComb 0 case1MRow_303 case1NPacked) = true := case1Product (cached tabU15 tabV9 tabS86 (by decide +kernel))

theorem case1NBound_304_ok : checkLimbBound 1009 367 (case1NPacked.getD 304 0) = true := case1Bound (by decide)
def case1MRow_304 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_304_bind : case1MRow_304 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_304_ok : checkLimbs 1009 367 304 0 (spComb 0 case1MRow_304 case1NPacked) = true := case1Product (cached tabU15 tabV10 tabS83 (by decide +kernel))

theorem case1NBound_305_ok : checkLimbBound 1009 367 (case1NPacked.getD 305 0) = true := case1Bound (by decide)
def case1MRow_305 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_305_bind : case1MRow_305 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_305_ok : checkLimbs 1009 367 305 0 (spComb 0 case1MRow_305 case1NPacked) = true := case1Product (cached tabU15 tabV10 tabS84 (by decide +kernel))

theorem case1NBound_306_ok : checkLimbBound 1009 367 (case1NPacked.getD 306 0) = true := case1Bound (by decide)
def case1MRow_306 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_306_bind : case1MRow_306 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_306_ok : checkLimbs 1009 367 306 0 (spComb 0 case1MRow_306 case1NPacked) = true := case1Product (cached tabU15 tabV10 tabS85 (by decide +kernel))

theorem case1NBound_307_ok : checkLimbBound 1009 367 (case1NPacked.getD 307 0) = true := case1Bound (by decide)
def case1MRow_307 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_307_bind : case1MRow_307 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_307_ok : checkLimbs 1009 367 307 0 (spComb 0 case1MRow_307 case1NPacked) = true := case1Product (cached tabU15 tabV10 tabS86 (by decide +kernel))

theorem case1NBound_308_ok : checkLimbBound 1009 367 (case1NPacked.getD 308 0) = true := case1Bound (by decide)
def case1MRow_308 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_308_bind : case1MRow_308 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_308_ok : checkLimbs 1009 367 308 0 (spComb 0 case1MRow_308 case1NPacked) = true := case1Product (cached tabU15 tabV10 tabS87 (by decide +kernel))

theorem case1NBound_309_ok : checkLimbBound 1009 367 (case1NPacked.getD 309 0) = true := case1Bound (by decide)
def case1MRow_309 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_309_bind : case1MRow_309 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_309_ok : checkLimbs 1009 367 309 0 (spComb 0 case1MRow_309 case1NPacked) = true := case1Product (cached tabU15 tabV10 tabS77 (by decide +kernel))

end Conjectures.Erdos.P931
