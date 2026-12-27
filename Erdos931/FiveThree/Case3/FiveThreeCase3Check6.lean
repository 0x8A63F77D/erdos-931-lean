module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_270 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_270_bind : case3MRow_270 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_270_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 270 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_270_ok : checkLimbsB 32 4294967296 1009 1649 270 0 (spComb 0 case3MRow_270 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_271 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_271_bind : case3MRow_271 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_271_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 271 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_271_ok : checkLimbsB 32 4294967296 1009 1649 271 0 (spComb 0 case3MRow_271 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_272 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_272_bind : case3MRow_272 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_272_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 272 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_272_ok : checkLimbsB 32 4294967296 1009 1649 272 0 (spComb 0 case3MRow_272 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_273 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_273_bind : case3MRow_273 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_273_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 273 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_273_ok : checkLimbsB 32 4294967296 1009 1649 273 0 (spComb 0 case3MRow_273 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_274 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_274_bind : case3MRow_274 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_274_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 274 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_274_ok : checkLimbsB 32 4294967296 1009 1649 274 0 (spComb 0 case3MRow_274 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_275 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_275_bind : case3MRow_275 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_275_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 275 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_275_ok : checkLimbsB 32 4294967296 1009 1649 275 0 (spComb 0 case3MRow_275 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_276 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_276_bind : case3MRow_276 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_276_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 276 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_276_ok : checkLimbsB 32 4294967296 1009 1649 276 0 (spComb 0 case3MRow_276 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_277 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_277_bind : case3MRow_277 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_277_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 277 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_277_ok : checkLimbsB 32 4294967296 1009 1649 277 0 (spComb 0 case3MRow_277 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_278 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_278_bind : case3MRow_278 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_278_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 278 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_278_ok : checkLimbsB 32 4294967296 1009 1649 278 0 (spComb 0 case3MRow_278 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_279 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_279_bind : case3MRow_279 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_279_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 279 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_279_ok : checkLimbsB 32 4294967296 1009 1649 279 0 (spComb 0 case3MRow_279 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_280 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_280_bind : case3MRow_280 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_280_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 280 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_280_ok : checkLimbsB 32 4294967296 1009 1649 280 0 (spComb 0 case3MRow_280 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_281 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_281_bind : case3MRow_281 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_281_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 281 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_281_ok : checkLimbsB 32 4294967296 1009 1649 281 0 (spComb 0 case3MRow_281 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_282 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_282_bind : case3MRow_282 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_282_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 282 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_282_ok : checkLimbsB 32 4294967296 1009 1649 282 0 (spComb 0 case3MRow_282 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_283 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_283_bind : case3MRow_283 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_283_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 283 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_283_ok : checkLimbsB 32 4294967296 1009 1649 283 0 (spComb 0 case3MRow_283 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_284 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_284_bind : case3MRow_284 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_284_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 284 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_284_ok : checkLimbsB 32 4294967296 1009 1649 284 0 (spComb 0 case3MRow_284 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_285 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_285_bind : case3MRow_285 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_285_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 285 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_285_ok : checkLimbsB 32 4294967296 1009 1649 285 0 (spComb 0 case3MRow_285 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_286 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_286_bind : case3MRow_286 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_286_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 286 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_286_ok : checkLimbsB 32 4294967296 1009 1649 286 0 (spComb 0 case3MRow_286 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_287 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_287_bind : case3MRow_287 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_287_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 287 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_287_ok : checkLimbsB 32 4294967296 1009 1649 287 0 (spComb 0 case3MRow_287 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_288 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_288_bind : case3MRow_288 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_288_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 288 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_288_ok : checkLimbsB 32 4294967296 1009 1649 288 0 (spComb 0 case3MRow_288 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_289 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_289_bind : case3MRow_289 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_289_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 289 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_289_ok : checkLimbsB 32 4294967296 1009 1649 289 0 (spComb 0 case3MRow_289 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_290 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_290_bind : case3MRow_290 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_290_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 290 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_290_ok : checkLimbsB 32 4294967296 1009 1649 290 0 (spComb 0 case3MRow_290 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_291 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_291_bind : case3MRow_291 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_291_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 291 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_291_ok : checkLimbsB 32 4294967296 1009 1649 291 0 (spComb 0 case3MRow_291 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_292 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_292_bind : case3MRow_292 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_292_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 292 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_292_ok : checkLimbsB 32 4294967296 1009 1649 292 0 (spComb 0 case3MRow_292 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_293 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_293_bind : case3MRow_293 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_293_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 293 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_293_ok : checkLimbsB 32 4294967296 1009 1649 293 0 (spComb 0 case3MRow_293 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_294 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_294_bind : case3MRow_294 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_294_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 294 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_294_ok : checkLimbsB 32 4294967296 1009 1649 294 0 (spComb 0 case3MRow_294 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_295 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_295_bind : case3MRow_295 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_295_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 295 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_295_ok : checkLimbsB 32 4294967296 1009 1649 295 0 (spComb 0 case3MRow_295 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_296 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_296_bind : case3MRow_296 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_296_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 296 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_296_ok : checkLimbsB 32 4294967296 1009 1649 296 0 (spComb 0 case3MRow_296 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_297 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_297_bind : case3MRow_297 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_297_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 297 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_297_ok : checkLimbsB 32 4294967296 1009 1649 297 0 (spComb 0 case3MRow_297 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_298 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_298_bind : case3MRow_298 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_298_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 298 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_298_ok : checkLimbsB 32 4294967296 1009 1649 298 0 (spComb 0 case3MRow_298 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_299 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_299_bind : case3MRow_299 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_299_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 299 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_299_ok : checkLimbsB 32 4294967296 1009 1649 299 0 (spComb 0 case3MRow_299 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_300 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_300_bind : case3MRow_300 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_300_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 300 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_300_ok : checkLimbsB 32 4294967296 1009 1649 300 0 (spComb 0 case3MRow_300 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_301 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_301_bind : case3MRow_301 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_301_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 301 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_301_ok : checkLimbsB 32 4294967296 1009 1649 301 0 (spComb 0 case3MRow_301 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_302 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_302_bind : case3MRow_302 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_302_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 302 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_302_ok : checkLimbsB 32 4294967296 1009 1649 302 0 (spComb 0 case3MRow_302 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_303 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_303_bind : case3MRow_303 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_303_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 303 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_303_ok : checkLimbsB 32 4294967296 1009 1649 303 0 (spComb 0 case3MRow_303 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_304 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_304_bind : case3MRow_304 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_304_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 304 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_304_ok : checkLimbsB 32 4294967296 1009 1649 304 0 (spComb 0 case3MRow_304 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_305 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_305_bind : case3MRow_305 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_305_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 305 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_305_ok : checkLimbsB 32 4294967296 1009 1649 305 0 (spComb 0 case3MRow_305 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_306 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_306_bind : case3MRow_306 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_306_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 306 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_306_ok : checkLimbsB 32 4294967296 1009 1649 306 0 (spComb 0 case3MRow_306 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_307 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_307_bind : case3MRow_307 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_307_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 307 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_307_ok : checkLimbsB 32 4294967296 1009 1649 307 0 (spComb 0 case3MRow_307 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_308 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_308_bind : case3MRow_308 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_308_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 308 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_308_ok : checkLimbsB 32 4294967296 1009 1649 308 0 (spComb 0 case3MRow_308 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_309 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_309_bind : case3MRow_309 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_309_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 309 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_309_ok : checkLimbsB 32 4294967296 1009 1649 309 0 (spComb 0 case3MRow_309 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_310 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_310_bind : case3MRow_310 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_310_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 310 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_310_ok : checkLimbsB 32 4294967296 1009 1649 310 0 (spComb 0 case3MRow_310 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_311 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_311_bind : case3MRow_311 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_311_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 311 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_311_ok : checkLimbsB 32 4294967296 1009 1649 311 0 (spComb 0 case3MRow_311 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_312 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_312_bind : case3MRow_312 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_312_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 312 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_312_ok : checkLimbsB 32 4294967296 1009 1649 312 0 (spComb 0 case3MRow_312 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_313 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_313_bind : case3MRow_313 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_313_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 313 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_313_ok : checkLimbsB 32 4294967296 1009 1649 313 0 (spComb 0 case3MRow_313 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_314 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_314_bind : case3MRow_314 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_314_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 314 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_314_ok : checkLimbsB 32 4294967296 1009 1649 314 0 (spComb 0 case3MRow_314 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_6 : List (List ℕ) := [
  case3MRow_270, case3MRow_271, case3MRow_272, case3MRow_273, case3MRow_274, case3MRow_275, case3MRow_276, case3MRow_277,
  case3MRow_278, case3MRow_279, case3MRow_280, case3MRow_281, case3MRow_282, case3MRow_283, case3MRow_284, case3MRow_285,
  case3MRow_286, case3MRow_287, case3MRow_288, case3MRow_289, case3MRow_290, case3MRow_291, case3MRow_292, case3MRow_293,
  case3MRow_294, case3MRow_295, case3MRow_296, case3MRow_297, case3MRow_298, case3MRow_299, case3MRow_300, case3MRow_301,
  case3MRow_302, case3MRow_303, case3MRow_304, case3MRow_305, case3MRow_306, case3MRow_307, case3MRow_308, case3MRow_309,
  case3MRow_310, case3MRow_311, case3MRow_312, case3MRow_313, case3MRow_314
]
theorem case3MRows_6_len : case3MRows_6.length = 45 := by simp only [case3MRows_6, List.length_cons, List.length_nil]

theorem case3NBound_c6 (i : ℕ) (h1 : 270 ≤ i) (h2 : i < 315) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 292
    (Packed53.rangeSplit 281
      (Packed53.rangeSplit 275
        (Packed53.rangeSplit 272
          (Packed53.rangeSplit 271
            (Packed53.rangeOne case3NBound_270_ok)
            (Packed53.rangeOne case3NBound_271_ok))
          (Packed53.rangeSplit 273
            (Packed53.rangeOne case3NBound_272_ok)
            (Packed53.rangeSplit 274
              (Packed53.rangeOne case3NBound_273_ok)
              (Packed53.rangeOne case3NBound_274_ok))))
        (Packed53.rangeSplit 278
          (Packed53.rangeSplit 276
            (Packed53.rangeOne case3NBound_275_ok)
            (Packed53.rangeSplit 277
              (Packed53.rangeOne case3NBound_276_ok)
              (Packed53.rangeOne case3NBound_277_ok)))
          (Packed53.rangeSplit 279
            (Packed53.rangeOne case3NBound_278_ok)
            (Packed53.rangeSplit 280
              (Packed53.rangeOne case3NBound_279_ok)
              (Packed53.rangeOne case3NBound_280_ok)))))
      (Packed53.rangeSplit 286
        (Packed53.rangeSplit 283
          (Packed53.rangeSplit 282
            (Packed53.rangeOne case3NBound_281_ok)
            (Packed53.rangeOne case3NBound_282_ok))
          (Packed53.rangeSplit 284
            (Packed53.rangeOne case3NBound_283_ok)
            (Packed53.rangeSplit 285
              (Packed53.rangeOne case3NBound_284_ok)
              (Packed53.rangeOne case3NBound_285_ok))))
        (Packed53.rangeSplit 289
          (Packed53.rangeSplit 287
            (Packed53.rangeOne case3NBound_286_ok)
            (Packed53.rangeSplit 288
              (Packed53.rangeOne case3NBound_287_ok)
              (Packed53.rangeOne case3NBound_288_ok)))
          (Packed53.rangeSplit 290
            (Packed53.rangeOne case3NBound_289_ok)
            (Packed53.rangeSplit 291
              (Packed53.rangeOne case3NBound_290_ok)
              (Packed53.rangeOne case3NBound_291_ok))))))
    (Packed53.rangeSplit 303
      (Packed53.rangeSplit 297
        (Packed53.rangeSplit 294
          (Packed53.rangeSplit 293
            (Packed53.rangeOne case3NBound_292_ok)
            (Packed53.rangeOne case3NBound_293_ok))
          (Packed53.rangeSplit 295
            (Packed53.rangeOne case3NBound_294_ok)
            (Packed53.rangeSplit 296
              (Packed53.rangeOne case3NBound_295_ok)
              (Packed53.rangeOne case3NBound_296_ok))))
        (Packed53.rangeSplit 300
          (Packed53.rangeSplit 298
            (Packed53.rangeOne case3NBound_297_ok)
            (Packed53.rangeSplit 299
              (Packed53.rangeOne case3NBound_298_ok)
              (Packed53.rangeOne case3NBound_299_ok)))
          (Packed53.rangeSplit 301
            (Packed53.rangeOne case3NBound_300_ok)
            (Packed53.rangeSplit 302
              (Packed53.rangeOne case3NBound_301_ok)
              (Packed53.rangeOne case3NBound_302_ok)))))
      (Packed53.rangeSplit 309
        (Packed53.rangeSplit 306
          (Packed53.rangeSplit 304
            (Packed53.rangeOne case3NBound_303_ok)
            (Packed53.rangeSplit 305
              (Packed53.rangeOne case3NBound_304_ok)
              (Packed53.rangeOne case3NBound_305_ok)))
          (Packed53.rangeSplit 307
            (Packed53.rangeOne case3NBound_306_ok)
            (Packed53.rangeSplit 308
              (Packed53.rangeOne case3NBound_307_ok)
              (Packed53.rangeOne case3NBound_308_ok))))
        (Packed53.rangeSplit 312
          (Packed53.rangeSplit 310
            (Packed53.rangeOne case3NBound_309_ok)
            (Packed53.rangeSplit 311
              (Packed53.rangeOne case3NBound_310_ok)
              (Packed53.rangeOne case3NBound_311_ok)))
          (Packed53.rangeSplit 313
            (Packed53.rangeOne case3NBound_312_ok)
            (Packed53.rangeSplit 314
              (Packed53.rangeOne case3NBound_313_ok)
              (Packed53.rangeOne case3NBound_314_ok)))))))

theorem case3MRow_bind_c6 (i : ℕ) (h1 : 270 ≤ i) (h2 : i < 315) :
    case3MRows_6.getD (i - 270) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 292
    (Packed53.rangeSplit 281
      (Packed53.rangeSplit 275
        (Packed53.rangeSplit 272
          (Packed53.rangeSplit 271
            (Packed53.rangeOne case3MRow_270_bind)
            (Packed53.rangeOne case3MRow_271_bind))
          (Packed53.rangeSplit 273
            (Packed53.rangeOne case3MRow_272_bind)
            (Packed53.rangeSplit 274
              (Packed53.rangeOne case3MRow_273_bind)
              (Packed53.rangeOne case3MRow_274_bind))))
        (Packed53.rangeSplit 278
          (Packed53.rangeSplit 276
            (Packed53.rangeOne case3MRow_275_bind)
            (Packed53.rangeSplit 277
              (Packed53.rangeOne case3MRow_276_bind)
              (Packed53.rangeOne case3MRow_277_bind)))
          (Packed53.rangeSplit 279
            (Packed53.rangeOne case3MRow_278_bind)
            (Packed53.rangeSplit 280
              (Packed53.rangeOne case3MRow_279_bind)
              (Packed53.rangeOne case3MRow_280_bind)))))
      (Packed53.rangeSplit 286
        (Packed53.rangeSplit 283
          (Packed53.rangeSplit 282
            (Packed53.rangeOne case3MRow_281_bind)
            (Packed53.rangeOne case3MRow_282_bind))
          (Packed53.rangeSplit 284
            (Packed53.rangeOne case3MRow_283_bind)
            (Packed53.rangeSplit 285
              (Packed53.rangeOne case3MRow_284_bind)
              (Packed53.rangeOne case3MRow_285_bind))))
        (Packed53.rangeSplit 289
          (Packed53.rangeSplit 287
            (Packed53.rangeOne case3MRow_286_bind)
            (Packed53.rangeSplit 288
              (Packed53.rangeOne case3MRow_287_bind)
              (Packed53.rangeOne case3MRow_288_bind)))
          (Packed53.rangeSplit 290
            (Packed53.rangeOne case3MRow_289_bind)
            (Packed53.rangeSplit 291
              (Packed53.rangeOne case3MRow_290_bind)
              (Packed53.rangeOne case3MRow_291_bind))))))
    (Packed53.rangeSplit 303
      (Packed53.rangeSplit 297
        (Packed53.rangeSplit 294
          (Packed53.rangeSplit 293
            (Packed53.rangeOne case3MRow_292_bind)
            (Packed53.rangeOne case3MRow_293_bind))
          (Packed53.rangeSplit 295
            (Packed53.rangeOne case3MRow_294_bind)
            (Packed53.rangeSplit 296
              (Packed53.rangeOne case3MRow_295_bind)
              (Packed53.rangeOne case3MRow_296_bind))))
        (Packed53.rangeSplit 300
          (Packed53.rangeSplit 298
            (Packed53.rangeOne case3MRow_297_bind)
            (Packed53.rangeSplit 299
              (Packed53.rangeOne case3MRow_298_bind)
              (Packed53.rangeOne case3MRow_299_bind)))
          (Packed53.rangeSplit 301
            (Packed53.rangeOne case3MRow_300_bind)
            (Packed53.rangeSplit 302
              (Packed53.rangeOne case3MRow_301_bind)
              (Packed53.rangeOne case3MRow_302_bind)))))
      (Packed53.rangeSplit 309
        (Packed53.rangeSplit 306
          (Packed53.rangeSplit 304
            (Packed53.rangeOne case3MRow_303_bind)
            (Packed53.rangeSplit 305
              (Packed53.rangeOne case3MRow_304_bind)
              (Packed53.rangeOne case3MRow_305_bind)))
          (Packed53.rangeSplit 307
            (Packed53.rangeOne case3MRow_306_bind)
            (Packed53.rangeSplit 308
              (Packed53.rangeOne case3MRow_307_bind)
              (Packed53.rangeOne case3MRow_308_bind))))
        (Packed53.rangeSplit 312
          (Packed53.rangeSplit 310
            (Packed53.rangeOne case3MRow_309_bind)
            (Packed53.rangeSplit 311
              (Packed53.rangeOne case3MRow_310_bind)
              (Packed53.rangeOne case3MRow_311_bind)))
          (Packed53.rangeSplit 313
            (Packed53.rangeOne case3MRow_312_bind)
            (Packed53.rangeSplit 314
              (Packed53.rangeOne case3MRow_313_bind)
              (Packed53.rangeOne case3MRow_314_bind)))))))

theorem case3Row_ok_c6 (i : ℕ) (h1 : 270 ≤ i) (h2 : i < 315) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_6.getD (i - 270) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 292
    (Packed53.rangeSplit 281
      (Packed53.rangeSplit 275
        (Packed53.rangeSplit 272
          (Packed53.rangeSplit 271
            (Packed53.rangeOne case3Row_270_ok)
            (Packed53.rangeOne case3Row_271_ok))
          (Packed53.rangeSplit 273
            (Packed53.rangeOne case3Row_272_ok)
            (Packed53.rangeSplit 274
              (Packed53.rangeOne case3Row_273_ok)
              (Packed53.rangeOne case3Row_274_ok))))
        (Packed53.rangeSplit 278
          (Packed53.rangeSplit 276
            (Packed53.rangeOne case3Row_275_ok)
            (Packed53.rangeSplit 277
              (Packed53.rangeOne case3Row_276_ok)
              (Packed53.rangeOne case3Row_277_ok)))
          (Packed53.rangeSplit 279
            (Packed53.rangeOne case3Row_278_ok)
            (Packed53.rangeSplit 280
              (Packed53.rangeOne case3Row_279_ok)
              (Packed53.rangeOne case3Row_280_ok)))))
      (Packed53.rangeSplit 286
        (Packed53.rangeSplit 283
          (Packed53.rangeSplit 282
            (Packed53.rangeOne case3Row_281_ok)
            (Packed53.rangeOne case3Row_282_ok))
          (Packed53.rangeSplit 284
            (Packed53.rangeOne case3Row_283_ok)
            (Packed53.rangeSplit 285
              (Packed53.rangeOne case3Row_284_ok)
              (Packed53.rangeOne case3Row_285_ok))))
        (Packed53.rangeSplit 289
          (Packed53.rangeSplit 287
            (Packed53.rangeOne case3Row_286_ok)
            (Packed53.rangeSplit 288
              (Packed53.rangeOne case3Row_287_ok)
              (Packed53.rangeOne case3Row_288_ok)))
          (Packed53.rangeSplit 290
            (Packed53.rangeOne case3Row_289_ok)
            (Packed53.rangeSplit 291
              (Packed53.rangeOne case3Row_290_ok)
              (Packed53.rangeOne case3Row_291_ok))))))
    (Packed53.rangeSplit 303
      (Packed53.rangeSplit 297
        (Packed53.rangeSplit 294
          (Packed53.rangeSplit 293
            (Packed53.rangeOne case3Row_292_ok)
            (Packed53.rangeOne case3Row_293_ok))
          (Packed53.rangeSplit 295
            (Packed53.rangeOne case3Row_294_ok)
            (Packed53.rangeSplit 296
              (Packed53.rangeOne case3Row_295_ok)
              (Packed53.rangeOne case3Row_296_ok))))
        (Packed53.rangeSplit 300
          (Packed53.rangeSplit 298
            (Packed53.rangeOne case3Row_297_ok)
            (Packed53.rangeSplit 299
              (Packed53.rangeOne case3Row_298_ok)
              (Packed53.rangeOne case3Row_299_ok)))
          (Packed53.rangeSplit 301
            (Packed53.rangeOne case3Row_300_ok)
            (Packed53.rangeSplit 302
              (Packed53.rangeOne case3Row_301_ok)
              (Packed53.rangeOne case3Row_302_ok)))))
      (Packed53.rangeSplit 309
        (Packed53.rangeSplit 306
          (Packed53.rangeSplit 304
            (Packed53.rangeOne case3Row_303_ok)
            (Packed53.rangeSplit 305
              (Packed53.rangeOne case3Row_304_ok)
              (Packed53.rangeOne case3Row_305_ok)))
          (Packed53.rangeSplit 307
            (Packed53.rangeOne case3Row_306_ok)
            (Packed53.rangeSplit 308
              (Packed53.rangeOne case3Row_307_ok)
              (Packed53.rangeOne case3Row_308_ok))))
        (Packed53.rangeSplit 312
          (Packed53.rangeSplit 310
            (Packed53.rangeOne case3Row_309_ok)
            (Packed53.rangeSplit 311
              (Packed53.rangeOne case3Row_310_ok)
              (Packed53.rangeOne case3Row_311_ok)))
          (Packed53.rangeSplit 313
            (Packed53.rangeOne case3Row_312_ok)
            (Packed53.rangeSplit 314
              (Packed53.rangeOne case3Row_313_ok)
              (Packed53.rangeOne case3Row_314_ok)))))))

end Conjectures.Erdos.P931
