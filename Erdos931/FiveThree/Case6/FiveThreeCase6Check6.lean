module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_270 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_270_bind : case6MRow_270 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_270_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 270 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_270_ok : checkLimbsB 32 4294967296 1009 1601 270 0 (spComb 0 case6MRow_270 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_271 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_271_bind : case6MRow_271 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_271_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 271 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_271_ok : checkLimbsB 32 4294967296 1009 1601 271 0 (spComb 0 case6MRow_271 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_272 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_272_bind : case6MRow_272 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_272_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 272 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_272_ok : checkLimbsB 32 4294967296 1009 1601 272 0 (spComb 0 case6MRow_272 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_273 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_273_bind : case6MRow_273 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_273_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 273 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_273_ok : checkLimbsB 32 4294967296 1009 1601 273 0 (spComb 0 case6MRow_273 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_274 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_274_bind : case6MRow_274 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_274_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 274 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_274_ok : checkLimbsB 32 4294967296 1009 1601 274 0 (spComb 0 case6MRow_274 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_275 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_275_bind : case6MRow_275 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_275_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 275 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_275_ok : checkLimbsB 32 4294967296 1009 1601 275 0 (spComb 0 case6MRow_275 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_276 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_276_bind : case6MRow_276 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_276_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 276 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_276_ok : checkLimbsB 32 4294967296 1009 1601 276 0 (spComb 0 case6MRow_276 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_277 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_277_bind : case6MRow_277 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_277_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 277 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_277_ok : checkLimbsB 32 4294967296 1009 1601 277 0 (spComb 0 case6MRow_277 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_278 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_278_bind : case6MRow_278 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_278_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 278 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_278_ok : checkLimbsB 32 4294967296 1009 1601 278 0 (spComb 0 case6MRow_278 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_279 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_279_bind : case6MRow_279 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_279_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 279 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_279_ok : checkLimbsB 32 4294967296 1009 1601 279 0 (spComb 0 case6MRow_279 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_280 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_280_bind : case6MRow_280 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_280_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 280 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_280_ok : checkLimbsB 32 4294967296 1009 1601 280 0 (spComb 0 case6MRow_280 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_281 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_281_bind : case6MRow_281 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_281_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 281 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_281_ok : checkLimbsB 32 4294967296 1009 1601 281 0 (spComb 0 case6MRow_281 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_282 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_282_bind : case6MRow_282 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_282_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 282 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_282_ok : checkLimbsB 32 4294967296 1009 1601 282 0 (spComb 0 case6MRow_282 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_283 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_283_bind : case6MRow_283 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_283_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 283 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_283_ok : checkLimbsB 32 4294967296 1009 1601 283 0 (spComb 0 case6MRow_283 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_284 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_284_bind : case6MRow_284 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_284_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 284 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_284_ok : checkLimbsB 32 4294967296 1009 1601 284 0 (spComb 0 case6MRow_284 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_285 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_285_bind : case6MRow_285 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_285_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 285 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_285_ok : checkLimbsB 32 4294967296 1009 1601 285 0 (spComb 0 case6MRow_285 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_286 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_286_bind : case6MRow_286 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_286_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 286 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_286_ok : checkLimbsB 32 4294967296 1009 1601 286 0 (spComb 0 case6MRow_286 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_287 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_287_bind : case6MRow_287 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_287_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 287 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_287_ok : checkLimbsB 32 4294967296 1009 1601 287 0 (spComb 0 case6MRow_287 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_288 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_288_bind : case6MRow_288 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_288_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 288 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_288_ok : checkLimbsB 32 4294967296 1009 1601 288 0 (spComb 0 case6MRow_288 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_289 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_289_bind : case6MRow_289 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_289_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 289 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_289_ok : checkLimbsB 32 4294967296 1009 1601 289 0 (spComb 0 case6MRow_289 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_290 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_290_bind : case6MRow_290 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_290_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 290 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_290_ok : checkLimbsB 32 4294967296 1009 1601 290 0 (spComb 0 case6MRow_290 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_291 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_291_bind : case6MRow_291 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_291_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 291 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_291_ok : checkLimbsB 32 4294967296 1009 1601 291 0 (spComb 0 case6MRow_291 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_292 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_292_bind : case6MRow_292 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_292_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 292 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_292_ok : checkLimbsB 32 4294967296 1009 1601 292 0 (spComb 0 case6MRow_292 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_293 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_293_bind : case6MRow_293 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_293_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 293 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_293_ok : checkLimbsB 32 4294967296 1009 1601 293 0 (spComb 0 case6MRow_293 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_294 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_294_bind : case6MRow_294 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_294_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 294 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_294_ok : checkLimbsB 32 4294967296 1009 1601 294 0 (spComb 0 case6MRow_294 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_295 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_295_bind : case6MRow_295 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_295_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 295 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_295_ok : checkLimbsB 32 4294967296 1009 1601 295 0 (spComb 0 case6MRow_295 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_296 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_296_bind : case6MRow_296 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_296_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 296 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_296_ok : checkLimbsB 32 4294967296 1009 1601 296 0 (spComb 0 case6MRow_296 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_297 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_297_bind : case6MRow_297 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_297_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 297 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_297_ok : checkLimbsB 32 4294967296 1009 1601 297 0 (spComb 0 case6MRow_297 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_298 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_298_bind : case6MRow_298 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_298_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 298 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_298_ok : checkLimbsB 32 4294967296 1009 1601 298 0 (spComb 0 case6MRow_298 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_299 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_299_bind : case6MRow_299 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_299_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 299 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_299_ok : checkLimbsB 32 4294967296 1009 1601 299 0 (spComb 0 case6MRow_299 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_300 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_300_bind : case6MRow_300 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_300_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 300 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_300_ok : checkLimbsB 32 4294967296 1009 1601 300 0 (spComb 0 case6MRow_300 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_301 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_301_bind : case6MRow_301 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_301_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 301 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_301_ok : checkLimbsB 32 4294967296 1009 1601 301 0 (spComb 0 case6MRow_301 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_302 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_302_bind : case6MRow_302 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_302_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 302 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_302_ok : checkLimbsB 32 4294967296 1009 1601 302 0 (spComb 0 case6MRow_302 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_303 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_303_bind : case6MRow_303 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_303_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 303 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_303_ok : checkLimbsB 32 4294967296 1009 1601 303 0 (spComb 0 case6MRow_303 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_304 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_304_bind : case6MRow_304 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_304_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 304 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_304_ok : checkLimbsB 32 4294967296 1009 1601 304 0 (spComb 0 case6MRow_304 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_305 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_305_bind : case6MRow_305 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_305_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 305 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_305_ok : checkLimbsB 32 4294967296 1009 1601 305 0 (spComb 0 case6MRow_305 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_306 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_306_bind : case6MRow_306 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_306_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 306 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_306_ok : checkLimbsB 32 4294967296 1009 1601 306 0 (spComb 0 case6MRow_306 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_307 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_307_bind : case6MRow_307 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_307_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 307 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_307_ok : checkLimbsB 32 4294967296 1009 1601 307 0 (spComb 0 case6MRow_307 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_308 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_308_bind : case6MRow_308 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_308_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 308 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_308_ok : checkLimbsB 32 4294967296 1009 1601 308 0 (spComb 0 case6MRow_308 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_309 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_309_bind : case6MRow_309 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_309_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 309 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_309_ok : checkLimbsB 32 4294967296 1009 1601 309 0 (spComb 0 case6MRow_309 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_310 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_310_bind : case6MRow_310 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_310_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 310 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_310_ok : checkLimbsB 32 4294967296 1009 1601 310 0 (spComb 0 case6MRow_310 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_311 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_311_bind : case6MRow_311 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_311_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 311 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_311_ok : checkLimbsB 32 4294967296 1009 1601 311 0 (spComb 0 case6MRow_311 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_312 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_312_bind : case6MRow_312 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_312_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 312 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_312_ok : checkLimbsB 32 4294967296 1009 1601 312 0 (spComb 0 case6MRow_312 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_313 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_313_bind : case6MRow_313 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_313_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 313 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_313_ok : checkLimbsB 32 4294967296 1009 1601 313 0 (spComb 0 case6MRow_313 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_314 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_314_bind : case6MRow_314 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_314_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 314 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_314_ok : checkLimbsB 32 4294967296 1009 1601 314 0 (spComb 0 case6MRow_314 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_6 : List (List ℕ) := [
  case6MRow_270, case6MRow_271, case6MRow_272, case6MRow_273, case6MRow_274, case6MRow_275, case6MRow_276, case6MRow_277,
  case6MRow_278, case6MRow_279, case6MRow_280, case6MRow_281, case6MRow_282, case6MRow_283, case6MRow_284, case6MRow_285,
  case6MRow_286, case6MRow_287, case6MRow_288, case6MRow_289, case6MRow_290, case6MRow_291, case6MRow_292, case6MRow_293,
  case6MRow_294, case6MRow_295, case6MRow_296, case6MRow_297, case6MRow_298, case6MRow_299, case6MRow_300, case6MRow_301,
  case6MRow_302, case6MRow_303, case6MRow_304, case6MRow_305, case6MRow_306, case6MRow_307, case6MRow_308, case6MRow_309,
  case6MRow_310, case6MRow_311, case6MRow_312, case6MRow_313, case6MRow_314
]
theorem case6MRows_6_len : case6MRows_6.length = 45 := by simp only [case6MRows_6, List.length_cons, List.length_nil]

theorem case6NBound_c6 (i : ℕ) (h1 : 270 ≤ i) (h2 : i < 315) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 292
    (Packed53.rangeSplit 281
      (Packed53.rangeSplit 275
        (Packed53.rangeSplit 272
          (Packed53.rangeSplit 271
            (Packed53.rangeOne case6NBound_270_ok)
            (Packed53.rangeOne case6NBound_271_ok))
          (Packed53.rangeSplit 273
            (Packed53.rangeOne case6NBound_272_ok)
            (Packed53.rangeSplit 274
              (Packed53.rangeOne case6NBound_273_ok)
              (Packed53.rangeOne case6NBound_274_ok))))
        (Packed53.rangeSplit 278
          (Packed53.rangeSplit 276
            (Packed53.rangeOne case6NBound_275_ok)
            (Packed53.rangeSplit 277
              (Packed53.rangeOne case6NBound_276_ok)
              (Packed53.rangeOne case6NBound_277_ok)))
          (Packed53.rangeSplit 279
            (Packed53.rangeOne case6NBound_278_ok)
            (Packed53.rangeSplit 280
              (Packed53.rangeOne case6NBound_279_ok)
              (Packed53.rangeOne case6NBound_280_ok)))))
      (Packed53.rangeSplit 286
        (Packed53.rangeSplit 283
          (Packed53.rangeSplit 282
            (Packed53.rangeOne case6NBound_281_ok)
            (Packed53.rangeOne case6NBound_282_ok))
          (Packed53.rangeSplit 284
            (Packed53.rangeOne case6NBound_283_ok)
            (Packed53.rangeSplit 285
              (Packed53.rangeOne case6NBound_284_ok)
              (Packed53.rangeOne case6NBound_285_ok))))
        (Packed53.rangeSplit 289
          (Packed53.rangeSplit 287
            (Packed53.rangeOne case6NBound_286_ok)
            (Packed53.rangeSplit 288
              (Packed53.rangeOne case6NBound_287_ok)
              (Packed53.rangeOne case6NBound_288_ok)))
          (Packed53.rangeSplit 290
            (Packed53.rangeOne case6NBound_289_ok)
            (Packed53.rangeSplit 291
              (Packed53.rangeOne case6NBound_290_ok)
              (Packed53.rangeOne case6NBound_291_ok))))))
    (Packed53.rangeSplit 303
      (Packed53.rangeSplit 297
        (Packed53.rangeSplit 294
          (Packed53.rangeSplit 293
            (Packed53.rangeOne case6NBound_292_ok)
            (Packed53.rangeOne case6NBound_293_ok))
          (Packed53.rangeSplit 295
            (Packed53.rangeOne case6NBound_294_ok)
            (Packed53.rangeSplit 296
              (Packed53.rangeOne case6NBound_295_ok)
              (Packed53.rangeOne case6NBound_296_ok))))
        (Packed53.rangeSplit 300
          (Packed53.rangeSplit 298
            (Packed53.rangeOne case6NBound_297_ok)
            (Packed53.rangeSplit 299
              (Packed53.rangeOne case6NBound_298_ok)
              (Packed53.rangeOne case6NBound_299_ok)))
          (Packed53.rangeSplit 301
            (Packed53.rangeOne case6NBound_300_ok)
            (Packed53.rangeSplit 302
              (Packed53.rangeOne case6NBound_301_ok)
              (Packed53.rangeOne case6NBound_302_ok)))))
      (Packed53.rangeSplit 309
        (Packed53.rangeSplit 306
          (Packed53.rangeSplit 304
            (Packed53.rangeOne case6NBound_303_ok)
            (Packed53.rangeSplit 305
              (Packed53.rangeOne case6NBound_304_ok)
              (Packed53.rangeOne case6NBound_305_ok)))
          (Packed53.rangeSplit 307
            (Packed53.rangeOne case6NBound_306_ok)
            (Packed53.rangeSplit 308
              (Packed53.rangeOne case6NBound_307_ok)
              (Packed53.rangeOne case6NBound_308_ok))))
        (Packed53.rangeSplit 312
          (Packed53.rangeSplit 310
            (Packed53.rangeOne case6NBound_309_ok)
            (Packed53.rangeSplit 311
              (Packed53.rangeOne case6NBound_310_ok)
              (Packed53.rangeOne case6NBound_311_ok)))
          (Packed53.rangeSplit 313
            (Packed53.rangeOne case6NBound_312_ok)
            (Packed53.rangeSplit 314
              (Packed53.rangeOne case6NBound_313_ok)
              (Packed53.rangeOne case6NBound_314_ok)))))))

theorem case6MRow_bind_c6 (i : ℕ) (h1 : 270 ≤ i) (h2 : i < 315) :
    case6MRows_6.getD (i - 270) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 292
    (Packed53.rangeSplit 281
      (Packed53.rangeSplit 275
        (Packed53.rangeSplit 272
          (Packed53.rangeSplit 271
            (Packed53.rangeOne case6MRow_270_bind)
            (Packed53.rangeOne case6MRow_271_bind))
          (Packed53.rangeSplit 273
            (Packed53.rangeOne case6MRow_272_bind)
            (Packed53.rangeSplit 274
              (Packed53.rangeOne case6MRow_273_bind)
              (Packed53.rangeOne case6MRow_274_bind))))
        (Packed53.rangeSplit 278
          (Packed53.rangeSplit 276
            (Packed53.rangeOne case6MRow_275_bind)
            (Packed53.rangeSplit 277
              (Packed53.rangeOne case6MRow_276_bind)
              (Packed53.rangeOne case6MRow_277_bind)))
          (Packed53.rangeSplit 279
            (Packed53.rangeOne case6MRow_278_bind)
            (Packed53.rangeSplit 280
              (Packed53.rangeOne case6MRow_279_bind)
              (Packed53.rangeOne case6MRow_280_bind)))))
      (Packed53.rangeSplit 286
        (Packed53.rangeSplit 283
          (Packed53.rangeSplit 282
            (Packed53.rangeOne case6MRow_281_bind)
            (Packed53.rangeOne case6MRow_282_bind))
          (Packed53.rangeSplit 284
            (Packed53.rangeOne case6MRow_283_bind)
            (Packed53.rangeSplit 285
              (Packed53.rangeOne case6MRow_284_bind)
              (Packed53.rangeOne case6MRow_285_bind))))
        (Packed53.rangeSplit 289
          (Packed53.rangeSplit 287
            (Packed53.rangeOne case6MRow_286_bind)
            (Packed53.rangeSplit 288
              (Packed53.rangeOne case6MRow_287_bind)
              (Packed53.rangeOne case6MRow_288_bind)))
          (Packed53.rangeSplit 290
            (Packed53.rangeOne case6MRow_289_bind)
            (Packed53.rangeSplit 291
              (Packed53.rangeOne case6MRow_290_bind)
              (Packed53.rangeOne case6MRow_291_bind))))))
    (Packed53.rangeSplit 303
      (Packed53.rangeSplit 297
        (Packed53.rangeSplit 294
          (Packed53.rangeSplit 293
            (Packed53.rangeOne case6MRow_292_bind)
            (Packed53.rangeOne case6MRow_293_bind))
          (Packed53.rangeSplit 295
            (Packed53.rangeOne case6MRow_294_bind)
            (Packed53.rangeSplit 296
              (Packed53.rangeOne case6MRow_295_bind)
              (Packed53.rangeOne case6MRow_296_bind))))
        (Packed53.rangeSplit 300
          (Packed53.rangeSplit 298
            (Packed53.rangeOne case6MRow_297_bind)
            (Packed53.rangeSplit 299
              (Packed53.rangeOne case6MRow_298_bind)
              (Packed53.rangeOne case6MRow_299_bind)))
          (Packed53.rangeSplit 301
            (Packed53.rangeOne case6MRow_300_bind)
            (Packed53.rangeSplit 302
              (Packed53.rangeOne case6MRow_301_bind)
              (Packed53.rangeOne case6MRow_302_bind)))))
      (Packed53.rangeSplit 309
        (Packed53.rangeSplit 306
          (Packed53.rangeSplit 304
            (Packed53.rangeOne case6MRow_303_bind)
            (Packed53.rangeSplit 305
              (Packed53.rangeOne case6MRow_304_bind)
              (Packed53.rangeOne case6MRow_305_bind)))
          (Packed53.rangeSplit 307
            (Packed53.rangeOne case6MRow_306_bind)
            (Packed53.rangeSplit 308
              (Packed53.rangeOne case6MRow_307_bind)
              (Packed53.rangeOne case6MRow_308_bind))))
        (Packed53.rangeSplit 312
          (Packed53.rangeSplit 310
            (Packed53.rangeOne case6MRow_309_bind)
            (Packed53.rangeSplit 311
              (Packed53.rangeOne case6MRow_310_bind)
              (Packed53.rangeOne case6MRow_311_bind)))
          (Packed53.rangeSplit 313
            (Packed53.rangeOne case6MRow_312_bind)
            (Packed53.rangeSplit 314
              (Packed53.rangeOne case6MRow_313_bind)
              (Packed53.rangeOne case6MRow_314_bind)))))))

theorem case6Row_ok_c6 (i : ℕ) (h1 : 270 ≤ i) (h2 : i < 315) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_6.getD (i - 270) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 292
    (Packed53.rangeSplit 281
      (Packed53.rangeSplit 275
        (Packed53.rangeSplit 272
          (Packed53.rangeSplit 271
            (Packed53.rangeOne case6Row_270_ok)
            (Packed53.rangeOne case6Row_271_ok))
          (Packed53.rangeSplit 273
            (Packed53.rangeOne case6Row_272_ok)
            (Packed53.rangeSplit 274
              (Packed53.rangeOne case6Row_273_ok)
              (Packed53.rangeOne case6Row_274_ok))))
        (Packed53.rangeSplit 278
          (Packed53.rangeSplit 276
            (Packed53.rangeOne case6Row_275_ok)
            (Packed53.rangeSplit 277
              (Packed53.rangeOne case6Row_276_ok)
              (Packed53.rangeOne case6Row_277_ok)))
          (Packed53.rangeSplit 279
            (Packed53.rangeOne case6Row_278_ok)
            (Packed53.rangeSplit 280
              (Packed53.rangeOne case6Row_279_ok)
              (Packed53.rangeOne case6Row_280_ok)))))
      (Packed53.rangeSplit 286
        (Packed53.rangeSplit 283
          (Packed53.rangeSplit 282
            (Packed53.rangeOne case6Row_281_ok)
            (Packed53.rangeOne case6Row_282_ok))
          (Packed53.rangeSplit 284
            (Packed53.rangeOne case6Row_283_ok)
            (Packed53.rangeSplit 285
              (Packed53.rangeOne case6Row_284_ok)
              (Packed53.rangeOne case6Row_285_ok))))
        (Packed53.rangeSplit 289
          (Packed53.rangeSplit 287
            (Packed53.rangeOne case6Row_286_ok)
            (Packed53.rangeSplit 288
              (Packed53.rangeOne case6Row_287_ok)
              (Packed53.rangeOne case6Row_288_ok)))
          (Packed53.rangeSplit 290
            (Packed53.rangeOne case6Row_289_ok)
            (Packed53.rangeSplit 291
              (Packed53.rangeOne case6Row_290_ok)
              (Packed53.rangeOne case6Row_291_ok))))))
    (Packed53.rangeSplit 303
      (Packed53.rangeSplit 297
        (Packed53.rangeSplit 294
          (Packed53.rangeSplit 293
            (Packed53.rangeOne case6Row_292_ok)
            (Packed53.rangeOne case6Row_293_ok))
          (Packed53.rangeSplit 295
            (Packed53.rangeOne case6Row_294_ok)
            (Packed53.rangeSplit 296
              (Packed53.rangeOne case6Row_295_ok)
              (Packed53.rangeOne case6Row_296_ok))))
        (Packed53.rangeSplit 300
          (Packed53.rangeSplit 298
            (Packed53.rangeOne case6Row_297_ok)
            (Packed53.rangeSplit 299
              (Packed53.rangeOne case6Row_298_ok)
              (Packed53.rangeOne case6Row_299_ok)))
          (Packed53.rangeSplit 301
            (Packed53.rangeOne case6Row_300_ok)
            (Packed53.rangeSplit 302
              (Packed53.rangeOne case6Row_301_ok)
              (Packed53.rangeOne case6Row_302_ok)))))
      (Packed53.rangeSplit 309
        (Packed53.rangeSplit 306
          (Packed53.rangeSplit 304
            (Packed53.rangeOne case6Row_303_ok)
            (Packed53.rangeSplit 305
              (Packed53.rangeOne case6Row_304_ok)
              (Packed53.rangeOne case6Row_305_ok)))
          (Packed53.rangeSplit 307
            (Packed53.rangeOne case6Row_306_ok)
            (Packed53.rangeSplit 308
              (Packed53.rangeOne case6Row_307_ok)
              (Packed53.rangeOne case6Row_308_ok))))
        (Packed53.rangeSplit 312
          (Packed53.rangeSplit 310
            (Packed53.rangeOne case6Row_309_ok)
            (Packed53.rangeSplit 311
              (Packed53.rangeOne case6Row_310_ok)
              (Packed53.rangeOne case6Row_311_ok)))
          (Packed53.rangeSplit 313
            (Packed53.rangeOne case6Row_312_ok)
            (Packed53.rangeSplit 314
              (Packed53.rangeOne case6Row_313_ok)
              (Packed53.rangeOne case6Row_314_ok)))))))

end Conjectures.Erdos.P931
