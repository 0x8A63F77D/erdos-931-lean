module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_270 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_270_bind : case9MRow_270 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_270_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 270 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_270_ok : checkLimbsB 32 4294967296 1009 1919 270 0 (spComb 0 case9MRow_270 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_271 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_271_bind : case9MRow_271 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_271_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 271 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_271_ok : checkLimbsB 32 4294967296 1009 1919 271 0 (spComb 0 case9MRow_271 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_272 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_272_bind : case9MRow_272 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_272_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 272 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_272_ok : checkLimbsB 32 4294967296 1009 1919 272 0 (spComb 0 case9MRow_272 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_273 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_273_bind : case9MRow_273 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_273_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 273 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_273_ok : checkLimbsB 32 4294967296 1009 1919 273 0 (spComb 0 case9MRow_273 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_274 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_274_bind : case9MRow_274 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_274_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 274 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_274_ok : checkLimbsB 32 4294967296 1009 1919 274 0 (spComb 0 case9MRow_274 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_275 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_275_bind : case9MRow_275 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_275_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 275 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_275_ok : checkLimbsB 32 4294967296 1009 1919 275 0 (spComb 0 case9MRow_275 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_276 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_276_bind : case9MRow_276 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_276_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 276 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_276_ok : checkLimbsB 32 4294967296 1009 1919 276 0 (spComb 0 case9MRow_276 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_277 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_277_bind : case9MRow_277 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_277_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 277 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_277_ok : checkLimbsB 32 4294967296 1009 1919 277 0 (spComb 0 case9MRow_277 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_278 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_278_bind : case9MRow_278 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_278_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 278 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_278_ok : checkLimbsB 32 4294967296 1009 1919 278 0 (spComb 0 case9MRow_278 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_279 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_279_bind : case9MRow_279 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_279_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 279 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_279_ok : checkLimbsB 32 4294967296 1009 1919 279 0 (spComb 0 case9MRow_279 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_280 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_280_bind : case9MRow_280 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_280_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 280 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_280_ok : checkLimbsB 32 4294967296 1009 1919 280 0 (spComb 0 case9MRow_280 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_281 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_281_bind : case9MRow_281 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_281_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 281 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_281_ok : checkLimbsB 32 4294967296 1009 1919 281 0 (spComb 0 case9MRow_281 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_282 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_282_bind : case9MRow_282 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_282_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 282 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_282_ok : checkLimbsB 32 4294967296 1009 1919 282 0 (spComb 0 case9MRow_282 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_283 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_283_bind : case9MRow_283 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_283_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 283 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_283_ok : checkLimbsB 32 4294967296 1009 1919 283 0 (spComb 0 case9MRow_283 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_284 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_284_bind : case9MRow_284 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_284_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 284 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_284_ok : checkLimbsB 32 4294967296 1009 1919 284 0 (spComb 0 case9MRow_284 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_285 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_285_bind : case9MRow_285 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_285_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 285 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_285_ok : checkLimbsB 32 4294967296 1009 1919 285 0 (spComb 0 case9MRow_285 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_286 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_286_bind : case9MRow_286 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_286_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 286 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_286_ok : checkLimbsB 32 4294967296 1009 1919 286 0 (spComb 0 case9MRow_286 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_287 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_287_bind : case9MRow_287 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_287_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 287 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_287_ok : checkLimbsB 32 4294967296 1009 1919 287 0 (spComb 0 case9MRow_287 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_288 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_288_bind : case9MRow_288 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_288_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 288 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_288_ok : checkLimbsB 32 4294967296 1009 1919 288 0 (spComb 0 case9MRow_288 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_289 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_289_bind : case9MRow_289 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_289_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 289 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_289_ok : checkLimbsB 32 4294967296 1009 1919 289 0 (spComb 0 case9MRow_289 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_290 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_290_bind : case9MRow_290 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_290_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 290 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_290_ok : checkLimbsB 32 4294967296 1009 1919 290 0 (spComb 0 case9MRow_290 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_291 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_291_bind : case9MRow_291 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_291_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 291 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_291_ok : checkLimbsB 32 4294967296 1009 1919 291 0 (spComb 0 case9MRow_291 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_292 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_292_bind : case9MRow_292 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_292_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 292 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_292_ok : checkLimbsB 32 4294967296 1009 1919 292 0 (spComb 0 case9MRow_292 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_293 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_293_bind : case9MRow_293 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_293_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 293 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_293_ok : checkLimbsB 32 4294967296 1009 1919 293 0 (spComb 0 case9MRow_293 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_294 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_294_bind : case9MRow_294 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_294_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 294 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_294_ok : checkLimbsB 32 4294967296 1009 1919 294 0 (spComb 0 case9MRow_294 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_295 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_295_bind : case9MRow_295 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_295_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 295 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_295_ok : checkLimbsB 32 4294967296 1009 1919 295 0 (spComb 0 case9MRow_295 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_296 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_296_bind : case9MRow_296 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_296_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 296 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_296_ok : checkLimbsB 32 4294967296 1009 1919 296 0 (spComb 0 case9MRow_296 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_297 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_297_bind : case9MRow_297 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_297_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 297 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_297_ok : checkLimbsB 32 4294967296 1009 1919 297 0 (spComb 0 case9MRow_297 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_298 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_298_bind : case9MRow_298 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_298_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 298 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_298_ok : checkLimbsB 32 4294967296 1009 1919 298 0 (spComb 0 case9MRow_298 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_299 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_299_bind : case9MRow_299 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_299_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 299 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_299_ok : checkLimbsB 32 4294967296 1009 1919 299 0 (spComb 0 case9MRow_299 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_300 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_300_bind : case9MRow_300 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_300_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 300 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_300_ok : checkLimbsB 32 4294967296 1009 1919 300 0 (spComb 0 case9MRow_300 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_301 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_301_bind : case9MRow_301 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_301_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 301 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_301_ok : checkLimbsB 32 4294967296 1009 1919 301 0 (spComb 0 case9MRow_301 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_302 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_302_bind : case9MRow_302 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_302_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 302 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_302_ok : checkLimbsB 32 4294967296 1009 1919 302 0 (spComb 0 case9MRow_302 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_303 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_303_bind : case9MRow_303 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_303_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 303 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_303_ok : checkLimbsB 32 4294967296 1009 1919 303 0 (spComb 0 case9MRow_303 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_304 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_304_bind : case9MRow_304 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_304_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 304 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_304_ok : checkLimbsB 32 4294967296 1009 1919 304 0 (spComb 0 case9MRow_304 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_305 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_305_bind : case9MRow_305 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_305_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 305 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_305_ok : checkLimbsB 32 4294967296 1009 1919 305 0 (spComb 0 case9MRow_305 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_306 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_306_bind : case9MRow_306 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_306_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 306 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_306_ok : checkLimbsB 32 4294967296 1009 1919 306 0 (spComb 0 case9MRow_306 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_307 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_307_bind : case9MRow_307 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_307_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 307 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_307_ok : checkLimbsB 32 4294967296 1009 1919 307 0 (spComb 0 case9MRow_307 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_308 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_308_bind : case9MRow_308 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_308_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 308 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_308_ok : checkLimbsB 32 4294967296 1009 1919 308 0 (spComb 0 case9MRow_308 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_309 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_309_bind : case9MRow_309 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_309_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 309 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_309_ok : checkLimbsB 32 4294967296 1009 1919 309 0 (spComb 0 case9MRow_309 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_310 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_310_bind : case9MRow_310 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_310_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 310 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_310_ok : checkLimbsB 32 4294967296 1009 1919 310 0 (spComb 0 case9MRow_310 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_311 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_311_bind : case9MRow_311 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_311_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 311 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_311_ok : checkLimbsB 32 4294967296 1009 1919 311 0 (spComb 0 case9MRow_311 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_312 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_312_bind : case9MRow_312 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_312_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 312 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_312_ok : checkLimbsB 32 4294967296 1009 1919 312 0 (spComb 0 case9MRow_312 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_313 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_313_bind : case9MRow_313 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_313_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 313 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_313_ok : checkLimbsB 32 4294967296 1009 1919 313 0 (spComb 0 case9MRow_313 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_314 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_314_bind : case9MRow_314 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_314_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 314 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_314_ok : checkLimbsB 32 4294967296 1009 1919 314 0 (spComb 0 case9MRow_314 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
