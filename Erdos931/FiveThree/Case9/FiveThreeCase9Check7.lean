module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_315 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_315_bind : case9MRow_315 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_315_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 315 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_315_ok : checkLimbsB 32 4294967296 1009 1919 315 0 (spComb 0 case9MRow_315 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_316 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_316_bind : case9MRow_316 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_316_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 316 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_316_ok : checkLimbsB 32 4294967296 1009 1919 316 0 (spComb 0 case9MRow_316 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_317 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_317_bind : case9MRow_317 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_317_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 317 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_317_ok : checkLimbsB 32 4294967296 1009 1919 317 0 (spComb 0 case9MRow_317 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_318 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_318_bind : case9MRow_318 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_318_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 318 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_318_ok : checkLimbsB 32 4294967296 1009 1919 318 0 (spComb 0 case9MRow_318 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_319 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_319_bind : case9MRow_319 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_319_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 319 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_319_ok : checkLimbsB 32 4294967296 1009 1919 319 0 (spComb 0 case9MRow_319 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_320 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_320_bind : case9MRow_320 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_320_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 320 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_320_ok : checkLimbsB 32 4294967296 1009 1919 320 0 (spComb 0 case9MRow_320 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_321 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_321_bind : case9MRow_321 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_321_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 321 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_321_ok : checkLimbsB 32 4294967296 1009 1919 321 0 (spComb 0 case9MRow_321 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_322 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_322_bind : case9MRow_322 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_322_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 322 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_322_ok : checkLimbsB 32 4294967296 1009 1919 322 0 (spComb 0 case9MRow_322 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_323 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_323_bind : case9MRow_323 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_323_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 323 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_323_ok : checkLimbsB 32 4294967296 1009 1919 323 0 (spComb 0 case9MRow_323 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_324 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_324_bind : case9MRow_324 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_324_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 324 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_324_ok : checkLimbsB 32 4294967296 1009 1919 324 0 (spComb 0 case9MRow_324 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_325 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_325_bind : case9MRow_325 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_325_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 325 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_325_ok : checkLimbsB 32 4294967296 1009 1919 325 0 (spComb 0 case9MRow_325 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_326 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_326_bind : case9MRow_326 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_326_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 326 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_326_ok : checkLimbsB 32 4294967296 1009 1919 326 0 (spComb 0 case9MRow_326 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_327 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_327_bind : case9MRow_327 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_327_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 327 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_327_ok : checkLimbsB 32 4294967296 1009 1919 327 0 (spComb 0 case9MRow_327 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_328 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_328_bind : case9MRow_328 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_328_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 328 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_328_ok : checkLimbsB 32 4294967296 1009 1919 328 0 (spComb 0 case9MRow_328 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_329 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_329_bind : case9MRow_329 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_329_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 329 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_329_ok : checkLimbsB 32 4294967296 1009 1919 329 0 (spComb 0 case9MRow_329 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_330 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_330_bind : case9MRow_330 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_330_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 330 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_330_ok : checkLimbsB 32 4294967296 1009 1919 330 0 (spComb 0 case9MRow_330 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_331 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_331_bind : case9MRow_331 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_331_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 331 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_331_ok : checkLimbsB 32 4294967296 1009 1919 331 0 (spComb 0 case9MRow_331 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_332 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_332_bind : case9MRow_332 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_332_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 332 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_332_ok : checkLimbsB 32 4294967296 1009 1919 332 0 (spComb 0 case9MRow_332 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_333 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_333_bind : case9MRow_333 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_333_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 333 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_333_ok : checkLimbsB 32 4294967296 1009 1919 333 0 (spComb 0 case9MRow_333 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_334 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_334_bind : case9MRow_334 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_334_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 334 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_334_ok : checkLimbsB 32 4294967296 1009 1919 334 0 (spComb 0 case9MRow_334 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_335 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_335_bind : case9MRow_335 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_335_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 335 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_335_ok : checkLimbsB 32 4294967296 1009 1919 335 0 (spComb 0 case9MRow_335 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_336 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_336_bind : case9MRow_336 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_336_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 336 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_336_ok : checkLimbsB 32 4294967296 1009 1919 336 0 (spComb 0 case9MRow_336 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_337 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_337_bind : case9MRow_337 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_337_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 337 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_337_ok : checkLimbsB 32 4294967296 1009 1919 337 0 (spComb 0 case9MRow_337 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_338 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_338_bind : case9MRow_338 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_338_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 338 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_338_ok : checkLimbsB 32 4294967296 1009 1919 338 0 (spComb 0 case9MRow_338 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_339 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_339_bind : case9MRow_339 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_339_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 339 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_339_ok : checkLimbsB 32 4294967296 1009 1919 339 0 (spComb 0 case9MRow_339 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_340 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_340_bind : case9MRow_340 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_340_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 340 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_340_ok : checkLimbsB 32 4294967296 1009 1919 340 0 (spComb 0 case9MRow_340 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_341 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_341_bind : case9MRow_341 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_341_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 341 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_341_ok : checkLimbsB 32 4294967296 1009 1919 341 0 (spComb 0 case9MRow_341 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_342 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_342_bind : case9MRow_342 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_342_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 342 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_342_ok : checkLimbsB 32 4294967296 1009 1919 342 0 (spComb 0 case9MRow_342 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_343 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_343_bind : case9MRow_343 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_343_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 343 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_343_ok : checkLimbsB 32 4294967296 1009 1919 343 0 (spComb 0 case9MRow_343 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_344 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_344_bind : case9MRow_344 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_344_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 344 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_344_ok : checkLimbsB 32 4294967296 1009 1919 344 0 (spComb 0 case9MRow_344 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_345 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_345_bind : case9MRow_345 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_345_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 345 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_345_ok : checkLimbsB 32 4294967296 1009 1919 345 0 (spComb 0 case9MRow_345 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_346 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_346_bind : case9MRow_346 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_346_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 346 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_346_ok : checkLimbsB 32 4294967296 1009 1919 346 0 (spComb 0 case9MRow_346 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_347 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_347_bind : case9MRow_347 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_347_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 347 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_347_ok : checkLimbsB 32 4294967296 1009 1919 347 0 (spComb 0 case9MRow_347 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_348 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_348_bind : case9MRow_348 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_348_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 348 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_348_ok : checkLimbsB 32 4294967296 1009 1919 348 0 (spComb 0 case9MRow_348 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_349 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_349_bind : case9MRow_349 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_349_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 349 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_349_ok : checkLimbsB 32 4294967296 1009 1919 349 0 (spComb 0 case9MRow_349 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_350 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_350_bind : case9MRow_350 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_350_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 350 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_350_ok : checkLimbsB 32 4294967296 1009 1919 350 0 (spComb 0 case9MRow_350 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_351 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_351_bind : case9MRow_351 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_351_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 351 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_351_ok : checkLimbsB 32 4294967296 1009 1919 351 0 (spComb 0 case9MRow_351 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_352 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_352_bind : case9MRow_352 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_352_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 352 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_352_ok : checkLimbsB 32 4294967296 1009 1919 352 0 (spComb 0 case9MRow_352 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_353 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_353_bind : case9MRow_353 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_353_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 353 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_353_ok : checkLimbsB 32 4294967296 1009 1919 353 0 (spComb 0 case9MRow_353 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_354 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_354_bind : case9MRow_354 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_354_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 354 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_354_ok : checkLimbsB 32 4294967296 1009 1919 354 0 (spComb 0 case9MRow_354 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_355 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_355_bind : case9MRow_355 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_355_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 355 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_355_ok : checkLimbsB 32 4294967296 1009 1919 355 0 (spComb 0 case9MRow_355 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_356 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_356_bind : case9MRow_356 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_356_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 356 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_356_ok : checkLimbsB 32 4294967296 1009 1919 356 0 (spComb 0 case9MRow_356 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_357 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_357_bind : case9MRow_357 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_357_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 357 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_357_ok : checkLimbsB 32 4294967296 1009 1919 357 0 (spComb 0 case9MRow_357 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_358 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_358_bind : case9MRow_358 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_358_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 358 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_358_ok : checkLimbsB 32 4294967296 1009 1919 358 0 (spComb 0 case9MRow_358 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_359 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_359_bind : case9MRow_359 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_359_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 359 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_359_ok : checkLimbsB 32 4294967296 1009 1919 359 0 (spComb 0 case9MRow_359 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
