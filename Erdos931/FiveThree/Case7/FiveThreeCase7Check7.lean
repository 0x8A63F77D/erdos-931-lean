module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_315 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_315_bind : case7MRow_315 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_315_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 315 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_315_ok : checkLimbsB 32 4294967296 1009 1601 315 0 (spComb 0 case7MRow_315 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_316 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_316_bind : case7MRow_316 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_316_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 316 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_316_ok : checkLimbsB 32 4294967296 1009 1601 316 0 (spComb 0 case7MRow_316 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_317 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_317_bind : case7MRow_317 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_317_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 317 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_317_ok : checkLimbsB 32 4294967296 1009 1601 317 0 (spComb 0 case7MRow_317 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_318 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_318_bind : case7MRow_318 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_318_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 318 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_318_ok : checkLimbsB 32 4294967296 1009 1601 318 0 (spComb 0 case7MRow_318 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_319 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_319_bind : case7MRow_319 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_319_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 319 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_319_ok : checkLimbsB 32 4294967296 1009 1601 319 0 (spComb 0 case7MRow_319 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_320 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_320_bind : case7MRow_320 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_320_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 320 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_320_ok : checkLimbsB 32 4294967296 1009 1601 320 0 (spComb 0 case7MRow_320 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_321 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_321_bind : case7MRow_321 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_321_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 321 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_321_ok : checkLimbsB 32 4294967296 1009 1601 321 0 (spComb 0 case7MRow_321 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_322 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_322_bind : case7MRow_322 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_322_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 322 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_322_ok : checkLimbsB 32 4294967296 1009 1601 322 0 (spComb 0 case7MRow_322 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_323 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_323_bind : case7MRow_323 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_323_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 323 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_323_ok : checkLimbsB 32 4294967296 1009 1601 323 0 (spComb 0 case7MRow_323 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_324 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_324_bind : case7MRow_324 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_324_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 324 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_324_ok : checkLimbsB 32 4294967296 1009 1601 324 0 (spComb 0 case7MRow_324 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_325 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_325_bind : case7MRow_325 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_325_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 325 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_325_ok : checkLimbsB 32 4294967296 1009 1601 325 0 (spComb 0 case7MRow_325 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_326 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_326_bind : case7MRow_326 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_326_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 326 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_326_ok : checkLimbsB 32 4294967296 1009 1601 326 0 (spComb 0 case7MRow_326 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_327 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_327_bind : case7MRow_327 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_327_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 327 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_327_ok : checkLimbsB 32 4294967296 1009 1601 327 0 (spComb 0 case7MRow_327 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_328 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_328_bind : case7MRow_328 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_328_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 328 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_328_ok : checkLimbsB 32 4294967296 1009 1601 328 0 (spComb 0 case7MRow_328 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_329 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_329_bind : case7MRow_329 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_329_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 329 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_329_ok : checkLimbsB 32 4294967296 1009 1601 329 0 (spComb 0 case7MRow_329 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_330 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_330_bind : case7MRow_330 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_330_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 330 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_330_ok : checkLimbsB 32 4294967296 1009 1601 330 0 (spComb 0 case7MRow_330 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_331 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_331_bind : case7MRow_331 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_331_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 331 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_331_ok : checkLimbsB 32 4294967296 1009 1601 331 0 (spComb 0 case7MRow_331 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_332 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_332_bind : case7MRow_332 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_332_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 332 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_332_ok : checkLimbsB 32 4294967296 1009 1601 332 0 (spComb 0 case7MRow_332 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_333 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_333_bind : case7MRow_333 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_333_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 333 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_333_ok : checkLimbsB 32 4294967296 1009 1601 333 0 (spComb 0 case7MRow_333 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_334 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_334_bind : case7MRow_334 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_334_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 334 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_334_ok : checkLimbsB 32 4294967296 1009 1601 334 0 (spComb 0 case7MRow_334 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_335 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_335_bind : case7MRow_335 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_335_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 335 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_335_ok : checkLimbsB 32 4294967296 1009 1601 335 0 (spComb 0 case7MRow_335 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_336 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_336_bind : case7MRow_336 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_336_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 336 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_336_ok : checkLimbsB 32 4294967296 1009 1601 336 0 (spComb 0 case7MRow_336 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_337 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_337_bind : case7MRow_337 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_337_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 337 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_337_ok : checkLimbsB 32 4294967296 1009 1601 337 0 (spComb 0 case7MRow_337 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_338 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_338_bind : case7MRow_338 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_338_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 338 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_338_ok : checkLimbsB 32 4294967296 1009 1601 338 0 (spComb 0 case7MRow_338 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_339 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_339_bind : case7MRow_339 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_339_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 339 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_339_ok : checkLimbsB 32 4294967296 1009 1601 339 0 (spComb 0 case7MRow_339 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_340 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_340_bind : case7MRow_340 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_340_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 340 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_340_ok : checkLimbsB 32 4294967296 1009 1601 340 0 (spComb 0 case7MRow_340 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_341 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_341_bind : case7MRow_341 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_341_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 341 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_341_ok : checkLimbsB 32 4294967296 1009 1601 341 0 (spComb 0 case7MRow_341 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_342 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_342_bind : case7MRow_342 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_342_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 342 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_342_ok : checkLimbsB 32 4294967296 1009 1601 342 0 (spComb 0 case7MRow_342 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_343 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_343_bind : case7MRow_343 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_343_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 343 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_343_ok : checkLimbsB 32 4294967296 1009 1601 343 0 (spComb 0 case7MRow_343 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_344 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_344_bind : case7MRow_344 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_344_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 344 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_344_ok : checkLimbsB 32 4294967296 1009 1601 344 0 (spComb 0 case7MRow_344 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_345 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_345_bind : case7MRow_345 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_345_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 345 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_345_ok : checkLimbsB 32 4294967296 1009 1601 345 0 (spComb 0 case7MRow_345 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_346 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_346_bind : case7MRow_346 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_346_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 346 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_346_ok : checkLimbsB 32 4294967296 1009 1601 346 0 (spComb 0 case7MRow_346 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_347 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_347_bind : case7MRow_347 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_347_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 347 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_347_ok : checkLimbsB 32 4294967296 1009 1601 347 0 (spComb 0 case7MRow_347 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_348 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_348_bind : case7MRow_348 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_348_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 348 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_348_ok : checkLimbsB 32 4294967296 1009 1601 348 0 (spComb 0 case7MRow_348 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_349 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_349_bind : case7MRow_349 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_349_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 349 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_349_ok : checkLimbsB 32 4294967296 1009 1601 349 0 (spComb 0 case7MRow_349 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_350 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_350_bind : case7MRow_350 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_350_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 350 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_350_ok : checkLimbsB 32 4294967296 1009 1601 350 0 (spComb 0 case7MRow_350 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_351 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_351_bind : case7MRow_351 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_351_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 351 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_351_ok : checkLimbsB 32 4294967296 1009 1601 351 0 (spComb 0 case7MRow_351 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_352 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_352_bind : case7MRow_352 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_352_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 352 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_352_ok : checkLimbsB 32 4294967296 1009 1601 352 0 (spComb 0 case7MRow_352 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_353 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_353_bind : case7MRow_353 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_353_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 353 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_353_ok : checkLimbsB 32 4294967296 1009 1601 353 0 (spComb 0 case7MRow_353 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_354 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_354_bind : case7MRow_354 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_354_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 354 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_354_ok : checkLimbsB 32 4294967296 1009 1601 354 0 (spComb 0 case7MRow_354 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_355 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_355_bind : case7MRow_355 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_355_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 355 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_355_ok : checkLimbsB 32 4294967296 1009 1601 355 0 (spComb 0 case7MRow_355 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_356 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_356_bind : case7MRow_356 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_356_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 356 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_356_ok : checkLimbsB 32 4294967296 1009 1601 356 0 (spComb 0 case7MRow_356 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_357 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_357_bind : case7MRow_357 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_357_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 357 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_357_ok : checkLimbsB 32 4294967296 1009 1601 357 0 (spComb 0 case7MRow_357 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_7 : List (List ℕ) := [
  case7MRow_315, case7MRow_316, case7MRow_317, case7MRow_318, case7MRow_319, case7MRow_320, case7MRow_321, case7MRow_322,
  case7MRow_323, case7MRow_324, case7MRow_325, case7MRow_326, case7MRow_327, case7MRow_328, case7MRow_329, case7MRow_330,
  case7MRow_331, case7MRow_332, case7MRow_333, case7MRow_334, case7MRow_335, case7MRow_336, case7MRow_337, case7MRow_338,
  case7MRow_339, case7MRow_340, case7MRow_341, case7MRow_342, case7MRow_343, case7MRow_344, case7MRow_345, case7MRow_346,
  case7MRow_347, case7MRow_348, case7MRow_349, case7MRow_350, case7MRow_351, case7MRow_352, case7MRow_353, case7MRow_354,
  case7MRow_355, case7MRow_356, case7MRow_357
]
theorem case7MRows_7_len : case7MRows_7.length = 43 := by simp only [case7MRows_7, List.length_cons, List.length_nil]

theorem case7NBound_c7 (i : ℕ) (h1 : 315 ≤ i) (h2 : i < 358) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 336
    (Packed53.rangeSplit 325
      (Packed53.rangeSplit 320
        (Packed53.rangeSplit 317
          (Packed53.rangeSplit 316
            (Packed53.rangeOne case7NBound_315_ok)
            (Packed53.rangeOne case7NBound_316_ok))
          (Packed53.rangeSplit 318
            (Packed53.rangeOne case7NBound_317_ok)
            (Packed53.rangeSplit 319
              (Packed53.rangeOne case7NBound_318_ok)
              (Packed53.rangeOne case7NBound_319_ok))))
        (Packed53.rangeSplit 322
          (Packed53.rangeSplit 321
            (Packed53.rangeOne case7NBound_320_ok)
            (Packed53.rangeOne case7NBound_321_ok))
          (Packed53.rangeSplit 323
            (Packed53.rangeOne case7NBound_322_ok)
            (Packed53.rangeSplit 324
              (Packed53.rangeOne case7NBound_323_ok)
              (Packed53.rangeOne case7NBound_324_ok)))))
      (Packed53.rangeSplit 330
        (Packed53.rangeSplit 327
          (Packed53.rangeSplit 326
            (Packed53.rangeOne case7NBound_325_ok)
            (Packed53.rangeOne case7NBound_326_ok))
          (Packed53.rangeSplit 328
            (Packed53.rangeOne case7NBound_327_ok)
            (Packed53.rangeSplit 329
              (Packed53.rangeOne case7NBound_328_ok)
              (Packed53.rangeOne case7NBound_329_ok))))
        (Packed53.rangeSplit 333
          (Packed53.rangeSplit 331
            (Packed53.rangeOne case7NBound_330_ok)
            (Packed53.rangeSplit 332
              (Packed53.rangeOne case7NBound_331_ok)
              (Packed53.rangeOne case7NBound_332_ok)))
          (Packed53.rangeSplit 334
            (Packed53.rangeOne case7NBound_333_ok)
            (Packed53.rangeSplit 335
              (Packed53.rangeOne case7NBound_334_ok)
              (Packed53.rangeOne case7NBound_335_ok))))))
    (Packed53.rangeSplit 347
      (Packed53.rangeSplit 341
        (Packed53.rangeSplit 338
          (Packed53.rangeSplit 337
            (Packed53.rangeOne case7NBound_336_ok)
            (Packed53.rangeOne case7NBound_337_ok))
          (Packed53.rangeSplit 339
            (Packed53.rangeOne case7NBound_338_ok)
            (Packed53.rangeSplit 340
              (Packed53.rangeOne case7NBound_339_ok)
              (Packed53.rangeOne case7NBound_340_ok))))
        (Packed53.rangeSplit 344
          (Packed53.rangeSplit 342
            (Packed53.rangeOne case7NBound_341_ok)
            (Packed53.rangeSplit 343
              (Packed53.rangeOne case7NBound_342_ok)
              (Packed53.rangeOne case7NBound_343_ok)))
          (Packed53.rangeSplit 345
            (Packed53.rangeOne case7NBound_344_ok)
            (Packed53.rangeSplit 346
              (Packed53.rangeOne case7NBound_345_ok)
              (Packed53.rangeOne case7NBound_346_ok)))))
      (Packed53.rangeSplit 352
        (Packed53.rangeSplit 349
          (Packed53.rangeSplit 348
            (Packed53.rangeOne case7NBound_347_ok)
            (Packed53.rangeOne case7NBound_348_ok))
          (Packed53.rangeSplit 350
            (Packed53.rangeOne case7NBound_349_ok)
            (Packed53.rangeSplit 351
              (Packed53.rangeOne case7NBound_350_ok)
              (Packed53.rangeOne case7NBound_351_ok))))
        (Packed53.rangeSplit 355
          (Packed53.rangeSplit 353
            (Packed53.rangeOne case7NBound_352_ok)
            (Packed53.rangeSplit 354
              (Packed53.rangeOne case7NBound_353_ok)
              (Packed53.rangeOne case7NBound_354_ok)))
          (Packed53.rangeSplit 356
            (Packed53.rangeOne case7NBound_355_ok)
            (Packed53.rangeSplit 357
              (Packed53.rangeOne case7NBound_356_ok)
              (Packed53.rangeOne case7NBound_357_ok)))))))

theorem case7MRow_bind_c7 (i : ℕ) (h1 : 315 ≤ i) (h2 : i < 358) :
    case7MRows_7.getD (i - 315) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 336
    (Packed53.rangeSplit 325
      (Packed53.rangeSplit 320
        (Packed53.rangeSplit 317
          (Packed53.rangeSplit 316
            (Packed53.rangeOne case7MRow_315_bind)
            (Packed53.rangeOne case7MRow_316_bind))
          (Packed53.rangeSplit 318
            (Packed53.rangeOne case7MRow_317_bind)
            (Packed53.rangeSplit 319
              (Packed53.rangeOne case7MRow_318_bind)
              (Packed53.rangeOne case7MRow_319_bind))))
        (Packed53.rangeSplit 322
          (Packed53.rangeSplit 321
            (Packed53.rangeOne case7MRow_320_bind)
            (Packed53.rangeOne case7MRow_321_bind))
          (Packed53.rangeSplit 323
            (Packed53.rangeOne case7MRow_322_bind)
            (Packed53.rangeSplit 324
              (Packed53.rangeOne case7MRow_323_bind)
              (Packed53.rangeOne case7MRow_324_bind)))))
      (Packed53.rangeSplit 330
        (Packed53.rangeSplit 327
          (Packed53.rangeSplit 326
            (Packed53.rangeOne case7MRow_325_bind)
            (Packed53.rangeOne case7MRow_326_bind))
          (Packed53.rangeSplit 328
            (Packed53.rangeOne case7MRow_327_bind)
            (Packed53.rangeSplit 329
              (Packed53.rangeOne case7MRow_328_bind)
              (Packed53.rangeOne case7MRow_329_bind))))
        (Packed53.rangeSplit 333
          (Packed53.rangeSplit 331
            (Packed53.rangeOne case7MRow_330_bind)
            (Packed53.rangeSplit 332
              (Packed53.rangeOne case7MRow_331_bind)
              (Packed53.rangeOne case7MRow_332_bind)))
          (Packed53.rangeSplit 334
            (Packed53.rangeOne case7MRow_333_bind)
            (Packed53.rangeSplit 335
              (Packed53.rangeOne case7MRow_334_bind)
              (Packed53.rangeOne case7MRow_335_bind))))))
    (Packed53.rangeSplit 347
      (Packed53.rangeSplit 341
        (Packed53.rangeSplit 338
          (Packed53.rangeSplit 337
            (Packed53.rangeOne case7MRow_336_bind)
            (Packed53.rangeOne case7MRow_337_bind))
          (Packed53.rangeSplit 339
            (Packed53.rangeOne case7MRow_338_bind)
            (Packed53.rangeSplit 340
              (Packed53.rangeOne case7MRow_339_bind)
              (Packed53.rangeOne case7MRow_340_bind))))
        (Packed53.rangeSplit 344
          (Packed53.rangeSplit 342
            (Packed53.rangeOne case7MRow_341_bind)
            (Packed53.rangeSplit 343
              (Packed53.rangeOne case7MRow_342_bind)
              (Packed53.rangeOne case7MRow_343_bind)))
          (Packed53.rangeSplit 345
            (Packed53.rangeOne case7MRow_344_bind)
            (Packed53.rangeSplit 346
              (Packed53.rangeOne case7MRow_345_bind)
              (Packed53.rangeOne case7MRow_346_bind)))))
      (Packed53.rangeSplit 352
        (Packed53.rangeSplit 349
          (Packed53.rangeSplit 348
            (Packed53.rangeOne case7MRow_347_bind)
            (Packed53.rangeOne case7MRow_348_bind))
          (Packed53.rangeSplit 350
            (Packed53.rangeOne case7MRow_349_bind)
            (Packed53.rangeSplit 351
              (Packed53.rangeOne case7MRow_350_bind)
              (Packed53.rangeOne case7MRow_351_bind))))
        (Packed53.rangeSplit 355
          (Packed53.rangeSplit 353
            (Packed53.rangeOne case7MRow_352_bind)
            (Packed53.rangeSplit 354
              (Packed53.rangeOne case7MRow_353_bind)
              (Packed53.rangeOne case7MRow_354_bind)))
          (Packed53.rangeSplit 356
            (Packed53.rangeOne case7MRow_355_bind)
            (Packed53.rangeSplit 357
              (Packed53.rangeOne case7MRow_356_bind)
              (Packed53.rangeOne case7MRow_357_bind)))))))

theorem case7Row_ok_c7 (i : ℕ) (h1 : 315 ≤ i) (h2 : i < 358) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_7.getD (i - 315) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 336
    (Packed53.rangeSplit 325
      (Packed53.rangeSplit 320
        (Packed53.rangeSplit 317
          (Packed53.rangeSplit 316
            (Packed53.rangeOne case7Row_315_ok)
            (Packed53.rangeOne case7Row_316_ok))
          (Packed53.rangeSplit 318
            (Packed53.rangeOne case7Row_317_ok)
            (Packed53.rangeSplit 319
              (Packed53.rangeOne case7Row_318_ok)
              (Packed53.rangeOne case7Row_319_ok))))
        (Packed53.rangeSplit 322
          (Packed53.rangeSplit 321
            (Packed53.rangeOne case7Row_320_ok)
            (Packed53.rangeOne case7Row_321_ok))
          (Packed53.rangeSplit 323
            (Packed53.rangeOne case7Row_322_ok)
            (Packed53.rangeSplit 324
              (Packed53.rangeOne case7Row_323_ok)
              (Packed53.rangeOne case7Row_324_ok)))))
      (Packed53.rangeSplit 330
        (Packed53.rangeSplit 327
          (Packed53.rangeSplit 326
            (Packed53.rangeOne case7Row_325_ok)
            (Packed53.rangeOne case7Row_326_ok))
          (Packed53.rangeSplit 328
            (Packed53.rangeOne case7Row_327_ok)
            (Packed53.rangeSplit 329
              (Packed53.rangeOne case7Row_328_ok)
              (Packed53.rangeOne case7Row_329_ok))))
        (Packed53.rangeSplit 333
          (Packed53.rangeSplit 331
            (Packed53.rangeOne case7Row_330_ok)
            (Packed53.rangeSplit 332
              (Packed53.rangeOne case7Row_331_ok)
              (Packed53.rangeOne case7Row_332_ok)))
          (Packed53.rangeSplit 334
            (Packed53.rangeOne case7Row_333_ok)
            (Packed53.rangeSplit 335
              (Packed53.rangeOne case7Row_334_ok)
              (Packed53.rangeOne case7Row_335_ok))))))
    (Packed53.rangeSplit 347
      (Packed53.rangeSplit 341
        (Packed53.rangeSplit 338
          (Packed53.rangeSplit 337
            (Packed53.rangeOne case7Row_336_ok)
            (Packed53.rangeOne case7Row_337_ok))
          (Packed53.rangeSplit 339
            (Packed53.rangeOne case7Row_338_ok)
            (Packed53.rangeSplit 340
              (Packed53.rangeOne case7Row_339_ok)
              (Packed53.rangeOne case7Row_340_ok))))
        (Packed53.rangeSplit 344
          (Packed53.rangeSplit 342
            (Packed53.rangeOne case7Row_341_ok)
            (Packed53.rangeSplit 343
              (Packed53.rangeOne case7Row_342_ok)
              (Packed53.rangeOne case7Row_343_ok)))
          (Packed53.rangeSplit 345
            (Packed53.rangeOne case7Row_344_ok)
            (Packed53.rangeSplit 346
              (Packed53.rangeOne case7Row_345_ok)
              (Packed53.rangeOne case7Row_346_ok)))))
      (Packed53.rangeSplit 352
        (Packed53.rangeSplit 349
          (Packed53.rangeSplit 348
            (Packed53.rangeOne case7Row_347_ok)
            (Packed53.rangeOne case7Row_348_ok))
          (Packed53.rangeSplit 350
            (Packed53.rangeOne case7Row_349_ok)
            (Packed53.rangeSplit 351
              (Packed53.rangeOne case7Row_350_ok)
              (Packed53.rangeOne case7Row_351_ok))))
        (Packed53.rangeSplit 355
          (Packed53.rangeSplit 353
            (Packed53.rangeOne case7Row_352_ok)
            (Packed53.rangeSplit 354
              (Packed53.rangeOne case7Row_353_ok)
              (Packed53.rangeOne case7Row_354_ok)))
          (Packed53.rangeSplit 356
            (Packed53.rangeOne case7Row_355_ok)
            (Packed53.rangeSplit 357
              (Packed53.rangeOne case7Row_356_ok)
              (Packed53.rangeOne case7Row_357_ok)))))))

end Conjectures.Erdos.P931
