module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_315 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_315_bind : case3MRow_315 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_315_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 315 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_315_ok : checkLimbsB 32 4294967296 1009 1649 315 0 (spComb 0 case3MRow_315 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_316 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_316_bind : case3MRow_316 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_316_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 316 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_316_ok : checkLimbsB 32 4294967296 1009 1649 316 0 (spComb 0 case3MRow_316 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_317 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_317_bind : case3MRow_317 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_317_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 317 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_317_ok : checkLimbsB 32 4294967296 1009 1649 317 0 (spComb 0 case3MRow_317 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_318 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_318_bind : case3MRow_318 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_318_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 318 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_318_ok : checkLimbsB 32 4294967296 1009 1649 318 0 (spComb 0 case3MRow_318 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_319 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_319_bind : case3MRow_319 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_319_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 319 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_319_ok : checkLimbsB 32 4294967296 1009 1649 319 0 (spComb 0 case3MRow_319 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_320 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_320_bind : case3MRow_320 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_320_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 320 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_320_ok : checkLimbsB 32 4294967296 1009 1649 320 0 (spComb 0 case3MRow_320 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_321 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_321_bind : case3MRow_321 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_321_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 321 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_321_ok : checkLimbsB 32 4294967296 1009 1649 321 0 (spComb 0 case3MRow_321 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_322 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_322_bind : case3MRow_322 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_322_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 322 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_322_ok : checkLimbsB 32 4294967296 1009 1649 322 0 (spComb 0 case3MRow_322 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_323 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_323_bind : case3MRow_323 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_323_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 323 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_323_ok : checkLimbsB 32 4294967296 1009 1649 323 0 (spComb 0 case3MRow_323 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_324 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_324_bind : case3MRow_324 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_324_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 324 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_324_ok : checkLimbsB 32 4294967296 1009 1649 324 0 (spComb 0 case3MRow_324 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_325 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_325_bind : case3MRow_325 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_325_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 325 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_325_ok : checkLimbsB 32 4294967296 1009 1649 325 0 (spComb 0 case3MRow_325 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_326 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_326_bind : case3MRow_326 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_326_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 326 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_326_ok : checkLimbsB 32 4294967296 1009 1649 326 0 (spComb 0 case3MRow_326 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_327 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_327_bind : case3MRow_327 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_327_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 327 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_327_ok : checkLimbsB 32 4294967296 1009 1649 327 0 (spComb 0 case3MRow_327 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_328 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_328_bind : case3MRow_328 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_328_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 328 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_328_ok : checkLimbsB 32 4294967296 1009 1649 328 0 (spComb 0 case3MRow_328 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_329 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_329_bind : case3MRow_329 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_329_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 329 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_329_ok : checkLimbsB 32 4294967296 1009 1649 329 0 (spComb 0 case3MRow_329 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_330 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_330_bind : case3MRow_330 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_330_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 330 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_330_ok : checkLimbsB 32 4294967296 1009 1649 330 0 (spComb 0 case3MRow_330 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_331 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_331_bind : case3MRow_331 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_331_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 331 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_331_ok : checkLimbsB 32 4294967296 1009 1649 331 0 (spComb 0 case3MRow_331 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_332 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_332_bind : case3MRow_332 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_332_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 332 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_332_ok : checkLimbsB 32 4294967296 1009 1649 332 0 (spComb 0 case3MRow_332 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_333 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_333_bind : case3MRow_333 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_333_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 333 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_333_ok : checkLimbsB 32 4294967296 1009 1649 333 0 (spComb 0 case3MRow_333 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_334 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_334_bind : case3MRow_334 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_334_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 334 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_334_ok : checkLimbsB 32 4294967296 1009 1649 334 0 (spComb 0 case3MRow_334 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_335 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_335_bind : case3MRow_335 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_335_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 335 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_335_ok : checkLimbsB 32 4294967296 1009 1649 335 0 (spComb 0 case3MRow_335 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_336 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_336_bind : case3MRow_336 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_336_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 336 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_336_ok : checkLimbsB 32 4294967296 1009 1649 336 0 (spComb 0 case3MRow_336 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_337 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_337_bind : case3MRow_337 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_337_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 337 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_337_ok : checkLimbsB 32 4294967296 1009 1649 337 0 (spComb 0 case3MRow_337 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_338 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_338_bind : case3MRow_338 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_338_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 338 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_338_ok : checkLimbsB 32 4294967296 1009 1649 338 0 (spComb 0 case3MRow_338 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_339 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_339_bind : case3MRow_339 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_339_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 339 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_339_ok : checkLimbsB 32 4294967296 1009 1649 339 0 (spComb 0 case3MRow_339 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_340 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_340_bind : case3MRow_340 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_340_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 340 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_340_ok : checkLimbsB 32 4294967296 1009 1649 340 0 (spComb 0 case3MRow_340 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_341 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_341_bind : case3MRow_341 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_341_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 341 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_341_ok : checkLimbsB 32 4294967296 1009 1649 341 0 (spComb 0 case3MRow_341 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_342 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_342_bind : case3MRow_342 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_342_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 342 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_342_ok : checkLimbsB 32 4294967296 1009 1649 342 0 (spComb 0 case3MRow_342 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_343 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_343_bind : case3MRow_343 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_343_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 343 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_343_ok : checkLimbsB 32 4294967296 1009 1649 343 0 (spComb 0 case3MRow_343 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_344 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_344_bind : case3MRow_344 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_344_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 344 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_344_ok : checkLimbsB 32 4294967296 1009 1649 344 0 (spComb 0 case3MRow_344 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_345 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_345_bind : case3MRow_345 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_345_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 345 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_345_ok : checkLimbsB 32 4294967296 1009 1649 345 0 (spComb 0 case3MRow_345 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_346 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_346_bind : case3MRow_346 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_346_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 346 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_346_ok : checkLimbsB 32 4294967296 1009 1649 346 0 (spComb 0 case3MRow_346 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_347 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_347_bind : case3MRow_347 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_347_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 347 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_347_ok : checkLimbsB 32 4294967296 1009 1649 347 0 (spComb 0 case3MRow_347 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_348 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_348_bind : case3MRow_348 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_348_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 348 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_348_ok : checkLimbsB 32 4294967296 1009 1649 348 0 (spComb 0 case3MRow_348 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_349 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_349_bind : case3MRow_349 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_349_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 349 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_349_ok : checkLimbsB 32 4294967296 1009 1649 349 0 (spComb 0 case3MRow_349 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_350 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_350_bind : case3MRow_350 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_350_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 350 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_350_ok : checkLimbsB 32 4294967296 1009 1649 350 0 (spComb 0 case3MRow_350 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_351 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_351_bind : case3MRow_351 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_351_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 351 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_351_ok : checkLimbsB 32 4294967296 1009 1649 351 0 (spComb 0 case3MRow_351 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_352 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_352_bind : case3MRow_352 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_352_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 352 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_352_ok : checkLimbsB 32 4294967296 1009 1649 352 0 (spComb 0 case3MRow_352 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_7 : List (List ℕ) := [
  case3MRow_315, case3MRow_316, case3MRow_317, case3MRow_318, case3MRow_319, case3MRow_320, case3MRow_321, case3MRow_322,
  case3MRow_323, case3MRow_324, case3MRow_325, case3MRow_326, case3MRow_327, case3MRow_328, case3MRow_329, case3MRow_330,
  case3MRow_331, case3MRow_332, case3MRow_333, case3MRow_334, case3MRow_335, case3MRow_336, case3MRow_337, case3MRow_338,
  case3MRow_339, case3MRow_340, case3MRow_341, case3MRow_342, case3MRow_343, case3MRow_344, case3MRow_345, case3MRow_346,
  case3MRow_347, case3MRow_348, case3MRow_349, case3MRow_350, case3MRow_351, case3MRow_352
]
theorem case3MRows_7_len : case3MRows_7.length = 38 := by simp only [case3MRows_7, List.length_cons, List.length_nil]

theorem case3NBound_c7 (i : ℕ) (h1 : 315 ≤ i) (h2 : i < 353) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 334
    (Packed53.rangeSplit 324
      (Packed53.rangeSplit 319
        (Packed53.rangeSplit 317
          (Packed53.rangeSplit 316
            (Packed53.rangeOne case3NBound_315_ok)
            (Packed53.rangeOne case3NBound_316_ok))
          (Packed53.rangeSplit 318
            (Packed53.rangeOne case3NBound_317_ok)
            (Packed53.rangeOne case3NBound_318_ok)))
        (Packed53.rangeSplit 321
          (Packed53.rangeSplit 320
            (Packed53.rangeOne case3NBound_319_ok)
            (Packed53.rangeOne case3NBound_320_ok))
          (Packed53.rangeSplit 322
            (Packed53.rangeOne case3NBound_321_ok)
            (Packed53.rangeSplit 323
              (Packed53.rangeOne case3NBound_322_ok)
              (Packed53.rangeOne case3NBound_323_ok)))))
      (Packed53.rangeSplit 329
        (Packed53.rangeSplit 326
          (Packed53.rangeSplit 325
            (Packed53.rangeOne case3NBound_324_ok)
            (Packed53.rangeOne case3NBound_325_ok))
          (Packed53.rangeSplit 327
            (Packed53.rangeOne case3NBound_326_ok)
            (Packed53.rangeSplit 328
              (Packed53.rangeOne case3NBound_327_ok)
              (Packed53.rangeOne case3NBound_328_ok))))
        (Packed53.rangeSplit 331
          (Packed53.rangeSplit 330
            (Packed53.rangeOne case3NBound_329_ok)
            (Packed53.rangeOne case3NBound_330_ok))
          (Packed53.rangeSplit 332
            (Packed53.rangeOne case3NBound_331_ok)
            (Packed53.rangeSplit 333
              (Packed53.rangeOne case3NBound_332_ok)
              (Packed53.rangeOne case3NBound_333_ok))))))
    (Packed53.rangeSplit 343
      (Packed53.rangeSplit 338
        (Packed53.rangeSplit 336
          (Packed53.rangeSplit 335
            (Packed53.rangeOne case3NBound_334_ok)
            (Packed53.rangeOne case3NBound_335_ok))
          (Packed53.rangeSplit 337
            (Packed53.rangeOne case3NBound_336_ok)
            (Packed53.rangeOne case3NBound_337_ok)))
        (Packed53.rangeSplit 340
          (Packed53.rangeSplit 339
            (Packed53.rangeOne case3NBound_338_ok)
            (Packed53.rangeOne case3NBound_339_ok))
          (Packed53.rangeSplit 341
            (Packed53.rangeOne case3NBound_340_ok)
            (Packed53.rangeSplit 342
              (Packed53.rangeOne case3NBound_341_ok)
              (Packed53.rangeOne case3NBound_342_ok)))))
      (Packed53.rangeSplit 348
        (Packed53.rangeSplit 345
          (Packed53.rangeSplit 344
            (Packed53.rangeOne case3NBound_343_ok)
            (Packed53.rangeOne case3NBound_344_ok))
          (Packed53.rangeSplit 346
            (Packed53.rangeOne case3NBound_345_ok)
            (Packed53.rangeSplit 347
              (Packed53.rangeOne case3NBound_346_ok)
              (Packed53.rangeOne case3NBound_347_ok))))
        (Packed53.rangeSplit 350
          (Packed53.rangeSplit 349
            (Packed53.rangeOne case3NBound_348_ok)
            (Packed53.rangeOne case3NBound_349_ok))
          (Packed53.rangeSplit 351
            (Packed53.rangeOne case3NBound_350_ok)
            (Packed53.rangeSplit 352
              (Packed53.rangeOne case3NBound_351_ok)
              (Packed53.rangeOne case3NBound_352_ok)))))))

theorem case3MRow_bind_c7 (i : ℕ) (h1 : 315 ≤ i) (h2 : i < 353) :
    case3MRows_7.getD (i - 315) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 334
    (Packed53.rangeSplit 324
      (Packed53.rangeSplit 319
        (Packed53.rangeSplit 317
          (Packed53.rangeSplit 316
            (Packed53.rangeOne case3MRow_315_bind)
            (Packed53.rangeOne case3MRow_316_bind))
          (Packed53.rangeSplit 318
            (Packed53.rangeOne case3MRow_317_bind)
            (Packed53.rangeOne case3MRow_318_bind)))
        (Packed53.rangeSplit 321
          (Packed53.rangeSplit 320
            (Packed53.rangeOne case3MRow_319_bind)
            (Packed53.rangeOne case3MRow_320_bind))
          (Packed53.rangeSplit 322
            (Packed53.rangeOne case3MRow_321_bind)
            (Packed53.rangeSplit 323
              (Packed53.rangeOne case3MRow_322_bind)
              (Packed53.rangeOne case3MRow_323_bind)))))
      (Packed53.rangeSplit 329
        (Packed53.rangeSplit 326
          (Packed53.rangeSplit 325
            (Packed53.rangeOne case3MRow_324_bind)
            (Packed53.rangeOne case3MRow_325_bind))
          (Packed53.rangeSplit 327
            (Packed53.rangeOne case3MRow_326_bind)
            (Packed53.rangeSplit 328
              (Packed53.rangeOne case3MRow_327_bind)
              (Packed53.rangeOne case3MRow_328_bind))))
        (Packed53.rangeSplit 331
          (Packed53.rangeSplit 330
            (Packed53.rangeOne case3MRow_329_bind)
            (Packed53.rangeOne case3MRow_330_bind))
          (Packed53.rangeSplit 332
            (Packed53.rangeOne case3MRow_331_bind)
            (Packed53.rangeSplit 333
              (Packed53.rangeOne case3MRow_332_bind)
              (Packed53.rangeOne case3MRow_333_bind))))))
    (Packed53.rangeSplit 343
      (Packed53.rangeSplit 338
        (Packed53.rangeSplit 336
          (Packed53.rangeSplit 335
            (Packed53.rangeOne case3MRow_334_bind)
            (Packed53.rangeOne case3MRow_335_bind))
          (Packed53.rangeSplit 337
            (Packed53.rangeOne case3MRow_336_bind)
            (Packed53.rangeOne case3MRow_337_bind)))
        (Packed53.rangeSplit 340
          (Packed53.rangeSplit 339
            (Packed53.rangeOne case3MRow_338_bind)
            (Packed53.rangeOne case3MRow_339_bind))
          (Packed53.rangeSplit 341
            (Packed53.rangeOne case3MRow_340_bind)
            (Packed53.rangeSplit 342
              (Packed53.rangeOne case3MRow_341_bind)
              (Packed53.rangeOne case3MRow_342_bind)))))
      (Packed53.rangeSplit 348
        (Packed53.rangeSplit 345
          (Packed53.rangeSplit 344
            (Packed53.rangeOne case3MRow_343_bind)
            (Packed53.rangeOne case3MRow_344_bind))
          (Packed53.rangeSplit 346
            (Packed53.rangeOne case3MRow_345_bind)
            (Packed53.rangeSplit 347
              (Packed53.rangeOne case3MRow_346_bind)
              (Packed53.rangeOne case3MRow_347_bind))))
        (Packed53.rangeSplit 350
          (Packed53.rangeSplit 349
            (Packed53.rangeOne case3MRow_348_bind)
            (Packed53.rangeOne case3MRow_349_bind))
          (Packed53.rangeSplit 351
            (Packed53.rangeOne case3MRow_350_bind)
            (Packed53.rangeSplit 352
              (Packed53.rangeOne case3MRow_351_bind)
              (Packed53.rangeOne case3MRow_352_bind)))))))

theorem case3Row_ok_c7 (i : ℕ) (h1 : 315 ≤ i) (h2 : i < 353) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_7.getD (i - 315) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 334
    (Packed53.rangeSplit 324
      (Packed53.rangeSplit 319
        (Packed53.rangeSplit 317
          (Packed53.rangeSplit 316
            (Packed53.rangeOne case3Row_315_ok)
            (Packed53.rangeOne case3Row_316_ok))
          (Packed53.rangeSplit 318
            (Packed53.rangeOne case3Row_317_ok)
            (Packed53.rangeOne case3Row_318_ok)))
        (Packed53.rangeSplit 321
          (Packed53.rangeSplit 320
            (Packed53.rangeOne case3Row_319_ok)
            (Packed53.rangeOne case3Row_320_ok))
          (Packed53.rangeSplit 322
            (Packed53.rangeOne case3Row_321_ok)
            (Packed53.rangeSplit 323
              (Packed53.rangeOne case3Row_322_ok)
              (Packed53.rangeOne case3Row_323_ok)))))
      (Packed53.rangeSplit 329
        (Packed53.rangeSplit 326
          (Packed53.rangeSplit 325
            (Packed53.rangeOne case3Row_324_ok)
            (Packed53.rangeOne case3Row_325_ok))
          (Packed53.rangeSplit 327
            (Packed53.rangeOne case3Row_326_ok)
            (Packed53.rangeSplit 328
              (Packed53.rangeOne case3Row_327_ok)
              (Packed53.rangeOne case3Row_328_ok))))
        (Packed53.rangeSplit 331
          (Packed53.rangeSplit 330
            (Packed53.rangeOne case3Row_329_ok)
            (Packed53.rangeOne case3Row_330_ok))
          (Packed53.rangeSplit 332
            (Packed53.rangeOne case3Row_331_ok)
            (Packed53.rangeSplit 333
              (Packed53.rangeOne case3Row_332_ok)
              (Packed53.rangeOne case3Row_333_ok))))))
    (Packed53.rangeSplit 343
      (Packed53.rangeSplit 338
        (Packed53.rangeSplit 336
          (Packed53.rangeSplit 335
            (Packed53.rangeOne case3Row_334_ok)
            (Packed53.rangeOne case3Row_335_ok))
          (Packed53.rangeSplit 337
            (Packed53.rangeOne case3Row_336_ok)
            (Packed53.rangeOne case3Row_337_ok)))
        (Packed53.rangeSplit 340
          (Packed53.rangeSplit 339
            (Packed53.rangeOne case3Row_338_ok)
            (Packed53.rangeOne case3Row_339_ok))
          (Packed53.rangeSplit 341
            (Packed53.rangeOne case3Row_340_ok)
            (Packed53.rangeSplit 342
              (Packed53.rangeOne case3Row_341_ok)
              (Packed53.rangeOne case3Row_342_ok)))))
      (Packed53.rangeSplit 348
        (Packed53.rangeSplit 345
          (Packed53.rangeSplit 344
            (Packed53.rangeOne case3Row_343_ok)
            (Packed53.rangeOne case3Row_344_ok))
          (Packed53.rangeSplit 346
            (Packed53.rangeOne case3Row_345_ok)
            (Packed53.rangeSplit 347
              (Packed53.rangeOne case3Row_346_ok)
              (Packed53.rangeOne case3Row_347_ok))))
        (Packed53.rangeSplit 350
          (Packed53.rangeSplit 349
            (Packed53.rangeOne case3Row_348_ok)
            (Packed53.rangeOne case3Row_349_ok))
          (Packed53.rangeSplit 351
            (Packed53.rangeOne case3Row_350_ok)
            (Packed53.rangeSplit 352
              (Packed53.rangeOne case3Row_351_ok)
              (Packed53.rangeOne case3Row_352_ok)))))))

end Conjectures.Erdos.P931
