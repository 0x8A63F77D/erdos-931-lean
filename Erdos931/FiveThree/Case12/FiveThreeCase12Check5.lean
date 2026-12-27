module
public import Erdos931.FiveThree.Case12.FiveThreeCase12Data

@[expose] public section

namespace Conjectures.Erdos.P931
open Packed53.Width30

def case12MRow_310 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_310_bind : case12MRow_310 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_310_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 310 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_310_ok : checkLimbsB 30 1073741824 1009 372 310 0 (spComb 0 case12MRow_310 case12NPacked) = true := case12Product (cached tabU15 tabV3 tabS90 (by decide +kernel))

def case12MRow_311 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_311_bind : case12MRow_311 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_311_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 311 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_311_ok : checkLimbsB 30 1073741824 1009 372 311 0 (spComb 0 case12MRow_311 case12NPacked) = true := case12Product (cached tabU15 tabV3 tabS91 (by decide +kernel))

def case12MRow_312 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_312_bind : case12MRow_312 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_312_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 312 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_312_ok : checkLimbsB 30 1073741824 1009 372 312 0 (spComb 0 case12MRow_312 case12NPacked) = true := case12Product (cached tabU15 tabV3 tabS92 (by decide +kernel))

def case12MRow_313 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_313_bind : case12MRow_313 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_313_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 313 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_313_ok : checkLimbsB 30 1073741824 1009 372 313 0 (spComb 0 case12MRow_313 case12NPacked) = true := case12Product (cached tabU15 tabV3 tabS93 (by decide +kernel))

def case12MRow_314 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_314_bind : case12MRow_314 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_314_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 314 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_314_ok : checkLimbsB 30 1073741824 1009 372 314 0 (spComb 0 case12MRow_314 case12NPacked) = true := case12Product (cached tabU15 tabV3 tabS94 (by decide +kernel))

def case12MRow_315 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_315_bind : case12MRow_315 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_315_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 315 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_315_ok : checkLimbsB 30 1073741824 1009 372 315 0 (spComb 0 case12MRow_315 case12NPacked) = true := case12Product (cached tabU15 tabV3 tabS95 (by decide +kernel))

def case12MRow_316 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_316_bind : case12MRow_316 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_316_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 316 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_316_ok : checkLimbsB 30 1073741824 1009 372 316 0 (spComb 0 case12MRow_316 case12NPacked) = true := case12Product (cached tabU16 tabV0 tabS3 (by decide +kernel))

def case12MRow_317 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_317_bind : case12MRow_317 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_317_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 317 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_317_ok : checkLimbsB 30 1073741824 1009 372 317 0 (spComb 0 case12MRow_317 case12NPacked) = true := case12Product (cached tabU16 tabV0 tabS4 (by decide +kernel))

def case12MRow_318 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_318_bind : case12MRow_318 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_318_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 318 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_318_ok : checkLimbsB 30 1073741824 1009 372 318 0 (spComb 0 case12MRow_318 case12NPacked) = true := case12Product (cached tabU16 tabV0 tabS5 (by decide +kernel))

def case12MRow_319 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_319_bind : case12MRow_319 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_319_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 319 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_319_ok : checkLimbsB 30 1073741824 1009 372 319 0 (spComb 0 case12MRow_319 case12NPacked) = true := case12Product (cached tabU16 tabV0 tabS6 (by decide +kernel))

def case12MRow_320 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_320_bind : case12MRow_320 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_320_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 320 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_320_ok : checkLimbsB 30 1073741824 1009 372 320 0 (spComb 0 case12MRow_320 case12NPacked) = true := case12Product (cached tabU16 tabV0 tabS0 (by decide +kernel))

def case12MRow_321 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_321_bind : case12MRow_321 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_321_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 321 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_321_ok : checkLimbsB 30 1073741824 1009 372 321 0 (spComb 0 case12MRow_321 case12NPacked) = true := case12Product (cached tabU16 tabV0 tabS83 (by decide +kernel))

def case12MRow_322 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_322_bind : case12MRow_322 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_322_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 322 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_322_ok : checkLimbsB 30 1073741824 1009 372 322 0 (spComb 0 case12MRow_322 case12NPacked) = true := case12Product (cached tabU16 tabV0 tabS84 (by decide +kernel))

def case12MRow_323 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_323_bind : case12MRow_323 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_323_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 323 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_323_ok : checkLimbsB 30 1073741824 1009 372 323 0 (spComb 0 case12MRow_323 case12NPacked) = true := case12Product (cached tabU16 tabV1 tabS3 (by decide +kernel))

def case12MRow_324 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_324_bind : case12MRow_324 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_324_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 324 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_324_ok : checkLimbsB 30 1073741824 1009 372 324 0 (spComb 0 case12MRow_324 case12NPacked) = true := case12Product (cached tabU16 tabV1 tabS4 (by decide +kernel))

def case12MRow_325 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_325_bind : case12MRow_325 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_325_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 325 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_325_ok : checkLimbsB 30 1073741824 1009 372 325 0 (spComb 0 case12MRow_325 case12NPacked) = true := case12Product (cached tabU16 tabV1 tabS83 (by decide +kernel))

def case12MRow_326 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_326_bind : case12MRow_326 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_326_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 326 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_326_ok : checkLimbsB 30 1073741824 1009 372 326 0 (spComb 0 case12MRow_326 case12NPacked) = true := case12Product (cached tabU16 tabV1 tabS84 (by decide +kernel))

def case12MRow_327 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_327_bind : case12MRow_327 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_327_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 327 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_327_ok : checkLimbsB 30 1073741824 1009 372 327 0 (spComb 0 case12MRow_327 case12NPacked) = true := case12Product (cached tabU16 tabV1 tabS85 (by decide +kernel))

def case12MRow_328 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_328_bind : case12MRow_328 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_328_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 328 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_328_ok : checkLimbsB 30 1073741824 1009 372 328 0 (spComb 0 case12MRow_328 case12NPacked) = true := case12Product (cached tabU16 tabV2 tabS83 (by decide +kernel))

def case12MRow_329 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_329_bind : case12MRow_329 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_329_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 329 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_329_ok : checkLimbsB 30 1073741824 1009 372 329 0 (spComb 0 case12MRow_329 case12NPacked) = true := case12Product (cached tabU16 tabV2 tabS84 (by decide +kernel))

def case12MRow_330 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_330_bind : case12MRow_330 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_330_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 330 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_330_ok : checkLimbsB 30 1073741824 1009 372 330 0 (spComb 0 case12MRow_330 case12NPacked) = true := case12Product (cached tabU16 tabV2 tabS85 (by decide +kernel))

def case12MRow_331 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_331_bind : case12MRow_331 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_331_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 331 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_331_ok : checkLimbsB 30 1073741824 1009 372 331 0 (spComb 0 case12MRow_331 case12NPacked) = true := case12Product (cached tabU16 tabV2 tabS86 (by decide +kernel))

def case12MRow_332 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_332_bind : case12MRow_332 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_332_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 332 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_332_ok : checkLimbsB 30 1073741824 1009 372 332 0 (spComb 0 case12MRow_332 case12NPacked) = true := case12Product (cached tabU16 tabV2 tabS90 (by decide +kernel))

def case12MRow_333 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_333_bind : case12MRow_333 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_333_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 333 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_333_ok : checkLimbsB 30 1073741824 1009 372 333 0 (spComb 0 case12MRow_333 case12NPacked) = true := case12Product (cached tabU16 tabV3 tabS83 (by decide +kernel))

def case12MRow_334 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_334_bind : case12MRow_334 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_334_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 334 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_334_ok : checkLimbsB 30 1073741824 1009 372 334 0 (spComb 0 case12MRow_334 case12NPacked) = true := case12Product (cached tabU16 tabV3 tabS84 (by decide +kernel))

def case12MRow_335 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_335_bind : case12MRow_335 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_335_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 335 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_335_ok : checkLimbsB 30 1073741824 1009 372 335 0 (spComb 0 case12MRow_335 case12NPacked) = true := case12Product (cached tabU16 tabV3 tabS85 (by decide +kernel))

def case12MRow_336 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_336_bind : case12MRow_336 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_336_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 336 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_336_ok : checkLimbsB 30 1073741824 1009 372 336 0 (spComb 0 case12MRow_336 case12NPacked) = true := case12Product (cached tabU16 tabV3 tabS86 (by decide +kernel))

def case12MRow_337 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_337_bind : case12MRow_337 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_337_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 337 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_337_ok : checkLimbsB 30 1073741824 1009 372 337 0 (spComb 0 case12MRow_337 case12NPacked) = true := case12Product (cached tabU16 tabV3 tabS87 (by decide +kernel))

def case12MRow_338 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_338_bind : case12MRow_338 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_338_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 338 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_338_ok : checkLimbsB 30 1073741824 1009 372 338 0 (spComb 0 case12MRow_338 case12NPacked) = true := case12Product (cached tabU16 tabV3 tabS90 (by decide +kernel))

def case12MRow_339 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_339_bind : case12MRow_339 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_339_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 339 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_339_ok : checkLimbsB 30 1073741824 1009 372 339 0 (spComb 0 case12MRow_339 case12NPacked) = true := case12Product (cached tabU16 tabV3 tabS91 (by decide +kernel))

def case12MRow_340 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_340_bind : case12MRow_340 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_340_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 340 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_340_ok : checkLimbsB 30 1073741824 1009 372 340 0 (spComb 0 case12MRow_340 case12NPacked) = true := case12Product (cached tabU16 tabV3 tabS92 (by decide +kernel))

def case12MRow_341 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_341_bind : case12MRow_341 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_341_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 341 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_341_ok : checkLimbsB 30 1073741824 1009 372 341 0 (spComb 0 case12MRow_341 case12NPacked) = true := case12Product (cached tabU16 tabV3 tabS94 (by decide +kernel))

def case12MRow_342 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_342_bind : case12MRow_342 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_342_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 342 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_342_ok : checkLimbsB 30 1073741824 1009 372 342 0 (spComb 0 case12MRow_342 case12NPacked) = true := case12Product (cached tabU17 tabV0 tabS3 (by decide +kernel))

def case12MRow_343 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_343_bind : case12MRow_343 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_343_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 343 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_343_ok : checkLimbsB 30 1073741824 1009 372 343 0 (spComb 0 case12MRow_343 case12NPacked) = true := case12Product (cached tabU17 tabV0 tabS4 (by decide +kernel))

def case12MRow_344 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_344_bind : case12MRow_344 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_344_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 344 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_344_ok : checkLimbsB 30 1073741824 1009 372 344 0 (spComb 0 case12MRow_344 case12NPacked) = true := case12Product (cached tabU17 tabV0 tabS5 (by decide +kernel))

def case12MRow_345 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_345_bind : case12MRow_345 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_345_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 345 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_345_ok : checkLimbsB 30 1073741824 1009 372 345 0 (spComb 0 case12MRow_345 case12NPacked) = true := case12Product (cached tabU17 tabV0 tabS83 (by decide +kernel))

def case12MRow_346 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_346_bind : case12MRow_346 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_346_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 346 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_346_ok : checkLimbsB 30 1073741824 1009 372 346 0 (spComb 0 case12MRow_346 case12NPacked) = true := case12Product (cached tabU17 tabV1 tabS3 (by decide +kernel))

def case12MRow_347 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_347_bind : case12MRow_347 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_347_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 347 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_347_ok : checkLimbsB 30 1073741824 1009 372 347 0 (spComb 0 case12MRow_347 case12NPacked) = true := case12Product (cached tabU17 tabV1 tabS83 (by decide +kernel))

def case12MRow_348 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_348_bind : case12MRow_348 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_348_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 348 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_348_ok : checkLimbsB 30 1073741824 1009 372 348 0 (spComb 0 case12MRow_348 case12NPacked) = true := case12Product (cached tabU17 tabV1 tabS84 (by decide +kernel))

def case12MRow_349 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_349_bind : case12MRow_349 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_349_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 349 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_349_ok : checkLimbsB 30 1073741824 1009 372 349 0 (spComb 0 case12MRow_349 case12NPacked) = true := case12Product (cached tabU17 tabV2 tabS83 (by decide +kernel))

def case12MRow_350 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_350_bind : case12MRow_350 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_350_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 350 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_350_ok : checkLimbsB 30 1073741824 1009 372 350 0 (spComb 0 case12MRow_350 case12NPacked) = true := case12Product (cached tabU17 tabV2 tabS84 (by decide +kernel))

def case12MRow_351 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_351_bind : case12MRow_351 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_351_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 351 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_351_ok : checkLimbsB 30 1073741824 1009 372 351 0 (spComb 0 case12MRow_351 case12NPacked) = true := case12Product (cached tabU17 tabV2 tabS85 (by decide +kernel))

def case12MRow_352 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_352_bind : case12MRow_352 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_352_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 352 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_352_ok : checkLimbsB 30 1073741824 1009 372 352 0 (spComb 0 case12MRow_352 case12NPacked) = true := case12Product (cached tabU17 tabV3 tabS83 (by decide +kernel))

def case12MRow_353 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_353_bind : case12MRow_353 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_353_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 353 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_353_ok : checkLimbsB 30 1073741824 1009 372 353 0 (spComb 0 case12MRow_353 case12NPacked) = true := case12Product (cached tabU17 tabV3 tabS84 (by decide +kernel))

def case12MRow_354 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_354_bind : case12MRow_354 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_354_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 354 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_354_ok : checkLimbsB 30 1073741824 1009 372 354 0 (spComb 0 case12MRow_354 case12NPacked) = true := case12Product (cached tabU17 tabV3 tabS85 (by decide +kernel))

def case12MRow_355 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_355_bind : case12MRow_355 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_355_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 355 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_355_ok : checkLimbsB 30 1073741824 1009 372 355 0 (spComb 0 case12MRow_355 case12NPacked) = true := case12Product (cached tabU17 tabV3 tabS86 (by decide +kernel))

def case12MRow_356 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_356_bind : case12MRow_356 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_356_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 356 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_356_ok : checkLimbsB 30 1073741824 1009 372 356 0 (spComb 0 case12MRow_356 case12NPacked) = true := case12Product (cached tabU17 tabV3 tabS90 (by decide +kernel))

def case12MRow_357 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_357_bind : case12MRow_357 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_357_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 357 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_357_ok : checkLimbsB 30 1073741824 1009 372 357 0 (spComb 0 case12MRow_357 case12NPacked) = true := case12Product (cached tabU17 tabV3 tabS91 (by decide +kernel))

def case12MRow_358 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_358_bind : case12MRow_358 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_358_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 358 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_358_ok : checkLimbsB 30 1073741824 1009 372 358 0 (spComb 0 case12MRow_358 case12NPacked) = true := case12Product (cached tabU18 tabV0 tabS3 (by decide +kernel))

def case12MRow_359 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_359_bind : case12MRow_359 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_359_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 359 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_359_ok : checkLimbsB 30 1073741824 1009 372 359 0 (spComb 0 case12MRow_359 case12NPacked) = true := case12Product (cached tabU18 tabV0 tabS4 (by decide +kernel))

def case12MRow_360 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_360_bind : case12MRow_360 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_360_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 360 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_360_ok : checkLimbsB 30 1073741824 1009 372 360 0 (spComb 0 case12MRow_360 case12NPacked) = true := case12Product (cached tabU18 tabV1 tabS83 (by decide +kernel))

def case12MRow_361 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_361_bind : case12MRow_361 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_361_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 361 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_361_ok : checkLimbsB 30 1073741824 1009 372 361 0 (spComb 0 case12MRow_361 case12NPacked) = true := case12Product (cached tabU18 tabV2 tabS83 (by decide +kernel))

def case12MRow_362 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_362_bind : case12MRow_362 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_362_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 362 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_362_ok : checkLimbsB 30 1073741824 1009 372 362 0 (spComb 0 case12MRow_362 case12NPacked) = true := case12Product (cached tabU18 tabV2 tabS84 (by decide +kernel))

def case12MRow_363 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_363_bind : case12MRow_363 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_363_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 363 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_363_ok : checkLimbsB 30 1073741824 1009 372 363 0 (spComb 0 case12MRow_363 case12NPacked) = true := case12Product (cached tabU18 tabV3 tabS83 (by decide +kernel))

def case12MRow_364 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_364_bind : case12MRow_364 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_364_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 364 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_364_ok : checkLimbsB 30 1073741824 1009 372 364 0 (spComb 0 case12MRow_364 case12NPacked) = true := case12Product (cached tabU18 tabV3 tabS84 (by decide +kernel))

def case12MRow_365 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_365_bind : case12MRow_365 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_365_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 365 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_365_ok : checkLimbsB 30 1073741824 1009 372 365 0 (spComb 0 case12MRow_365 case12NPacked) = true := case12Product (cached tabU18 tabV3 tabS85 (by decide +kernel))

def case12MRow_366 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_366_bind : case12MRow_366 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_366_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 366 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_366_ok : checkLimbsB 30 1073741824 1009 372 366 0 (spComb 0 case12MRow_366 case12NPacked) = true := case12Product (cached tabU18 tabV3 tabS90 (by decide +kernel))

def case12MRow_367 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_367_bind : case12MRow_367 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_367_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 367 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_367_ok : checkLimbsB 30 1073741824 1009 372 367 0 (spComb 0 case12MRow_367 case12NPacked) = true := case12Product (cached tabU19 tabV0 tabS3 (by decide +kernel))

def case12MRow_368 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_368_bind : case12MRow_368 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_368_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 368 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_368_ok : checkLimbsB 30 1073741824 1009 372 368 0 (spComb 0 case12MRow_368 case12NPacked) = true := case12Product (cached tabU19 tabV2 tabS83 (by decide +kernel))

def case12MRow_369 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_369_bind : case12MRow_369 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_369_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 369 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_369_ok : checkLimbsB 30 1073741824 1009 372 369 0 (spComb 0 case12MRow_369 case12NPacked) = true := case12Product (cached tabU19 tabV3 tabS83 (by decide +kernel))

def case12MRow_370 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_370_bind : case12MRow_370 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_370_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 370 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_370_ok : checkLimbsB 30 1073741824 1009 372 370 0 (spComb 0 case12MRow_370 case12NPacked) = true := case12Product (cached tabU19 tabV3 tabS84 (by decide +kernel))

def case12MRow_371 : List ℕ := case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case12MRow_371_bind : case12MRow_371 = case12PivLow.map (entryMod53 1009 15 3 (case12Rows.getD 371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case12NBound_371_ok : checkLimbBoundB 30 1073741824 1009 372 (case12NPacked.getD 371 0) = true := Packed53.Width30.bound_at case12InverseBounds case12NPacked_length (by decide)
theorem case12Row_371_ok : checkLimbsB 30 1073741824 1009 372 371 0 (spComb 0 case12MRow_371 case12NPacked) = true := case12Product (cached tabU20 tabV3 tabS83 (by decide +kernel))

end Conjectures.Erdos.P931
