module
public import Erdos931.FiveThree.Case1.FiveThreeCase1Data

@[expose] public section

/-! Kernel check of Case 1 matrix binding, inverse bounds, and `M * N = I mod 1009` for rows `310..366`. -/

namespace Conjectures.Erdos.P931
open Packed53.Width30

theorem case1NBound_310_ok : checkLimbBound 1009 367 (case1NPacked.getD 310 0) = true := case1Bound (by decide)
def case1MRow_310 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_310_bind : case1MRow_310 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_310_ok : checkLimbs 1009 367 310 0 (spComb 0 case1MRow_310 case1NPacked) = true := case1Product (cached tabU15 tabV11 tabS83 (by decide +kernel))

theorem case1NBound_311_ok : checkLimbBound 1009 367 (case1NPacked.getD 311 0) = true := case1Bound (by decide)
def case1MRow_311 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_311_bind : case1MRow_311 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_311_ok : checkLimbs 1009 367 311 0 (spComb 0 case1MRow_311 case1NPacked) = true := case1Product (cached tabU15 tabV11 tabS84 (by decide +kernel))

theorem case1NBound_312_ok : checkLimbBound 1009 367 (case1NPacked.getD 312 0) = true := case1Bound (by decide)
def case1MRow_312 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_312_bind : case1MRow_312 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_312_ok : checkLimbs 1009 367 312 0 (spComb 0 case1MRow_312 case1NPacked) = true := case1Product (cached tabU15 tabV11 tabS85 (by decide +kernel))

theorem case1NBound_313_ok : checkLimbBound 1009 367 (case1NPacked.getD 313 0) = true := case1Bound (by decide)
def case1MRow_313 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_313_bind : case1MRow_313 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_313_ok : checkLimbs 1009 367 313 0 (spComb 0 case1MRow_313 case1NPacked) = true := case1Product (cached tabU15 tabV11 tabS86 (by decide +kernel))

theorem case1NBound_314_ok : checkLimbBound 1009 367 (case1NPacked.getD 314 0) = true := case1Bound (by decide)
def case1MRow_314 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_314_bind : case1MRow_314 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_314_ok : checkLimbs 1009 367 314 0 (spComb 0 case1MRow_314 case1NPacked) = true := case1Product (cached tabU15 tabV11 tabS87 (by decide +kernel))

theorem case1NBound_315_ok : checkLimbBound 1009 367 (case1NPacked.getD 315 0) = true := case1Bound (by decide)
def case1MRow_315 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_315_bind : case1MRow_315 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_315_ok : checkLimbs 1009 367 315 0 (spComb 0 case1MRow_315 case1NPacked) = true := case1Product (cached tabU15 tabV11 tabS88 (by decide +kernel))

theorem case1NBound_316_ok : checkLimbBound 1009 367 (case1NPacked.getD 316 0) = true := case1Bound (by decide)
def case1MRow_316 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_316_bind : case1MRow_316 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_316_ok : checkLimbs 1009 367 316 0 (spComb 0 case1MRow_316 case1NPacked) = true := case1Product (cached tabU15 tabV11 tabS90 (by decide +kernel))

theorem case1NBound_317_ok : checkLimbBound 1009 367 (case1NPacked.getD 317 0) = true := case1Bound (by decide)
def case1MRow_317 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_317_bind : case1MRow_317 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_317_ok : checkLimbs 1009 367 317 0 (spComb 0 case1MRow_317 case1NPacked) = true := case1Product (cached tabU15 tabV11 tabS77 (by decide +kernel))

theorem case1NBound_318_ok : checkLimbBound 1009 367 (case1NPacked.getD 318 0) = true := case1Bound (by decide)
def case1MRow_318 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_318_bind : case1MRow_318 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_318_ok : checkLimbs 1009 367 318 0 (spComb 0 case1MRow_318 case1NPacked) = true := case1Product (cached tabU15 tabV11 tabS78 (by decide +kernel))

theorem case1NBound_319_ok : checkLimbBound 1009 367 (case1NPacked.getD 319 0) = true := case1Bound (by decide)
def case1MRow_319 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_319_bind : case1MRow_319 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_319_ok : checkLimbs 1009 367 319 0 (spComb 0 case1MRow_319 case1NPacked) = true := case1Product (cached tabU16 tabV4 tabS3 (by decide +kernel))

theorem case1NBound_320_ok : checkLimbBound 1009 367 (case1NPacked.getD 320 0) = true := case1Bound (by decide)
def case1MRow_320 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_320_bind : case1MRow_320 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_320_ok : checkLimbs 1009 367 320 0 (spComb 0 case1MRow_320 case1NPacked) = true := case1Product (cached tabU16 tabV4 tabS4 (by decide +kernel))

theorem case1NBound_321_ok : checkLimbBound 1009 367 (case1NPacked.getD 321 0) = true := case1Bound (by decide)
def case1MRow_321 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_321_bind : case1MRow_321 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_321_ok : checkLimbs 1009 367 321 0 (spComb 0 case1MRow_321 case1NPacked) = true := case1Product (cached tabU16 tabV4 tabS5 (by decide +kernel))

theorem case1NBound_322_ok : checkLimbBound 1009 367 (case1NPacked.getD 322 0) = true := case1Bound (by decide)
def case1MRow_322 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_322_bind : case1MRow_322 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_322_ok : checkLimbs 1009 367 322 0 (spComb 0 case1MRow_322 case1NPacked) = true := case1Product (cached tabU16 tabV4 tabS6 (by decide +kernel))

theorem case1NBound_323_ok : checkLimbBound 1009 367 (case1NPacked.getD 323 0) = true := case1Bound (by decide)
def case1MRow_323 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_323_bind : case1MRow_323 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_323_ok : checkLimbs 1009 367 323 0 (spComb 0 case1MRow_323 case1NPacked) = true := case1Product (cached tabU16 tabV5 tabS3 (by decide +kernel))

theorem case1NBound_324_ok : checkLimbBound 1009 367 (case1NPacked.getD 324 0) = true := case1Bound (by decide)
def case1MRow_324 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_324_bind : case1MRow_324 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_324_ok : checkLimbs 1009 367 324 0 (spComb 0 case1MRow_324 case1NPacked) = true := case1Product (cached tabU16 tabV5 tabS4 (by decide +kernel))

theorem case1NBound_325_ok : checkLimbBound 1009 367 (case1NPacked.getD 325 0) = true := case1Bound (by decide)
def case1MRow_325 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_325_bind : case1MRow_325 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_325_ok : checkLimbs 1009 367 325 0 (spComb 0 case1MRow_325 case1NPacked) = true := case1Product (cached tabU16 tabV7 tabS83 (by decide +kernel))

theorem case1NBound_326_ok : checkLimbBound 1009 367 (case1NPacked.getD 326 0) = true := case1Bound (by decide)
def case1MRow_326 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_326_bind : case1MRow_326 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_326_ok : checkLimbs 1009 367 326 0 (spComb 0 case1MRow_326 case1NPacked) = true := case1Product (cached tabU16 tabV8 tabS83 (by decide +kernel))

theorem case1NBound_327_ok : checkLimbBound 1009 367 (case1NPacked.getD 327 0) = true := case1Bound (by decide)
def case1MRow_327 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_327_bind : case1MRow_327 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_327_ok : checkLimbs 1009 367 327 0 (spComb 0 case1MRow_327 case1NPacked) = true := case1Product (cached tabU16 tabV8 tabS84 (by decide +kernel))

theorem case1NBound_328_ok : checkLimbBound 1009 367 (case1NPacked.getD 328 0) = true := case1Bound (by decide)
def case1MRow_328 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_328_bind : case1MRow_328 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_328_ok : checkLimbs 1009 367 328 0 (spComb 0 case1MRow_328 case1NPacked) = true := case1Product (cached tabU16 tabV9 tabS83 (by decide +kernel))

theorem case1NBound_329_ok : checkLimbBound 1009 367 (case1NPacked.getD 329 0) = true := case1Bound (by decide)
def case1MRow_329 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_329_bind : case1MRow_329 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_329_ok : checkLimbs 1009 367 329 0 (spComb 0 case1MRow_329 case1NPacked) = true := case1Product (cached tabU16 tabV9 tabS84 (by decide +kernel))

theorem case1NBound_330_ok : checkLimbBound 1009 367 (case1NPacked.getD 330 0) = true := case1Bound (by decide)
def case1MRow_330 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_330_bind : case1MRow_330 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_330_ok : checkLimbs 1009 367 330 0 (spComb 0 case1MRow_330 case1NPacked) = true := case1Product (cached tabU16 tabV9 tabS85 (by decide +kernel))

theorem case1NBound_331_ok : checkLimbBound 1009 367 (case1NPacked.getD 331 0) = true := case1Bound (by decide)
def case1MRow_331 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_331_bind : case1MRow_331 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_331_ok : checkLimbs 1009 367 331 0 (spComb 0 case1MRow_331 case1NPacked) = true := case1Product (cached tabU16 tabV10 tabS83 (by decide +kernel))

theorem case1NBound_332_ok : checkLimbBound 1009 367 (case1NPacked.getD 332 0) = true := case1Bound (by decide)
def case1MRow_332 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_332_bind : case1MRow_332 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_332_ok : checkLimbs 1009 367 332 0 (spComb 0 case1MRow_332 case1NPacked) = true := case1Product (cached tabU16 tabV10 tabS84 (by decide +kernel))

theorem case1NBound_333_ok : checkLimbBound 1009 367 (case1NPacked.getD 333 0) = true := case1Bound (by decide)
def case1MRow_333 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_333_bind : case1MRow_333 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_333_ok : checkLimbs 1009 367 333 0 (spComb 0 case1MRow_333 case1NPacked) = true := case1Product (cached tabU16 tabV10 tabS85 (by decide +kernel))

theorem case1NBound_334_ok : checkLimbBound 1009 367 (case1NPacked.getD 334 0) = true := case1Bound (by decide)
def case1MRow_334 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_334_bind : case1MRow_334 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_334_ok : checkLimbs 1009 367 334 0 (spComb 0 case1MRow_334 case1NPacked) = true := case1Product (cached tabU16 tabV10 tabS86 (by decide +kernel))

theorem case1NBound_335_ok : checkLimbBound 1009 367 (case1NPacked.getD 335 0) = true := case1Bound (by decide)
def case1MRow_335 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_335_bind : case1MRow_335 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_335_ok : checkLimbs 1009 367 335 0 (spComb 0 case1MRow_335 case1NPacked) = true := case1Product (cached tabU16 tabV11 tabS83 (by decide +kernel))

theorem case1NBound_336_ok : checkLimbBound 1009 367 (case1NPacked.getD 336 0) = true := case1Bound (by decide)
def case1MRow_336 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_336_bind : case1MRow_336 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_336_ok : checkLimbs 1009 367 336 0 (spComb 0 case1MRow_336 case1NPacked) = true := case1Product (cached tabU16 tabV11 tabS84 (by decide +kernel))

theorem case1NBound_337_ok : checkLimbBound 1009 367 (case1NPacked.getD 337 0) = true := case1Bound (by decide)
def case1MRow_337 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_337_bind : case1MRow_337 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_337_ok : checkLimbs 1009 367 337 0 (spComb 0 case1MRow_337 case1NPacked) = true := case1Product (cached tabU16 tabV11 tabS85 (by decide +kernel))

theorem case1NBound_338_ok : checkLimbBound 1009 367 (case1NPacked.getD 338 0) = true := case1Bound (by decide)
def case1MRow_338 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_338_bind : case1MRow_338 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_338_ok : checkLimbs 1009 367 338 0 (spComb 0 case1MRow_338 case1NPacked) = true := case1Product (cached tabU16 tabV11 tabS86 (by decide +kernel))

theorem case1NBound_339_ok : checkLimbBound 1009 367 (case1NPacked.getD 339 0) = true := case1Bound (by decide)
def case1MRow_339 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_339_bind : case1MRow_339 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_339_ok : checkLimbs 1009 367 339 0 (spComb 0 case1MRow_339 case1NPacked) = true := case1Product (cached tabU16 tabV11 tabS87 (by decide +kernel))

theorem case1NBound_340_ok : checkLimbBound 1009 367 (case1NPacked.getD 340 0) = true := case1Bound (by decide)
def case1MRow_340 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_340_bind : case1MRow_340 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_340_ok : checkLimbs 1009 367 340 0 (spComb 0 case1MRow_340 case1NPacked) = true := case1Product (cached tabU17 tabV4 tabS3 (by decide +kernel))

theorem case1NBound_341_ok : checkLimbBound 1009 367 (case1NPacked.getD 341 0) = true := case1Bound (by decide)
def case1MRow_341 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_341_bind : case1MRow_341 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_341_ok : checkLimbs 1009 367 341 0 (spComb 0 case1MRow_341 case1NPacked) = true := case1Product (cached tabU17 tabV4 tabS4 (by decide +kernel))

theorem case1NBound_342_ok : checkLimbBound 1009 367 (case1NPacked.getD 342 0) = true := case1Bound (by decide)
def case1MRow_342 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_342_bind : case1MRow_342 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_342_ok : checkLimbs 1009 367 342 0 (spComb 0 case1MRow_342 case1NPacked) = true := case1Product (cached tabU17 tabV4 tabS5 (by decide +kernel))

theorem case1NBound_343_ok : checkLimbBound 1009 367 (case1NPacked.getD 343 0) = true := case1Bound (by decide)
def case1MRow_343 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_343_bind : case1MRow_343 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_343_ok : checkLimbs 1009 367 343 0 (spComb 0 case1MRow_343 case1NPacked) = true := case1Product (cached tabU17 tabV5 tabS3 (by decide +kernel))

theorem case1NBound_344_ok : checkLimbBound 1009 367 (case1NPacked.getD 344 0) = true := case1Bound (by decide)
def case1MRow_344 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_344_bind : case1MRow_344 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_344_ok : checkLimbs 1009 367 344 0 (spComb 0 case1MRow_344 case1NPacked) = true := case1Product (cached tabU17 tabV8 tabS83 (by decide +kernel))

theorem case1NBound_345_ok : checkLimbBound 1009 367 (case1NPacked.getD 345 0) = true := case1Bound (by decide)
def case1MRow_345 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_345_bind : case1MRow_345 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_345_ok : checkLimbs 1009 367 345 0 (spComb 0 case1MRow_345 case1NPacked) = true := case1Product (cached tabU17 tabV9 tabS83 (by decide +kernel))

theorem case1NBound_346_ok : checkLimbBound 1009 367 (case1NPacked.getD 346 0) = true := case1Bound (by decide)
def case1MRow_346 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_346_bind : case1MRow_346 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_346_ok : checkLimbs 1009 367 346 0 (spComb 0 case1MRow_346 case1NPacked) = true := case1Product (cached tabU17 tabV9 tabS84 (by decide +kernel))

theorem case1NBound_347_ok : checkLimbBound 1009 367 (case1NPacked.getD 347 0) = true := case1Bound (by decide)
def case1MRow_347 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_347_bind : case1MRow_347 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_347_ok : checkLimbs 1009 367 347 0 (spComb 0 case1MRow_347 case1NPacked) = true := case1Product (cached tabU17 tabV10 tabS83 (by decide +kernel))

theorem case1NBound_348_ok : checkLimbBound 1009 367 (case1NPacked.getD 348 0) = true := case1Bound (by decide)
def case1MRow_348 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_348_bind : case1MRow_348 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_348_ok : checkLimbs 1009 367 348 0 (spComb 0 case1MRow_348 case1NPacked) = true := case1Product (cached tabU17 tabV10 tabS84 (by decide +kernel))

theorem case1NBound_349_ok : checkLimbBound 1009 367 (case1NPacked.getD 349 0) = true := case1Bound (by decide)
def case1MRow_349 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_349_bind : case1MRow_349 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_349_ok : checkLimbs 1009 367 349 0 (spComb 0 case1MRow_349 case1NPacked) = true := case1Product (cached tabU17 tabV10 tabS85 (by decide +kernel))

theorem case1NBound_350_ok : checkLimbBound 1009 367 (case1NPacked.getD 350 0) = true := case1Bound (by decide)
def case1MRow_350 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_350_bind : case1MRow_350 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_350_ok : checkLimbs 1009 367 350 0 (spComb 0 case1MRow_350 case1NPacked) = true := case1Product (cached tabU17 tabV11 tabS83 (by decide +kernel))

theorem case1NBound_351_ok : checkLimbBound 1009 367 (case1NPacked.getD 351 0) = true := case1Bound (by decide)
def case1MRow_351 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_351_bind : case1MRow_351 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_351_ok : checkLimbs 1009 367 351 0 (spComb 0 case1MRow_351 case1NPacked) = true := case1Product (cached tabU17 tabV11 tabS84 (by decide +kernel))

theorem case1NBound_352_ok : checkLimbBound 1009 367 (case1NPacked.getD 352 0) = true := case1Bound (by decide)
def case1MRow_352 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_352_bind : case1MRow_352 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_352_ok : checkLimbs 1009 367 352 0 (spComb 0 case1MRow_352 case1NPacked) = true := case1Product (cached tabU17 tabV11 tabS85 (by decide +kernel))

theorem case1NBound_353_ok : checkLimbBound 1009 367 (case1NPacked.getD 353 0) = true := case1Bound (by decide)
def case1MRow_353 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_353_bind : case1MRow_353 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_353_ok : checkLimbs 1009 367 353 0 (spComb 0 case1MRow_353 case1NPacked) = true := case1Product (cached tabU17 tabV11 tabS86 (by decide +kernel))

theorem case1NBound_354_ok : checkLimbBound 1009 367 (case1NPacked.getD 354 0) = true := case1Bound (by decide)
def case1MRow_354 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_354_bind : case1MRow_354 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_354_ok : checkLimbs 1009 367 354 0 (spComb 0 case1MRow_354 case1NPacked) = true := case1Product (cached tabU18 tabV4 tabS3 (by decide +kernel))

theorem case1NBound_355_ok : checkLimbBound 1009 367 (case1NPacked.getD 355 0) = true := case1Bound (by decide)
def case1MRow_355 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_355_bind : case1MRow_355 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_355_ok : checkLimbs 1009 367 355 0 (spComb 0 case1MRow_355 case1NPacked) = true := case1Product (cached tabU18 tabV4 tabS4 (by decide +kernel))

theorem case1NBound_356_ok : checkLimbBound 1009 367 (case1NPacked.getD 356 0) = true := case1Bound (by decide)
def case1MRow_356 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_356_bind : case1MRow_356 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_356_ok : checkLimbs 1009 367 356 0 (spComb 0 case1MRow_356 case1NPacked) = true := case1Product (cached tabU18 tabV9 tabS83 (by decide +kernel))

theorem case1NBound_357_ok : checkLimbBound 1009 367 (case1NPacked.getD 357 0) = true := case1Bound (by decide)
def case1MRow_357 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_357_bind : case1MRow_357 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_357_ok : checkLimbs 1009 367 357 0 (spComb 0 case1MRow_357 case1NPacked) = true := case1Product (cached tabU18 tabV10 tabS83 (by decide +kernel))

theorem case1NBound_358_ok : checkLimbBound 1009 367 (case1NPacked.getD 358 0) = true := case1Bound (by decide)
def case1MRow_358 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_358_bind : case1MRow_358 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_358_ok : checkLimbs 1009 367 358 0 (spComb 0 case1MRow_358 case1NPacked) = true := case1Product (cached tabU18 tabV10 tabS84 (by decide +kernel))

theorem case1NBound_359_ok : checkLimbBound 1009 367 (case1NPacked.getD 359 0) = true := case1Bound (by decide)
def case1MRow_359 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_359_bind : case1MRow_359 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_359_ok : checkLimbs 1009 367 359 0 (spComb 0 case1MRow_359 case1NPacked) = true := case1Product (cached tabU18 tabV11 tabS83 (by decide +kernel))

theorem case1NBound_360_ok : checkLimbBound 1009 367 (case1NPacked.getD 360 0) = true := case1Bound (by decide)
def case1MRow_360 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_360_bind : case1MRow_360 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_360_ok : checkLimbs 1009 367 360 0 (spComb 0 case1MRow_360 case1NPacked) = true := case1Product (cached tabU18 tabV11 tabS84 (by decide +kernel))

theorem case1NBound_361_ok : checkLimbBound 1009 367 (case1NPacked.getD 361 0) = true := case1Bound (by decide)
def case1MRow_361 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_361_bind : case1MRow_361 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_361_ok : checkLimbs 1009 367 361 0 (spComb 0 case1MRow_361 case1NPacked) = true := case1Product (cached tabU18 tabV11 tabS85 (by decide +kernel))

theorem case1NBound_362_ok : checkLimbBound 1009 367 (case1NPacked.getD 362 0) = true := case1Bound (by decide)
def case1MRow_362 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_362_bind : case1MRow_362 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_362_ok : checkLimbs 1009 367 362 0 (spComb 0 case1MRow_362 case1NPacked) = true := case1Product (cached tabU19 tabV4 tabS3 (by decide +kernel))

theorem case1NBound_363_ok : checkLimbBound 1009 367 (case1NPacked.getD 363 0) = true := case1Bound (by decide)
def case1MRow_363 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_363_bind : case1MRow_363 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_363_ok : checkLimbs 1009 367 363 0 (spComb 0 case1MRow_363 case1NPacked) = true := case1Product (cached tabU19 tabV10 tabS83 (by decide +kernel))

theorem case1NBound_364_ok : checkLimbBound 1009 367 (case1NPacked.getD 364 0) = true := case1Bound (by decide)
def case1MRow_364 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_364_bind : case1MRow_364 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_364_ok : checkLimbs 1009 367 364 0 (spComb 0 case1MRow_364 case1NPacked) = true := case1Product (cached tabU19 tabV11 tabS83 (by decide +kernel))

theorem case1NBound_365_ok : checkLimbBound 1009 367 (case1NPacked.getD 365 0) = true := case1Bound (by decide)
def case1MRow_365 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_365_bind : case1MRow_365 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_365_ok : checkLimbs 1009 367 365 0 (spComb 0 case1MRow_365 case1NPacked) = true := case1Product (cached tabU19 tabV11 tabS84 (by decide +kernel))

theorem case1NBound_366_ok : checkLimbBound 1009 367 (case1NPacked.getD 366 0) = true := case1Bound (by decide)
def case1MRow_366 : List ℕ := case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case1MRow_366_bind : case1MRow_366 = case1Low367.map (entryMod53 1009 15 7 (case1Rows.getD 366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case1Row_366_ok : checkLimbs 1009 367 366 0 (spComb 0 case1MRow_366 case1NPacked) = true := case1Product (cached tabU20 tabV11 tabS83 (by decide +kernel))

end Conjectures.Erdos.P931
