module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case5.FiveThreeCase5NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case5MRow_300 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_300_bind : case5MRow_300 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_300_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 300 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_300_ok : checkLimbsB 32 4294967296 1009 1397 300 0 (spComb 0 case5MRow_300 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_301 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_301_bind : case5MRow_301 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_301_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 301 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_301_ok : checkLimbsB 32 4294967296 1009 1397 301 0 (spComb 0 case5MRow_301 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_302 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_302_bind : case5MRow_302 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_302_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 302 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_302_ok : checkLimbsB 32 4294967296 1009 1397 302 0 (spComb 0 case5MRow_302 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_303 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_303_bind : case5MRow_303 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_303_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 303 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_303_ok : checkLimbsB 32 4294967296 1009 1397 303 0 (spComb 0 case5MRow_303 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_304 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_304_bind : case5MRow_304 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_304_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 304 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_304_ok : checkLimbsB 32 4294967296 1009 1397 304 0 (spComb 0 case5MRow_304 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_305 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_305_bind : case5MRow_305 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_305_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 305 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_305_ok : checkLimbsB 32 4294967296 1009 1397 305 0 (spComb 0 case5MRow_305 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_306 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_306_bind : case5MRow_306 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_306_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 306 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_306_ok : checkLimbsB 32 4294967296 1009 1397 306 0 (spComb 0 case5MRow_306 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_307 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_307_bind : case5MRow_307 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_307_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 307 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_307_ok : checkLimbsB 32 4294967296 1009 1397 307 0 (spComb 0 case5MRow_307 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_308 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_308_bind : case5MRow_308 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_308_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 308 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_308_ok : checkLimbsB 32 4294967296 1009 1397 308 0 (spComb 0 case5MRow_308 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_309 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_309_bind : case5MRow_309 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_309_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 309 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_309_ok : checkLimbsB 32 4294967296 1009 1397 309 0 (spComb 0 case5MRow_309 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_310 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_310_bind : case5MRow_310 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_310_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 310 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_310_ok : checkLimbsB 32 4294967296 1009 1397 310 0 (spComb 0 case5MRow_310 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_311 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_311_bind : case5MRow_311 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_311_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 311 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_311_ok : checkLimbsB 32 4294967296 1009 1397 311 0 (spComb 0 case5MRow_311 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_312 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_312_bind : case5MRow_312 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_312_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 312 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_312_ok : checkLimbsB 32 4294967296 1009 1397 312 0 (spComb 0 case5MRow_312 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_313 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_313_bind : case5MRow_313 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_313_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 313 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_313_ok : checkLimbsB 32 4294967296 1009 1397 313 0 (spComb 0 case5MRow_313 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_314 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_314_bind : case5MRow_314 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_314_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 314 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_314_ok : checkLimbsB 32 4294967296 1009 1397 314 0 (spComb 0 case5MRow_314 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_315 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_315_bind : case5MRow_315 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_315_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 315 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_315_ok : checkLimbsB 32 4294967296 1009 1397 315 0 (spComb 0 case5MRow_315 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_316 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_316_bind : case5MRow_316 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_316_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 316 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_316_ok : checkLimbsB 32 4294967296 1009 1397 316 0 (spComb 0 case5MRow_316 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_317 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_317_bind : case5MRow_317 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_317_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 317 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_317_ok : checkLimbsB 32 4294967296 1009 1397 317 0 (spComb 0 case5MRow_317 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_318 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_318_bind : case5MRow_318 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_318_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 318 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_318_ok : checkLimbsB 32 4294967296 1009 1397 318 0 (spComb 0 case5MRow_318 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_319 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_319_bind : case5MRow_319 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_319_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 319 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_319_ok : checkLimbsB 32 4294967296 1009 1397 319 0 (spComb 0 case5MRow_319 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_320 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_320_bind : case5MRow_320 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_320_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 320 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_320_ok : checkLimbsB 32 4294967296 1009 1397 320 0 (spComb 0 case5MRow_320 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_321 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_321_bind : case5MRow_321 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_321_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 321 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_321_ok : checkLimbsB 32 4294967296 1009 1397 321 0 (spComb 0 case5MRow_321 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_322 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_322_bind : case5MRow_322 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_322_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 322 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_322_ok : checkLimbsB 32 4294967296 1009 1397 322 0 (spComb 0 case5MRow_322 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_323 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_323_bind : case5MRow_323 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_323_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 323 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_323_ok : checkLimbsB 32 4294967296 1009 1397 323 0 (spComb 0 case5MRow_323 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_324 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_324_bind : case5MRow_324 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_324_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 324 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_324_ok : checkLimbsB 32 4294967296 1009 1397 324 0 (spComb 0 case5MRow_324 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_325 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_325_bind : case5MRow_325 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_325_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 325 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_325_ok : checkLimbsB 32 4294967296 1009 1397 325 0 (spComb 0 case5MRow_325 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_326 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_326_bind : case5MRow_326 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_326_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 326 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_326_ok : checkLimbsB 32 4294967296 1009 1397 326 0 (spComb 0 case5MRow_326 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_327 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_327_bind : case5MRow_327 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_327_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 327 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_327_ok : checkLimbsB 32 4294967296 1009 1397 327 0 (spComb 0 case5MRow_327 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_328 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_328_bind : case5MRow_328 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_328_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 328 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_328_ok : checkLimbsB 32 4294967296 1009 1397 328 0 (spComb 0 case5MRow_328 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_329 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_329_bind : case5MRow_329 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_329_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 329 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_329_ok : checkLimbsB 32 4294967296 1009 1397 329 0 (spComb 0 case5MRow_329 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_330 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_330_bind : case5MRow_330 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_330_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 330 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_330_ok : checkLimbsB 32 4294967296 1009 1397 330 0 (spComb 0 case5MRow_330 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_331 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_331_bind : case5MRow_331 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_331_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 331 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_331_ok : checkLimbsB 32 4294967296 1009 1397 331 0 (spComb 0 case5MRow_331 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_332 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_332_bind : case5MRow_332 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_332_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 332 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_332_ok : checkLimbsB 32 4294967296 1009 1397 332 0 (spComb 0 case5MRow_332 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_333 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_333_bind : case5MRow_333 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_333_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 333 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_333_ok : checkLimbsB 32 4294967296 1009 1397 333 0 (spComb 0 case5MRow_333 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_334 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_334_bind : case5MRow_334 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_334_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 334 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_334_ok : checkLimbsB 32 4294967296 1009 1397 334 0 (spComb 0 case5MRow_334 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_335 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_335_bind : case5MRow_335 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_335_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 335 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_335_ok : checkLimbsB 32 4294967296 1009 1397 335 0 (spComb 0 case5MRow_335 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_336 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_336_bind : case5MRow_336 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_336_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 336 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_336_ok : checkLimbsB 32 4294967296 1009 1397 336 0 (spComb 0 case5MRow_336 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_337 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_337_bind : case5MRow_337 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_337_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 337 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_337_ok : checkLimbsB 32 4294967296 1009 1397 337 0 (spComb 0 case5MRow_337 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_338 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_338_bind : case5MRow_338 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_338_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 338 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_338_ok : checkLimbsB 32 4294967296 1009 1397 338 0 (spComb 0 case5MRow_338 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_339 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_339_bind : case5MRow_339 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_339_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 339 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_339_ok : checkLimbsB 32 4294967296 1009 1397 339 0 (spComb 0 case5MRow_339 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_340 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_340_bind : case5MRow_340 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_340_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 340 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_340_ok : checkLimbsB 32 4294967296 1009 1397 340 0 (spComb 0 case5MRow_340 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_341 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_341_bind : case5MRow_341 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_341_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 341 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_341_ok : checkLimbsB 32 4294967296 1009 1397 341 0 (spComb 0 case5MRow_341 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_342 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_342_bind : case5MRow_342 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_342_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 342 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_342_ok : checkLimbsB 32 4294967296 1009 1397 342 0 (spComb 0 case5MRow_342 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_343 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_343_bind : case5MRow_343 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_343_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 343 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_343_ok : checkLimbsB 32 4294967296 1009 1397 343 0 (spComb 0 case5MRow_343 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_344 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_344_bind : case5MRow_344 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_344_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 344 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_344_ok : checkLimbsB 32 4294967296 1009 1397 344 0 (spComb 0 case5MRow_344 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_345 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_345_bind : case5MRow_345 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_345_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 345 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_345_ok : checkLimbsB 32 4294967296 1009 1397 345 0 (spComb 0 case5MRow_345 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_346 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_346_bind : case5MRow_346 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_346_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 346 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_346_ok : checkLimbsB 32 4294967296 1009 1397 346 0 (spComb 0 case5MRow_346 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_347 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_347_bind : case5MRow_347 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_347_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 347 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_347_ok : checkLimbsB 32 4294967296 1009 1397 347 0 (spComb 0 case5MRow_347 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_348 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_348_bind : case5MRow_348 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_348_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 348 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_348_ok : checkLimbsB 32 4294967296 1009 1397 348 0 (spComb 0 case5MRow_348 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_349 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_349_bind : case5MRow_349 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_349_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 349 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_349_ok : checkLimbsB 32 4294967296 1009 1397 349 0 (spComb 0 case5MRow_349 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRows_6 : List (List ℕ) := [
  case5MRow_300, case5MRow_301, case5MRow_302, case5MRow_303, case5MRow_304, case5MRow_305, case5MRow_306, case5MRow_307,
  case5MRow_308, case5MRow_309, case5MRow_310, case5MRow_311, case5MRow_312, case5MRow_313, case5MRow_314, case5MRow_315,
  case5MRow_316, case5MRow_317, case5MRow_318, case5MRow_319, case5MRow_320, case5MRow_321, case5MRow_322, case5MRow_323,
  case5MRow_324, case5MRow_325, case5MRow_326, case5MRow_327, case5MRow_328, case5MRow_329, case5MRow_330, case5MRow_331,
  case5MRow_332, case5MRow_333, case5MRow_334, case5MRow_335, case5MRow_336, case5MRow_337, case5MRow_338, case5MRow_339,
  case5MRow_340, case5MRow_341, case5MRow_342, case5MRow_343, case5MRow_344, case5MRow_345, case5MRow_346, case5MRow_347,
  case5MRow_348, case5MRow_349
]
theorem case5MRows_6_len : case5MRows_6.length = 50 := by simp only [case5MRows_6, List.length_cons, List.length_nil]

theorem case5NBound_c6 (i : ℕ) (h1 : 300 ≤ i) (h2 : i < 350) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 325
    (Packed53.rangeSplit 312
      (Packed53.rangeSplit 306
        (Packed53.rangeSplit 303
          (Packed53.rangeSplit 301
            (Packed53.rangeOne case5NBound_300_ok)
            (Packed53.rangeSplit 302
              (Packed53.rangeOne case5NBound_301_ok)
              (Packed53.rangeOne case5NBound_302_ok)))
          (Packed53.rangeSplit 304
            (Packed53.rangeOne case5NBound_303_ok)
            (Packed53.rangeSplit 305
              (Packed53.rangeOne case5NBound_304_ok)
              (Packed53.rangeOne case5NBound_305_ok))))
        (Packed53.rangeSplit 309
          (Packed53.rangeSplit 307
            (Packed53.rangeOne case5NBound_306_ok)
            (Packed53.rangeSplit 308
              (Packed53.rangeOne case5NBound_307_ok)
              (Packed53.rangeOne case5NBound_308_ok)))
          (Packed53.rangeSplit 310
            (Packed53.rangeOne case5NBound_309_ok)
            (Packed53.rangeSplit 311
              (Packed53.rangeOne case5NBound_310_ok)
              (Packed53.rangeOne case5NBound_311_ok)))))
      (Packed53.rangeSplit 318
        (Packed53.rangeSplit 315
          (Packed53.rangeSplit 313
            (Packed53.rangeOne case5NBound_312_ok)
            (Packed53.rangeSplit 314
              (Packed53.rangeOne case5NBound_313_ok)
              (Packed53.rangeOne case5NBound_314_ok)))
          (Packed53.rangeSplit 316
            (Packed53.rangeOne case5NBound_315_ok)
            (Packed53.rangeSplit 317
              (Packed53.rangeOne case5NBound_316_ok)
              (Packed53.rangeOne case5NBound_317_ok))))
        (Packed53.rangeSplit 321
          (Packed53.rangeSplit 319
            (Packed53.rangeOne case5NBound_318_ok)
            (Packed53.rangeSplit 320
              (Packed53.rangeOne case5NBound_319_ok)
              (Packed53.rangeOne case5NBound_320_ok)))
          (Packed53.rangeSplit 323
            (Packed53.rangeSplit 322
              (Packed53.rangeOne case5NBound_321_ok)
              (Packed53.rangeOne case5NBound_322_ok))
            (Packed53.rangeSplit 324
              (Packed53.rangeOne case5NBound_323_ok)
              (Packed53.rangeOne case5NBound_324_ok))))))
    (Packed53.rangeSplit 337
      (Packed53.rangeSplit 331
        (Packed53.rangeSplit 328
          (Packed53.rangeSplit 326
            (Packed53.rangeOne case5NBound_325_ok)
            (Packed53.rangeSplit 327
              (Packed53.rangeOne case5NBound_326_ok)
              (Packed53.rangeOne case5NBound_327_ok)))
          (Packed53.rangeSplit 329
            (Packed53.rangeOne case5NBound_328_ok)
            (Packed53.rangeSplit 330
              (Packed53.rangeOne case5NBound_329_ok)
              (Packed53.rangeOne case5NBound_330_ok))))
        (Packed53.rangeSplit 334
          (Packed53.rangeSplit 332
            (Packed53.rangeOne case5NBound_331_ok)
            (Packed53.rangeSplit 333
              (Packed53.rangeOne case5NBound_332_ok)
              (Packed53.rangeOne case5NBound_333_ok)))
          (Packed53.rangeSplit 335
            (Packed53.rangeOne case5NBound_334_ok)
            (Packed53.rangeSplit 336
              (Packed53.rangeOne case5NBound_335_ok)
              (Packed53.rangeOne case5NBound_336_ok)))))
      (Packed53.rangeSplit 343
        (Packed53.rangeSplit 340
          (Packed53.rangeSplit 338
            (Packed53.rangeOne case5NBound_337_ok)
            (Packed53.rangeSplit 339
              (Packed53.rangeOne case5NBound_338_ok)
              (Packed53.rangeOne case5NBound_339_ok)))
          (Packed53.rangeSplit 341
            (Packed53.rangeOne case5NBound_340_ok)
            (Packed53.rangeSplit 342
              (Packed53.rangeOne case5NBound_341_ok)
              (Packed53.rangeOne case5NBound_342_ok))))
        (Packed53.rangeSplit 346
          (Packed53.rangeSplit 344
            (Packed53.rangeOne case5NBound_343_ok)
            (Packed53.rangeSplit 345
              (Packed53.rangeOne case5NBound_344_ok)
              (Packed53.rangeOne case5NBound_345_ok)))
          (Packed53.rangeSplit 348
            (Packed53.rangeSplit 347
              (Packed53.rangeOne case5NBound_346_ok)
              (Packed53.rangeOne case5NBound_347_ok))
            (Packed53.rangeSplit 349
              (Packed53.rangeOne case5NBound_348_ok)
              (Packed53.rangeOne case5NBound_349_ok)))))))

theorem case5MRow_bind_c6 (i : ℕ) (h1 : 300 ≤ i) (h2 : i < 350) :
    case5MRows_6.getD (i - 300) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 325
    (Packed53.rangeSplit 312
      (Packed53.rangeSplit 306
        (Packed53.rangeSplit 303
          (Packed53.rangeSplit 301
            (Packed53.rangeOne case5MRow_300_bind)
            (Packed53.rangeSplit 302
              (Packed53.rangeOne case5MRow_301_bind)
              (Packed53.rangeOne case5MRow_302_bind)))
          (Packed53.rangeSplit 304
            (Packed53.rangeOne case5MRow_303_bind)
            (Packed53.rangeSplit 305
              (Packed53.rangeOne case5MRow_304_bind)
              (Packed53.rangeOne case5MRow_305_bind))))
        (Packed53.rangeSplit 309
          (Packed53.rangeSplit 307
            (Packed53.rangeOne case5MRow_306_bind)
            (Packed53.rangeSplit 308
              (Packed53.rangeOne case5MRow_307_bind)
              (Packed53.rangeOne case5MRow_308_bind)))
          (Packed53.rangeSplit 310
            (Packed53.rangeOne case5MRow_309_bind)
            (Packed53.rangeSplit 311
              (Packed53.rangeOne case5MRow_310_bind)
              (Packed53.rangeOne case5MRow_311_bind)))))
      (Packed53.rangeSplit 318
        (Packed53.rangeSplit 315
          (Packed53.rangeSplit 313
            (Packed53.rangeOne case5MRow_312_bind)
            (Packed53.rangeSplit 314
              (Packed53.rangeOne case5MRow_313_bind)
              (Packed53.rangeOne case5MRow_314_bind)))
          (Packed53.rangeSplit 316
            (Packed53.rangeOne case5MRow_315_bind)
            (Packed53.rangeSplit 317
              (Packed53.rangeOne case5MRow_316_bind)
              (Packed53.rangeOne case5MRow_317_bind))))
        (Packed53.rangeSplit 321
          (Packed53.rangeSplit 319
            (Packed53.rangeOne case5MRow_318_bind)
            (Packed53.rangeSplit 320
              (Packed53.rangeOne case5MRow_319_bind)
              (Packed53.rangeOne case5MRow_320_bind)))
          (Packed53.rangeSplit 323
            (Packed53.rangeSplit 322
              (Packed53.rangeOne case5MRow_321_bind)
              (Packed53.rangeOne case5MRow_322_bind))
            (Packed53.rangeSplit 324
              (Packed53.rangeOne case5MRow_323_bind)
              (Packed53.rangeOne case5MRow_324_bind))))))
    (Packed53.rangeSplit 337
      (Packed53.rangeSplit 331
        (Packed53.rangeSplit 328
          (Packed53.rangeSplit 326
            (Packed53.rangeOne case5MRow_325_bind)
            (Packed53.rangeSplit 327
              (Packed53.rangeOne case5MRow_326_bind)
              (Packed53.rangeOne case5MRow_327_bind)))
          (Packed53.rangeSplit 329
            (Packed53.rangeOne case5MRow_328_bind)
            (Packed53.rangeSplit 330
              (Packed53.rangeOne case5MRow_329_bind)
              (Packed53.rangeOne case5MRow_330_bind))))
        (Packed53.rangeSplit 334
          (Packed53.rangeSplit 332
            (Packed53.rangeOne case5MRow_331_bind)
            (Packed53.rangeSplit 333
              (Packed53.rangeOne case5MRow_332_bind)
              (Packed53.rangeOne case5MRow_333_bind)))
          (Packed53.rangeSplit 335
            (Packed53.rangeOne case5MRow_334_bind)
            (Packed53.rangeSplit 336
              (Packed53.rangeOne case5MRow_335_bind)
              (Packed53.rangeOne case5MRow_336_bind)))))
      (Packed53.rangeSplit 343
        (Packed53.rangeSplit 340
          (Packed53.rangeSplit 338
            (Packed53.rangeOne case5MRow_337_bind)
            (Packed53.rangeSplit 339
              (Packed53.rangeOne case5MRow_338_bind)
              (Packed53.rangeOne case5MRow_339_bind)))
          (Packed53.rangeSplit 341
            (Packed53.rangeOne case5MRow_340_bind)
            (Packed53.rangeSplit 342
              (Packed53.rangeOne case5MRow_341_bind)
              (Packed53.rangeOne case5MRow_342_bind))))
        (Packed53.rangeSplit 346
          (Packed53.rangeSplit 344
            (Packed53.rangeOne case5MRow_343_bind)
            (Packed53.rangeSplit 345
              (Packed53.rangeOne case5MRow_344_bind)
              (Packed53.rangeOne case5MRow_345_bind)))
          (Packed53.rangeSplit 348
            (Packed53.rangeSplit 347
              (Packed53.rangeOne case5MRow_346_bind)
              (Packed53.rangeOne case5MRow_347_bind))
            (Packed53.rangeSplit 349
              (Packed53.rangeOne case5MRow_348_bind)
              (Packed53.rangeOne case5MRow_349_bind)))))))

theorem case5Row_ok_c6 (i : ℕ) (h1 : 300 ≤ i) (h2 : i < 350) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MRows_6.getD (i - 300) []) case5NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 325
    (Packed53.rangeSplit 312
      (Packed53.rangeSplit 306
        (Packed53.rangeSplit 303
          (Packed53.rangeSplit 301
            (Packed53.rangeOne case5Row_300_ok)
            (Packed53.rangeSplit 302
              (Packed53.rangeOne case5Row_301_ok)
              (Packed53.rangeOne case5Row_302_ok)))
          (Packed53.rangeSplit 304
            (Packed53.rangeOne case5Row_303_ok)
            (Packed53.rangeSplit 305
              (Packed53.rangeOne case5Row_304_ok)
              (Packed53.rangeOne case5Row_305_ok))))
        (Packed53.rangeSplit 309
          (Packed53.rangeSplit 307
            (Packed53.rangeOne case5Row_306_ok)
            (Packed53.rangeSplit 308
              (Packed53.rangeOne case5Row_307_ok)
              (Packed53.rangeOne case5Row_308_ok)))
          (Packed53.rangeSplit 310
            (Packed53.rangeOne case5Row_309_ok)
            (Packed53.rangeSplit 311
              (Packed53.rangeOne case5Row_310_ok)
              (Packed53.rangeOne case5Row_311_ok)))))
      (Packed53.rangeSplit 318
        (Packed53.rangeSplit 315
          (Packed53.rangeSplit 313
            (Packed53.rangeOne case5Row_312_ok)
            (Packed53.rangeSplit 314
              (Packed53.rangeOne case5Row_313_ok)
              (Packed53.rangeOne case5Row_314_ok)))
          (Packed53.rangeSplit 316
            (Packed53.rangeOne case5Row_315_ok)
            (Packed53.rangeSplit 317
              (Packed53.rangeOne case5Row_316_ok)
              (Packed53.rangeOne case5Row_317_ok))))
        (Packed53.rangeSplit 321
          (Packed53.rangeSplit 319
            (Packed53.rangeOne case5Row_318_ok)
            (Packed53.rangeSplit 320
              (Packed53.rangeOne case5Row_319_ok)
              (Packed53.rangeOne case5Row_320_ok)))
          (Packed53.rangeSplit 323
            (Packed53.rangeSplit 322
              (Packed53.rangeOne case5Row_321_ok)
              (Packed53.rangeOne case5Row_322_ok))
            (Packed53.rangeSplit 324
              (Packed53.rangeOne case5Row_323_ok)
              (Packed53.rangeOne case5Row_324_ok))))))
    (Packed53.rangeSplit 337
      (Packed53.rangeSplit 331
        (Packed53.rangeSplit 328
          (Packed53.rangeSplit 326
            (Packed53.rangeOne case5Row_325_ok)
            (Packed53.rangeSplit 327
              (Packed53.rangeOne case5Row_326_ok)
              (Packed53.rangeOne case5Row_327_ok)))
          (Packed53.rangeSplit 329
            (Packed53.rangeOne case5Row_328_ok)
            (Packed53.rangeSplit 330
              (Packed53.rangeOne case5Row_329_ok)
              (Packed53.rangeOne case5Row_330_ok))))
        (Packed53.rangeSplit 334
          (Packed53.rangeSplit 332
            (Packed53.rangeOne case5Row_331_ok)
            (Packed53.rangeSplit 333
              (Packed53.rangeOne case5Row_332_ok)
              (Packed53.rangeOne case5Row_333_ok)))
          (Packed53.rangeSplit 335
            (Packed53.rangeOne case5Row_334_ok)
            (Packed53.rangeSplit 336
              (Packed53.rangeOne case5Row_335_ok)
              (Packed53.rangeOne case5Row_336_ok)))))
      (Packed53.rangeSplit 343
        (Packed53.rangeSplit 340
          (Packed53.rangeSplit 338
            (Packed53.rangeOne case5Row_337_ok)
            (Packed53.rangeSplit 339
              (Packed53.rangeOne case5Row_338_ok)
              (Packed53.rangeOne case5Row_339_ok)))
          (Packed53.rangeSplit 341
            (Packed53.rangeOne case5Row_340_ok)
            (Packed53.rangeSplit 342
              (Packed53.rangeOne case5Row_341_ok)
              (Packed53.rangeOne case5Row_342_ok))))
        (Packed53.rangeSplit 346
          (Packed53.rangeSplit 344
            (Packed53.rangeOne case5Row_343_ok)
            (Packed53.rangeSplit 345
              (Packed53.rangeOne case5Row_344_ok)
              (Packed53.rangeOne case5Row_345_ok)))
          (Packed53.rangeSplit 348
            (Packed53.rangeSplit 347
              (Packed53.rangeOne case5Row_346_ok)
              (Packed53.rangeOne case5Row_347_ok))
            (Packed53.rangeSplit 349
              (Packed53.rangeOne case5Row_348_ok)
              (Packed53.rangeOne case5Row_349_ok)))))))

end Conjectures.Erdos.P931
