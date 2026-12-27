module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case10.FiveThreeCase10NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case10MRow_300 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_300_bind : case10MRow_300 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_300_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 300 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_300_ok : checkLimbsB 32 4294967296 1009 1017 300 0 (spComb 0 case10MRow_300 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_301 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_301_bind : case10MRow_301 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_301_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 301 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_301_ok : checkLimbsB 32 4294967296 1009 1017 301 0 (spComb 0 case10MRow_301 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_302 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_302_bind : case10MRow_302 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_302_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 302 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_302_ok : checkLimbsB 32 4294967296 1009 1017 302 0 (spComb 0 case10MRow_302 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_303 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_303_bind : case10MRow_303 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_303_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 303 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_303_ok : checkLimbsB 32 4294967296 1009 1017 303 0 (spComb 0 case10MRow_303 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_304 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_304_bind : case10MRow_304 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_304_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 304 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_304_ok : checkLimbsB 32 4294967296 1009 1017 304 0 (spComb 0 case10MRow_304 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_305 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_305_bind : case10MRow_305 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_305_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 305 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_305_ok : checkLimbsB 32 4294967296 1009 1017 305 0 (spComb 0 case10MRow_305 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_306 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_306_bind : case10MRow_306 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_306_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 306 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_306_ok : checkLimbsB 32 4294967296 1009 1017 306 0 (spComb 0 case10MRow_306 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_307 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_307_bind : case10MRow_307 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_307_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 307 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_307_ok : checkLimbsB 32 4294967296 1009 1017 307 0 (spComb 0 case10MRow_307 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_308 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_308_bind : case10MRow_308 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_308_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 308 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_308_ok : checkLimbsB 32 4294967296 1009 1017 308 0 (spComb 0 case10MRow_308 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_309 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_309_bind : case10MRow_309 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_309_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 309 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_309_ok : checkLimbsB 32 4294967296 1009 1017 309 0 (spComb 0 case10MRow_309 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_310 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_310_bind : case10MRow_310 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_310_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 310 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_310_ok : checkLimbsB 32 4294967296 1009 1017 310 0 (spComb 0 case10MRow_310 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_311 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_311_bind : case10MRow_311 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_311_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 311 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_311_ok : checkLimbsB 32 4294967296 1009 1017 311 0 (spComb 0 case10MRow_311 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_312 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_312_bind : case10MRow_312 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_312_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 312 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_312_ok : checkLimbsB 32 4294967296 1009 1017 312 0 (spComb 0 case10MRow_312 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_313 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_313_bind : case10MRow_313 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_313_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 313 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_313_ok : checkLimbsB 32 4294967296 1009 1017 313 0 (spComb 0 case10MRow_313 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_314 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_314_bind : case10MRow_314 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_314_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 314 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_314_ok : checkLimbsB 32 4294967296 1009 1017 314 0 (spComb 0 case10MRow_314 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_315 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_315_bind : case10MRow_315 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_315_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 315 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_315_ok : checkLimbsB 32 4294967296 1009 1017 315 0 (spComb 0 case10MRow_315 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_316 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_316_bind : case10MRow_316 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_316_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 316 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_316_ok : checkLimbsB 32 4294967296 1009 1017 316 0 (spComb 0 case10MRow_316 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_317 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_317_bind : case10MRow_317 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_317_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 317 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_317_ok : checkLimbsB 32 4294967296 1009 1017 317 0 (spComb 0 case10MRow_317 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_318 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_318_bind : case10MRow_318 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_318_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 318 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_318_ok : checkLimbsB 32 4294967296 1009 1017 318 0 (spComb 0 case10MRow_318 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_319 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_319_bind : case10MRow_319 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_319_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 319 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_319_ok : checkLimbsB 32 4294967296 1009 1017 319 0 (spComb 0 case10MRow_319 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_320 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_320_bind : case10MRow_320 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_320_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 320 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_320_ok : checkLimbsB 32 4294967296 1009 1017 320 0 (spComb 0 case10MRow_320 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_321 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_321_bind : case10MRow_321 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_321_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 321 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_321_ok : checkLimbsB 32 4294967296 1009 1017 321 0 (spComb 0 case10MRow_321 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_322 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_322_bind : case10MRow_322 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_322_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 322 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_322_ok : checkLimbsB 32 4294967296 1009 1017 322 0 (spComb 0 case10MRow_322 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_323 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_323_bind : case10MRow_323 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_323_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 323 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_323_ok : checkLimbsB 32 4294967296 1009 1017 323 0 (spComb 0 case10MRow_323 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_324 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_324_bind : case10MRow_324 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_324_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 324 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_324_ok : checkLimbsB 32 4294967296 1009 1017 324 0 (spComb 0 case10MRow_324 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_325 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_325_bind : case10MRow_325 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_325_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 325 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_325_ok : checkLimbsB 32 4294967296 1009 1017 325 0 (spComb 0 case10MRow_325 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_326 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_326_bind : case10MRow_326 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_326_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 326 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_326_ok : checkLimbsB 32 4294967296 1009 1017 326 0 (spComb 0 case10MRow_326 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_327 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_327_bind : case10MRow_327 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_327_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 327 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_327_ok : checkLimbsB 32 4294967296 1009 1017 327 0 (spComb 0 case10MRow_327 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_328 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_328_bind : case10MRow_328 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_328_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 328 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_328_ok : checkLimbsB 32 4294967296 1009 1017 328 0 (spComb 0 case10MRow_328 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_329 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_329_bind : case10MRow_329 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_329_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 329 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_329_ok : checkLimbsB 32 4294967296 1009 1017 329 0 (spComb 0 case10MRow_329 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_330 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_330_bind : case10MRow_330 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_330_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 330 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_330_ok : checkLimbsB 32 4294967296 1009 1017 330 0 (spComb 0 case10MRow_330 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_331 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_331_bind : case10MRow_331 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_331_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 331 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_331_ok : checkLimbsB 32 4294967296 1009 1017 331 0 (spComb 0 case10MRow_331 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_332 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_332_bind : case10MRow_332 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_332_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 332 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_332_ok : checkLimbsB 32 4294967296 1009 1017 332 0 (spComb 0 case10MRow_332 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_333 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_333_bind : case10MRow_333 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_333_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 333 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_333_ok : checkLimbsB 32 4294967296 1009 1017 333 0 (spComb 0 case10MRow_333 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_334 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_334_bind : case10MRow_334 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_334_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 334 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_334_ok : checkLimbsB 32 4294967296 1009 1017 334 0 (spComb 0 case10MRow_334 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_335 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_335_bind : case10MRow_335 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_335_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 335 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_335_ok : checkLimbsB 32 4294967296 1009 1017 335 0 (spComb 0 case10MRow_335 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_336 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_336_bind : case10MRow_336 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_336_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 336 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_336_ok : checkLimbsB 32 4294967296 1009 1017 336 0 (spComb 0 case10MRow_336 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_337 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_337_bind : case10MRow_337 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_337_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 337 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_337_ok : checkLimbsB 32 4294967296 1009 1017 337 0 (spComb 0 case10MRow_337 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_338 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_338_bind : case10MRow_338 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_338_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 338 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_338_ok : checkLimbsB 32 4294967296 1009 1017 338 0 (spComb 0 case10MRow_338 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_339 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_339_bind : case10MRow_339 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_339_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 339 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_339_ok : checkLimbsB 32 4294967296 1009 1017 339 0 (spComb 0 case10MRow_339 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_340 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_340_bind : case10MRow_340 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_340_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 340 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_340_ok : checkLimbsB 32 4294967296 1009 1017 340 0 (spComb 0 case10MRow_340 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_341 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_341_bind : case10MRow_341 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_341_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 341 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_341_ok : checkLimbsB 32 4294967296 1009 1017 341 0 (spComb 0 case10MRow_341 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_342 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_342_bind : case10MRow_342 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_342_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 342 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_342_ok : checkLimbsB 32 4294967296 1009 1017 342 0 (spComb 0 case10MRow_342 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_343 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_343_bind : case10MRow_343 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_343_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 343 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_343_ok : checkLimbsB 32 4294967296 1009 1017 343 0 (spComb 0 case10MRow_343 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_344 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_344_bind : case10MRow_344 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_344_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 344 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_344_ok : checkLimbsB 32 4294967296 1009 1017 344 0 (spComb 0 case10MRow_344 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_345 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_345_bind : case10MRow_345 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_345_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 345 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_345_ok : checkLimbsB 32 4294967296 1009 1017 345 0 (spComb 0 case10MRow_345 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_346 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_346_bind : case10MRow_346 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_346_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 346 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_346_ok : checkLimbsB 32 4294967296 1009 1017 346 0 (spComb 0 case10MRow_346 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_347 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_347_bind : case10MRow_347 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_347_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 347 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_347_ok : checkLimbsB 32 4294967296 1009 1017 347 0 (spComb 0 case10MRow_347 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_348 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_348_bind : case10MRow_348 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_348_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 348 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_348_ok : checkLimbsB 32 4294967296 1009 1017 348 0 (spComb 0 case10MRow_348 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_349 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_349_bind : case10MRow_349 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_349_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 349 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_349_ok : checkLimbsB 32 4294967296 1009 1017 349 0 (spComb 0 case10MRow_349 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_350 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_350_bind : case10MRow_350 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_350_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 350 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_350_ok : checkLimbsB 32 4294967296 1009 1017 350 0 (spComb 0 case10MRow_350 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_351 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_351_bind : case10MRow_351 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_351_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 351 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_351_ok : checkLimbsB 32 4294967296 1009 1017 351 0 (spComb 0 case10MRow_351 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_352 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_352_bind : case10MRow_352 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_352_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 352 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_352_ok : checkLimbsB 32 4294967296 1009 1017 352 0 (spComb 0 case10MRow_352 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_353 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_353_bind : case10MRow_353 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_353_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 353 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_353_ok : checkLimbsB 32 4294967296 1009 1017 353 0 (spComb 0 case10MRow_353 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_354 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_354_bind : case10MRow_354 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_354_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 354 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_354_ok : checkLimbsB 32 4294967296 1009 1017 354 0 (spComb 0 case10MRow_354 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_355 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_355_bind : case10MRow_355 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_355_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 355 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_355_ok : checkLimbsB 32 4294967296 1009 1017 355 0 (spComb 0 case10MRow_355 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_356 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_356_bind : case10MRow_356 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_356_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 356 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_356_ok : checkLimbsB 32 4294967296 1009 1017 356 0 (spComb 0 case10MRow_356 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_357 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_357_bind : case10MRow_357 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_357_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 357 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_357_ok : checkLimbsB 32 4294967296 1009 1017 357 0 (spComb 0 case10MRow_357 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_358 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_358_bind : case10MRow_358 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_358_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 358 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_358_ok : checkLimbsB 32 4294967296 1009 1017 358 0 (spComb 0 case10MRow_358 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_359 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_359_bind : case10MRow_359 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_359_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 359 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_359_ok : checkLimbsB 32 4294967296 1009 1017 359 0 (spComb 0 case10MRow_359 case10NPacked) = true := case10Product (by decide +kernel)

end Conjectures.Erdos.P931
