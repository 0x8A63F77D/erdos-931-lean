module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case8.FiveThreeCase8NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case8MRow_300 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_300_bind : case8MRow_300 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_300_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 300 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_300_ok : checkLimbsB 32 4294967296 1009 1286 300 0 (spComb 0 case8MRow_300 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_301 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_301_bind : case8MRow_301 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_301_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 301 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_301_ok : checkLimbsB 32 4294967296 1009 1286 301 0 (spComb 0 case8MRow_301 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_302 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_302_bind : case8MRow_302 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_302_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 302 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_302_ok : checkLimbsB 32 4294967296 1009 1286 302 0 (spComb 0 case8MRow_302 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_303 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_303_bind : case8MRow_303 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_303_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 303 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_303_ok : checkLimbsB 32 4294967296 1009 1286 303 0 (spComb 0 case8MRow_303 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_304 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_304_bind : case8MRow_304 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_304_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 304 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_304_ok : checkLimbsB 32 4294967296 1009 1286 304 0 (spComb 0 case8MRow_304 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_305 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_305_bind : case8MRow_305 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_305_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 305 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_305_ok : checkLimbsB 32 4294967296 1009 1286 305 0 (spComb 0 case8MRow_305 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_306 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_306_bind : case8MRow_306 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_306_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 306 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_306_ok : checkLimbsB 32 4294967296 1009 1286 306 0 (spComb 0 case8MRow_306 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_307 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_307_bind : case8MRow_307 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_307_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 307 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_307_ok : checkLimbsB 32 4294967296 1009 1286 307 0 (spComb 0 case8MRow_307 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_308 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_308_bind : case8MRow_308 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_308_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 308 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_308_ok : checkLimbsB 32 4294967296 1009 1286 308 0 (spComb 0 case8MRow_308 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_309 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_309_bind : case8MRow_309 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_309_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 309 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_309_ok : checkLimbsB 32 4294967296 1009 1286 309 0 (spComb 0 case8MRow_309 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_310 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_310_bind : case8MRow_310 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_310_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 310 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_310_ok : checkLimbsB 32 4294967296 1009 1286 310 0 (spComb 0 case8MRow_310 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_311 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_311_bind : case8MRow_311 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_311_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 311 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_311_ok : checkLimbsB 32 4294967296 1009 1286 311 0 (spComb 0 case8MRow_311 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_312 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_312_bind : case8MRow_312 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_312_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 312 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_312_ok : checkLimbsB 32 4294967296 1009 1286 312 0 (spComb 0 case8MRow_312 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_313 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_313_bind : case8MRow_313 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_313_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 313 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_313_ok : checkLimbsB 32 4294967296 1009 1286 313 0 (spComb 0 case8MRow_313 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_314 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_314_bind : case8MRow_314 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_314_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 314 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_314_ok : checkLimbsB 32 4294967296 1009 1286 314 0 (spComb 0 case8MRow_314 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_315 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_315_bind : case8MRow_315 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_315_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 315 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_315_ok : checkLimbsB 32 4294967296 1009 1286 315 0 (spComb 0 case8MRow_315 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_316 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_316_bind : case8MRow_316 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_316_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 316 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_316_ok : checkLimbsB 32 4294967296 1009 1286 316 0 (spComb 0 case8MRow_316 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_317 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_317_bind : case8MRow_317 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_317_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 317 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_317_ok : checkLimbsB 32 4294967296 1009 1286 317 0 (spComb 0 case8MRow_317 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_318 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_318_bind : case8MRow_318 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_318_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 318 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_318_ok : checkLimbsB 32 4294967296 1009 1286 318 0 (spComb 0 case8MRow_318 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_319 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_319_bind : case8MRow_319 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_319_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 319 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_319_ok : checkLimbsB 32 4294967296 1009 1286 319 0 (spComb 0 case8MRow_319 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_320 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_320_bind : case8MRow_320 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_320_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 320 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_320_ok : checkLimbsB 32 4294967296 1009 1286 320 0 (spComb 0 case8MRow_320 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_321 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_321_bind : case8MRow_321 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_321_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 321 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_321_ok : checkLimbsB 32 4294967296 1009 1286 321 0 (spComb 0 case8MRow_321 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_322 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_322_bind : case8MRow_322 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_322_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 322 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_322_ok : checkLimbsB 32 4294967296 1009 1286 322 0 (spComb 0 case8MRow_322 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_323 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_323_bind : case8MRow_323 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_323_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 323 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_323_ok : checkLimbsB 32 4294967296 1009 1286 323 0 (spComb 0 case8MRow_323 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_324 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_324_bind : case8MRow_324 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_324_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 324 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_324_ok : checkLimbsB 32 4294967296 1009 1286 324 0 (spComb 0 case8MRow_324 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_325 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_325_bind : case8MRow_325 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_325_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 325 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_325_ok : checkLimbsB 32 4294967296 1009 1286 325 0 (spComb 0 case8MRow_325 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_326 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_326_bind : case8MRow_326 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_326_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 326 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_326_ok : checkLimbsB 32 4294967296 1009 1286 326 0 (spComb 0 case8MRow_326 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_327 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_327_bind : case8MRow_327 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_327_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 327 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_327_ok : checkLimbsB 32 4294967296 1009 1286 327 0 (spComb 0 case8MRow_327 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_328 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_328_bind : case8MRow_328 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_328_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 328 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_328_ok : checkLimbsB 32 4294967296 1009 1286 328 0 (spComb 0 case8MRow_328 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_329 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_329_bind : case8MRow_329 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_329_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 329 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_329_ok : checkLimbsB 32 4294967296 1009 1286 329 0 (spComb 0 case8MRow_329 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_330 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_330_bind : case8MRow_330 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_330_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 330 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_330_ok : checkLimbsB 32 4294967296 1009 1286 330 0 (spComb 0 case8MRow_330 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_331 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_331_bind : case8MRow_331 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_331_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 331 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_331_ok : checkLimbsB 32 4294967296 1009 1286 331 0 (spComb 0 case8MRow_331 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_332 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_332_bind : case8MRow_332 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_332_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 332 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_332_ok : checkLimbsB 32 4294967296 1009 1286 332 0 (spComb 0 case8MRow_332 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_333 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_333_bind : case8MRow_333 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_333_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 333 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_333_ok : checkLimbsB 32 4294967296 1009 1286 333 0 (spComb 0 case8MRow_333 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_334 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_334_bind : case8MRow_334 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_334_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 334 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_334_ok : checkLimbsB 32 4294967296 1009 1286 334 0 (spComb 0 case8MRow_334 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_335 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_335_bind : case8MRow_335 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_335_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 335 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_335_ok : checkLimbsB 32 4294967296 1009 1286 335 0 (spComb 0 case8MRow_335 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_336 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_336_bind : case8MRow_336 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_336_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 336 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_336_ok : checkLimbsB 32 4294967296 1009 1286 336 0 (spComb 0 case8MRow_336 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_337 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_337_bind : case8MRow_337 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_337_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 337 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_337_ok : checkLimbsB 32 4294967296 1009 1286 337 0 (spComb 0 case8MRow_337 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_338 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_338_bind : case8MRow_338 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_338_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 338 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_338_ok : checkLimbsB 32 4294967296 1009 1286 338 0 (spComb 0 case8MRow_338 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_339 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_339_bind : case8MRow_339 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_339_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 339 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_339_ok : checkLimbsB 32 4294967296 1009 1286 339 0 (spComb 0 case8MRow_339 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_340 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_340_bind : case8MRow_340 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_340_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 340 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_340_ok : checkLimbsB 32 4294967296 1009 1286 340 0 (spComb 0 case8MRow_340 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_341 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_341_bind : case8MRow_341 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_341_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 341 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_341_ok : checkLimbsB 32 4294967296 1009 1286 341 0 (spComb 0 case8MRow_341 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_342 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_342_bind : case8MRow_342 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_342_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 342 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_342_ok : checkLimbsB 32 4294967296 1009 1286 342 0 (spComb 0 case8MRow_342 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_343 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_343_bind : case8MRow_343 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_343_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 343 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_343_ok : checkLimbsB 32 4294967296 1009 1286 343 0 (spComb 0 case8MRow_343 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_344 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_344_bind : case8MRow_344 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_344_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 344 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_344_ok : checkLimbsB 32 4294967296 1009 1286 344 0 (spComb 0 case8MRow_344 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_345 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_345_bind : case8MRow_345 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_345_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 345 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_345_ok : checkLimbsB 32 4294967296 1009 1286 345 0 (spComb 0 case8MRow_345 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_346 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_346_bind : case8MRow_346 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_346_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 346 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_346_ok : checkLimbsB 32 4294967296 1009 1286 346 0 (spComb 0 case8MRow_346 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_347 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_347_bind : case8MRow_347 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_347_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 347 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_347_ok : checkLimbsB 32 4294967296 1009 1286 347 0 (spComb 0 case8MRow_347 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_348 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_348_bind : case8MRow_348 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_348_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 348 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_348_ok : checkLimbsB 32 4294967296 1009 1286 348 0 (spComb 0 case8MRow_348 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_349 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_349_bind : case8MRow_349 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_349_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 349 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_349_ok : checkLimbsB 32 4294967296 1009 1286 349 0 (spComb 0 case8MRow_349 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRows_6 : List (List ℕ) := [
  case8MRow_300, case8MRow_301, case8MRow_302, case8MRow_303, case8MRow_304, case8MRow_305, case8MRow_306, case8MRow_307,
  case8MRow_308, case8MRow_309, case8MRow_310, case8MRow_311, case8MRow_312, case8MRow_313, case8MRow_314, case8MRow_315,
  case8MRow_316, case8MRow_317, case8MRow_318, case8MRow_319, case8MRow_320, case8MRow_321, case8MRow_322, case8MRow_323,
  case8MRow_324, case8MRow_325, case8MRow_326, case8MRow_327, case8MRow_328, case8MRow_329, case8MRow_330, case8MRow_331,
  case8MRow_332, case8MRow_333, case8MRow_334, case8MRow_335, case8MRow_336, case8MRow_337, case8MRow_338, case8MRow_339,
  case8MRow_340, case8MRow_341, case8MRow_342, case8MRow_343, case8MRow_344, case8MRow_345, case8MRow_346, case8MRow_347,
  case8MRow_348, case8MRow_349
]
theorem case8MRows_6_len : case8MRows_6.length = 50 := by simp only [case8MRows_6, List.length_cons, List.length_nil]

theorem case8NBound_c6 (i : ℕ) (h1 : 300 ≤ i) (h2 : i < 350) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 325
    (Packed53.rangeSplit 312
      (Packed53.rangeSplit 306
        (Packed53.rangeSplit 303
          (Packed53.rangeSplit 301
            (Packed53.rangeOne case8NBound_300_ok)
            (Packed53.rangeSplit 302
              (Packed53.rangeOne case8NBound_301_ok)
              (Packed53.rangeOne case8NBound_302_ok)))
          (Packed53.rangeSplit 304
            (Packed53.rangeOne case8NBound_303_ok)
            (Packed53.rangeSplit 305
              (Packed53.rangeOne case8NBound_304_ok)
              (Packed53.rangeOne case8NBound_305_ok))))
        (Packed53.rangeSplit 309
          (Packed53.rangeSplit 307
            (Packed53.rangeOne case8NBound_306_ok)
            (Packed53.rangeSplit 308
              (Packed53.rangeOne case8NBound_307_ok)
              (Packed53.rangeOne case8NBound_308_ok)))
          (Packed53.rangeSplit 310
            (Packed53.rangeOne case8NBound_309_ok)
            (Packed53.rangeSplit 311
              (Packed53.rangeOne case8NBound_310_ok)
              (Packed53.rangeOne case8NBound_311_ok)))))
      (Packed53.rangeSplit 318
        (Packed53.rangeSplit 315
          (Packed53.rangeSplit 313
            (Packed53.rangeOne case8NBound_312_ok)
            (Packed53.rangeSplit 314
              (Packed53.rangeOne case8NBound_313_ok)
              (Packed53.rangeOne case8NBound_314_ok)))
          (Packed53.rangeSplit 316
            (Packed53.rangeOne case8NBound_315_ok)
            (Packed53.rangeSplit 317
              (Packed53.rangeOne case8NBound_316_ok)
              (Packed53.rangeOne case8NBound_317_ok))))
        (Packed53.rangeSplit 321
          (Packed53.rangeSplit 319
            (Packed53.rangeOne case8NBound_318_ok)
            (Packed53.rangeSplit 320
              (Packed53.rangeOne case8NBound_319_ok)
              (Packed53.rangeOne case8NBound_320_ok)))
          (Packed53.rangeSplit 323
            (Packed53.rangeSplit 322
              (Packed53.rangeOne case8NBound_321_ok)
              (Packed53.rangeOne case8NBound_322_ok))
            (Packed53.rangeSplit 324
              (Packed53.rangeOne case8NBound_323_ok)
              (Packed53.rangeOne case8NBound_324_ok))))))
    (Packed53.rangeSplit 337
      (Packed53.rangeSplit 331
        (Packed53.rangeSplit 328
          (Packed53.rangeSplit 326
            (Packed53.rangeOne case8NBound_325_ok)
            (Packed53.rangeSplit 327
              (Packed53.rangeOne case8NBound_326_ok)
              (Packed53.rangeOne case8NBound_327_ok)))
          (Packed53.rangeSplit 329
            (Packed53.rangeOne case8NBound_328_ok)
            (Packed53.rangeSplit 330
              (Packed53.rangeOne case8NBound_329_ok)
              (Packed53.rangeOne case8NBound_330_ok))))
        (Packed53.rangeSplit 334
          (Packed53.rangeSplit 332
            (Packed53.rangeOne case8NBound_331_ok)
            (Packed53.rangeSplit 333
              (Packed53.rangeOne case8NBound_332_ok)
              (Packed53.rangeOne case8NBound_333_ok)))
          (Packed53.rangeSplit 335
            (Packed53.rangeOne case8NBound_334_ok)
            (Packed53.rangeSplit 336
              (Packed53.rangeOne case8NBound_335_ok)
              (Packed53.rangeOne case8NBound_336_ok)))))
      (Packed53.rangeSplit 343
        (Packed53.rangeSplit 340
          (Packed53.rangeSplit 338
            (Packed53.rangeOne case8NBound_337_ok)
            (Packed53.rangeSplit 339
              (Packed53.rangeOne case8NBound_338_ok)
              (Packed53.rangeOne case8NBound_339_ok)))
          (Packed53.rangeSplit 341
            (Packed53.rangeOne case8NBound_340_ok)
            (Packed53.rangeSplit 342
              (Packed53.rangeOne case8NBound_341_ok)
              (Packed53.rangeOne case8NBound_342_ok))))
        (Packed53.rangeSplit 346
          (Packed53.rangeSplit 344
            (Packed53.rangeOne case8NBound_343_ok)
            (Packed53.rangeSplit 345
              (Packed53.rangeOne case8NBound_344_ok)
              (Packed53.rangeOne case8NBound_345_ok)))
          (Packed53.rangeSplit 348
            (Packed53.rangeSplit 347
              (Packed53.rangeOne case8NBound_346_ok)
              (Packed53.rangeOne case8NBound_347_ok))
            (Packed53.rangeSplit 349
              (Packed53.rangeOne case8NBound_348_ok)
              (Packed53.rangeOne case8NBound_349_ok)))))))

theorem case8MRow_bind_c6 (i : ℕ) (h1 : 300 ≤ i) (h2 : i < 350) :
    case8MRows_6.getD (i - 300) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 325
    (Packed53.rangeSplit 312
      (Packed53.rangeSplit 306
        (Packed53.rangeSplit 303
          (Packed53.rangeSplit 301
            (Packed53.rangeOne case8MRow_300_bind)
            (Packed53.rangeSplit 302
              (Packed53.rangeOne case8MRow_301_bind)
              (Packed53.rangeOne case8MRow_302_bind)))
          (Packed53.rangeSplit 304
            (Packed53.rangeOne case8MRow_303_bind)
            (Packed53.rangeSplit 305
              (Packed53.rangeOne case8MRow_304_bind)
              (Packed53.rangeOne case8MRow_305_bind))))
        (Packed53.rangeSplit 309
          (Packed53.rangeSplit 307
            (Packed53.rangeOne case8MRow_306_bind)
            (Packed53.rangeSplit 308
              (Packed53.rangeOne case8MRow_307_bind)
              (Packed53.rangeOne case8MRow_308_bind)))
          (Packed53.rangeSplit 310
            (Packed53.rangeOne case8MRow_309_bind)
            (Packed53.rangeSplit 311
              (Packed53.rangeOne case8MRow_310_bind)
              (Packed53.rangeOne case8MRow_311_bind)))))
      (Packed53.rangeSplit 318
        (Packed53.rangeSplit 315
          (Packed53.rangeSplit 313
            (Packed53.rangeOne case8MRow_312_bind)
            (Packed53.rangeSplit 314
              (Packed53.rangeOne case8MRow_313_bind)
              (Packed53.rangeOne case8MRow_314_bind)))
          (Packed53.rangeSplit 316
            (Packed53.rangeOne case8MRow_315_bind)
            (Packed53.rangeSplit 317
              (Packed53.rangeOne case8MRow_316_bind)
              (Packed53.rangeOne case8MRow_317_bind))))
        (Packed53.rangeSplit 321
          (Packed53.rangeSplit 319
            (Packed53.rangeOne case8MRow_318_bind)
            (Packed53.rangeSplit 320
              (Packed53.rangeOne case8MRow_319_bind)
              (Packed53.rangeOne case8MRow_320_bind)))
          (Packed53.rangeSplit 323
            (Packed53.rangeSplit 322
              (Packed53.rangeOne case8MRow_321_bind)
              (Packed53.rangeOne case8MRow_322_bind))
            (Packed53.rangeSplit 324
              (Packed53.rangeOne case8MRow_323_bind)
              (Packed53.rangeOne case8MRow_324_bind))))))
    (Packed53.rangeSplit 337
      (Packed53.rangeSplit 331
        (Packed53.rangeSplit 328
          (Packed53.rangeSplit 326
            (Packed53.rangeOne case8MRow_325_bind)
            (Packed53.rangeSplit 327
              (Packed53.rangeOne case8MRow_326_bind)
              (Packed53.rangeOne case8MRow_327_bind)))
          (Packed53.rangeSplit 329
            (Packed53.rangeOne case8MRow_328_bind)
            (Packed53.rangeSplit 330
              (Packed53.rangeOne case8MRow_329_bind)
              (Packed53.rangeOne case8MRow_330_bind))))
        (Packed53.rangeSplit 334
          (Packed53.rangeSplit 332
            (Packed53.rangeOne case8MRow_331_bind)
            (Packed53.rangeSplit 333
              (Packed53.rangeOne case8MRow_332_bind)
              (Packed53.rangeOne case8MRow_333_bind)))
          (Packed53.rangeSplit 335
            (Packed53.rangeOne case8MRow_334_bind)
            (Packed53.rangeSplit 336
              (Packed53.rangeOne case8MRow_335_bind)
              (Packed53.rangeOne case8MRow_336_bind)))))
      (Packed53.rangeSplit 343
        (Packed53.rangeSplit 340
          (Packed53.rangeSplit 338
            (Packed53.rangeOne case8MRow_337_bind)
            (Packed53.rangeSplit 339
              (Packed53.rangeOne case8MRow_338_bind)
              (Packed53.rangeOne case8MRow_339_bind)))
          (Packed53.rangeSplit 341
            (Packed53.rangeOne case8MRow_340_bind)
            (Packed53.rangeSplit 342
              (Packed53.rangeOne case8MRow_341_bind)
              (Packed53.rangeOne case8MRow_342_bind))))
        (Packed53.rangeSplit 346
          (Packed53.rangeSplit 344
            (Packed53.rangeOne case8MRow_343_bind)
            (Packed53.rangeSplit 345
              (Packed53.rangeOne case8MRow_344_bind)
              (Packed53.rangeOne case8MRow_345_bind)))
          (Packed53.rangeSplit 348
            (Packed53.rangeSplit 347
              (Packed53.rangeOne case8MRow_346_bind)
              (Packed53.rangeOne case8MRow_347_bind))
            (Packed53.rangeSplit 349
              (Packed53.rangeOne case8MRow_348_bind)
              (Packed53.rangeOne case8MRow_349_bind)))))))

theorem case8Row_ok_c6 (i : ℕ) (h1 : 300 ≤ i) (h2 : i < 350) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MRows_6.getD (i - 300) []) case8NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 325
    (Packed53.rangeSplit 312
      (Packed53.rangeSplit 306
        (Packed53.rangeSplit 303
          (Packed53.rangeSplit 301
            (Packed53.rangeOne case8Row_300_ok)
            (Packed53.rangeSplit 302
              (Packed53.rangeOne case8Row_301_ok)
              (Packed53.rangeOne case8Row_302_ok)))
          (Packed53.rangeSplit 304
            (Packed53.rangeOne case8Row_303_ok)
            (Packed53.rangeSplit 305
              (Packed53.rangeOne case8Row_304_ok)
              (Packed53.rangeOne case8Row_305_ok))))
        (Packed53.rangeSplit 309
          (Packed53.rangeSplit 307
            (Packed53.rangeOne case8Row_306_ok)
            (Packed53.rangeSplit 308
              (Packed53.rangeOne case8Row_307_ok)
              (Packed53.rangeOne case8Row_308_ok)))
          (Packed53.rangeSplit 310
            (Packed53.rangeOne case8Row_309_ok)
            (Packed53.rangeSplit 311
              (Packed53.rangeOne case8Row_310_ok)
              (Packed53.rangeOne case8Row_311_ok)))))
      (Packed53.rangeSplit 318
        (Packed53.rangeSplit 315
          (Packed53.rangeSplit 313
            (Packed53.rangeOne case8Row_312_ok)
            (Packed53.rangeSplit 314
              (Packed53.rangeOne case8Row_313_ok)
              (Packed53.rangeOne case8Row_314_ok)))
          (Packed53.rangeSplit 316
            (Packed53.rangeOne case8Row_315_ok)
            (Packed53.rangeSplit 317
              (Packed53.rangeOne case8Row_316_ok)
              (Packed53.rangeOne case8Row_317_ok))))
        (Packed53.rangeSplit 321
          (Packed53.rangeSplit 319
            (Packed53.rangeOne case8Row_318_ok)
            (Packed53.rangeSplit 320
              (Packed53.rangeOne case8Row_319_ok)
              (Packed53.rangeOne case8Row_320_ok)))
          (Packed53.rangeSplit 323
            (Packed53.rangeSplit 322
              (Packed53.rangeOne case8Row_321_ok)
              (Packed53.rangeOne case8Row_322_ok))
            (Packed53.rangeSplit 324
              (Packed53.rangeOne case8Row_323_ok)
              (Packed53.rangeOne case8Row_324_ok))))))
    (Packed53.rangeSplit 337
      (Packed53.rangeSplit 331
        (Packed53.rangeSplit 328
          (Packed53.rangeSplit 326
            (Packed53.rangeOne case8Row_325_ok)
            (Packed53.rangeSplit 327
              (Packed53.rangeOne case8Row_326_ok)
              (Packed53.rangeOne case8Row_327_ok)))
          (Packed53.rangeSplit 329
            (Packed53.rangeOne case8Row_328_ok)
            (Packed53.rangeSplit 330
              (Packed53.rangeOne case8Row_329_ok)
              (Packed53.rangeOne case8Row_330_ok))))
        (Packed53.rangeSplit 334
          (Packed53.rangeSplit 332
            (Packed53.rangeOne case8Row_331_ok)
            (Packed53.rangeSplit 333
              (Packed53.rangeOne case8Row_332_ok)
              (Packed53.rangeOne case8Row_333_ok)))
          (Packed53.rangeSplit 335
            (Packed53.rangeOne case8Row_334_ok)
            (Packed53.rangeSplit 336
              (Packed53.rangeOne case8Row_335_ok)
              (Packed53.rangeOne case8Row_336_ok)))))
      (Packed53.rangeSplit 343
        (Packed53.rangeSplit 340
          (Packed53.rangeSplit 338
            (Packed53.rangeOne case8Row_337_ok)
            (Packed53.rangeSplit 339
              (Packed53.rangeOne case8Row_338_ok)
              (Packed53.rangeOne case8Row_339_ok)))
          (Packed53.rangeSplit 341
            (Packed53.rangeOne case8Row_340_ok)
            (Packed53.rangeSplit 342
              (Packed53.rangeOne case8Row_341_ok)
              (Packed53.rangeOne case8Row_342_ok))))
        (Packed53.rangeSplit 346
          (Packed53.rangeSplit 344
            (Packed53.rangeOne case8Row_343_ok)
            (Packed53.rangeSplit 345
              (Packed53.rangeOne case8Row_344_ok)
              (Packed53.rangeOne case8Row_345_ok)))
          (Packed53.rangeSplit 348
            (Packed53.rangeSplit 347
              (Packed53.rangeOne case8Row_346_ok)
              (Packed53.rangeOne case8Row_347_ok))
            (Packed53.rangeSplit 349
              (Packed53.rangeOne case8Row_348_ok)
              (Packed53.rangeOne case8Row_349_ok)))))))

end Conjectures.Erdos.P931
