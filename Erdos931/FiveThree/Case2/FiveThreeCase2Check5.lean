module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case2.FiveThreeCase2NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case2MRow_290 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_290_bind : case2MRow_290 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_290_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 290 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_290_ok : checkLimbsB 32 4294967296 1009 1050 290 0 (spComb 0 case2MRow_290 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_291 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_291_bind : case2MRow_291 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_291_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 291 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_291_ok : checkLimbsB 32 4294967296 1009 1050 291 0 (spComb 0 case2MRow_291 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_292 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_292_bind : case2MRow_292 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_292_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 292 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_292_ok : checkLimbsB 32 4294967296 1009 1050 292 0 (spComb 0 case2MRow_292 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_293 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_293_bind : case2MRow_293 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_293_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 293 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_293_ok : checkLimbsB 32 4294967296 1009 1050 293 0 (spComb 0 case2MRow_293 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_294 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_294_bind : case2MRow_294 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_294_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 294 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_294_ok : checkLimbsB 32 4294967296 1009 1050 294 0 (spComb 0 case2MRow_294 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_295 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_295_bind : case2MRow_295 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_295_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 295 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_295_ok : checkLimbsB 32 4294967296 1009 1050 295 0 (spComb 0 case2MRow_295 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_296 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_296_bind : case2MRow_296 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_296_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 296 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_296_ok : checkLimbsB 32 4294967296 1009 1050 296 0 (spComb 0 case2MRow_296 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_297 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_297_bind : case2MRow_297 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_297_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 297 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_297_ok : checkLimbsB 32 4294967296 1009 1050 297 0 (spComb 0 case2MRow_297 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_298 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_298_bind : case2MRow_298 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_298_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 298 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_298_ok : checkLimbsB 32 4294967296 1009 1050 298 0 (spComb 0 case2MRow_298 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_299 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_299_bind : case2MRow_299 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_299_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 299 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_299_ok : checkLimbsB 32 4294967296 1009 1050 299 0 (spComb 0 case2MRow_299 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_300 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_300_bind : case2MRow_300 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_300_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 300 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_300_ok : checkLimbsB 32 4294967296 1009 1050 300 0 (spComb 0 case2MRow_300 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_301 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_301_bind : case2MRow_301 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_301_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 301 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_301_ok : checkLimbsB 32 4294967296 1009 1050 301 0 (spComb 0 case2MRow_301 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_302 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_302_bind : case2MRow_302 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_302_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 302 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_302_ok : checkLimbsB 32 4294967296 1009 1050 302 0 (spComb 0 case2MRow_302 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_303 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_303_bind : case2MRow_303 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_303_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 303 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_303_ok : checkLimbsB 32 4294967296 1009 1050 303 0 (spComb 0 case2MRow_303 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_304 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_304_bind : case2MRow_304 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_304_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 304 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_304_ok : checkLimbsB 32 4294967296 1009 1050 304 0 (spComb 0 case2MRow_304 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_305 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_305_bind : case2MRow_305 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_305_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 305 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_305_ok : checkLimbsB 32 4294967296 1009 1050 305 0 (spComb 0 case2MRow_305 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_306 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_306_bind : case2MRow_306 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_306_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 306 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_306_ok : checkLimbsB 32 4294967296 1009 1050 306 0 (spComb 0 case2MRow_306 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_307 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_307_bind : case2MRow_307 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_307_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 307 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_307_ok : checkLimbsB 32 4294967296 1009 1050 307 0 (spComb 0 case2MRow_307 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_308 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_308_bind : case2MRow_308 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_308_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 308 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_308_ok : checkLimbsB 32 4294967296 1009 1050 308 0 (spComb 0 case2MRow_308 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_309 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_309_bind : case2MRow_309 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_309_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 309 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_309_ok : checkLimbsB 32 4294967296 1009 1050 309 0 (spComb 0 case2MRow_309 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_310 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_310_bind : case2MRow_310 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_310_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 310 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_310_ok : checkLimbsB 32 4294967296 1009 1050 310 0 (spComb 0 case2MRow_310 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_311 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_311_bind : case2MRow_311 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_311_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 311 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_311_ok : checkLimbsB 32 4294967296 1009 1050 311 0 (spComb 0 case2MRow_311 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_312 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_312_bind : case2MRow_312 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_312_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 312 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_312_ok : checkLimbsB 32 4294967296 1009 1050 312 0 (spComb 0 case2MRow_312 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_313 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_313_bind : case2MRow_313 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_313_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 313 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_313_ok : checkLimbsB 32 4294967296 1009 1050 313 0 (spComb 0 case2MRow_313 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_314 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_314_bind : case2MRow_314 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_314_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 314 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_314_ok : checkLimbsB 32 4294967296 1009 1050 314 0 (spComb 0 case2MRow_314 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_315 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_315_bind : case2MRow_315 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_315_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 315 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_315_ok : checkLimbsB 32 4294967296 1009 1050 315 0 (spComb 0 case2MRow_315 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_316 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_316_bind : case2MRow_316 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_316_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 316 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_316_ok : checkLimbsB 32 4294967296 1009 1050 316 0 (spComb 0 case2MRow_316 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_317 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_317_bind : case2MRow_317 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_317_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 317 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_317_ok : checkLimbsB 32 4294967296 1009 1050 317 0 (spComb 0 case2MRow_317 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_318 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_318_bind : case2MRow_318 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_318_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 318 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_318_ok : checkLimbsB 32 4294967296 1009 1050 318 0 (spComb 0 case2MRow_318 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_319 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_319_bind : case2MRow_319 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_319_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 319 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_319_ok : checkLimbsB 32 4294967296 1009 1050 319 0 (spComb 0 case2MRow_319 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_320 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_320_bind : case2MRow_320 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_320_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 320 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_320_ok : checkLimbsB 32 4294967296 1009 1050 320 0 (spComb 0 case2MRow_320 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_321 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_321_bind : case2MRow_321 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_321_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 321 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_321_ok : checkLimbsB 32 4294967296 1009 1050 321 0 (spComb 0 case2MRow_321 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_322 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_322_bind : case2MRow_322 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_322_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 322 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_322_ok : checkLimbsB 32 4294967296 1009 1050 322 0 (spComb 0 case2MRow_322 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_323 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_323_bind : case2MRow_323 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_323_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 323 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_323_ok : checkLimbsB 32 4294967296 1009 1050 323 0 (spComb 0 case2MRow_323 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_324 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_324_bind : case2MRow_324 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_324_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 324 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_324_ok : checkLimbsB 32 4294967296 1009 1050 324 0 (spComb 0 case2MRow_324 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_325 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_325_bind : case2MRow_325 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_325_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 325 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_325_ok : checkLimbsB 32 4294967296 1009 1050 325 0 (spComb 0 case2MRow_325 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_326 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_326_bind : case2MRow_326 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_326_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 326 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_326_ok : checkLimbsB 32 4294967296 1009 1050 326 0 (spComb 0 case2MRow_326 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_327 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_327_bind : case2MRow_327 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_327_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 327 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_327_ok : checkLimbsB 32 4294967296 1009 1050 327 0 (spComb 0 case2MRow_327 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_328 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_328_bind : case2MRow_328 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_328_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 328 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_328_ok : checkLimbsB 32 4294967296 1009 1050 328 0 (spComb 0 case2MRow_328 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_329 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_329_bind : case2MRow_329 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_329_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 329 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_329_ok : checkLimbsB 32 4294967296 1009 1050 329 0 (spComb 0 case2MRow_329 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_330 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_330_bind : case2MRow_330 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_330_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 330 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_330_ok : checkLimbsB 32 4294967296 1009 1050 330 0 (spComb 0 case2MRow_330 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_331 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_331_bind : case2MRow_331 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_331_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 331 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_331_ok : checkLimbsB 32 4294967296 1009 1050 331 0 (spComb 0 case2MRow_331 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_332 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_332_bind : case2MRow_332 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_332_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 332 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_332_ok : checkLimbsB 32 4294967296 1009 1050 332 0 (spComb 0 case2MRow_332 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_333 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_333_bind : case2MRow_333 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_333_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 333 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_333_ok : checkLimbsB 32 4294967296 1009 1050 333 0 (spComb 0 case2MRow_333 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_334 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_334_bind : case2MRow_334 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_334_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 334 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_334_ok : checkLimbsB 32 4294967296 1009 1050 334 0 (spComb 0 case2MRow_334 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_335 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_335_bind : case2MRow_335 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_335_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 335 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_335_ok : checkLimbsB 32 4294967296 1009 1050 335 0 (spComb 0 case2MRow_335 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_336 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_336_bind : case2MRow_336 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_336_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 336 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_336_ok : checkLimbsB 32 4294967296 1009 1050 336 0 (spComb 0 case2MRow_336 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_337 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_337_bind : case2MRow_337 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_337_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 337 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_337_ok : checkLimbsB 32 4294967296 1009 1050 337 0 (spComb 0 case2MRow_337 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_338 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_338_bind : case2MRow_338 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_338_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 338 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_338_ok : checkLimbsB 32 4294967296 1009 1050 338 0 (spComb 0 case2MRow_338 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_339 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_339_bind : case2MRow_339 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_339_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 339 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_339_ok : checkLimbsB 32 4294967296 1009 1050 339 0 (spComb 0 case2MRow_339 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_340 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_340_bind : case2MRow_340 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_340_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 340 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_340_ok : checkLimbsB 32 4294967296 1009 1050 340 0 (spComb 0 case2MRow_340 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_341 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_341_bind : case2MRow_341 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_341_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 341 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_341_ok : checkLimbsB 32 4294967296 1009 1050 341 0 (spComb 0 case2MRow_341 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_342 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_342_bind : case2MRow_342 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_342_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 342 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_342_ok : checkLimbsB 32 4294967296 1009 1050 342 0 (spComb 0 case2MRow_342 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_343 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_343_bind : case2MRow_343 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_343_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 343 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_343_ok : checkLimbsB 32 4294967296 1009 1050 343 0 (spComb 0 case2MRow_343 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_344 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_344_bind : case2MRow_344 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_344_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 344 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_344_ok : checkLimbsB 32 4294967296 1009 1050 344 0 (spComb 0 case2MRow_344 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_345 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_345_bind : case2MRow_345 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_345_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 345 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_345_ok : checkLimbsB 32 4294967296 1009 1050 345 0 (spComb 0 case2MRow_345 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_346 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_346_bind : case2MRow_346 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_346_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 346 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_346_ok : checkLimbsB 32 4294967296 1009 1050 346 0 (spComb 0 case2MRow_346 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_347 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_347_bind : case2MRow_347 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_347_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 347 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_347_ok : checkLimbsB 32 4294967296 1009 1050 347 0 (spComb 0 case2MRow_347 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_348 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_348_bind : case2MRow_348 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_348_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 348 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_348_ok : checkLimbsB 32 4294967296 1009 1050 348 0 (spComb 0 case2MRow_348 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_349 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_349_bind : case2MRow_349 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_349_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 349 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_349_ok : checkLimbsB 32 4294967296 1009 1050 349 0 (spComb 0 case2MRow_349 case2NPacked) = true := case2Product (by decide +kernel)

end Conjectures.Erdos.P931
