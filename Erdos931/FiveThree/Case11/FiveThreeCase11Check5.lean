module
public import Erdos931.FiveThree.Case11.FiveThreeCase11Data

@[expose] public section

namespace Conjectures.Erdos.P931
open Packed53.Width30

def case11MRow_290 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_290_bind : case11MRow_290 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_290_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 290 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_290_ok : checkLimbsB 30 1073741824 1009 343 290 0 (spComb 0 case11MRow_290 case11NPacked) = true := case11Product (cached tabU16 tabV0 tabS6 (by decide +kernel))

def case11MRow_291 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_291_bind : case11MRow_291 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_291_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 291 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_291_ok : checkLimbsB 30 1073741824 1009 343 291 0 (spComb 0 case11MRow_291 case11NPacked) = true := case11Product (cached tabU16 tabV0 tabS0 (by decide +kernel))

def case11MRow_292 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_292_bind : case11MRow_292 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_292_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 292 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_292_ok : checkLimbsB 30 1073741824 1009 343 292 0 (spComb 0 case11MRow_292 case11NPacked) = true := case11Product (cached tabU16 tabV0 tabS83 (by decide +kernel))

def case11MRow_293 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_293_bind : case11MRow_293 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_293_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 293 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_293_ok : checkLimbsB 30 1073741824 1009 343 293 0 (spComb 0 case11MRow_293 case11NPacked) = true := case11Product (cached tabU16 tabV0 tabS84 (by decide +kernel))

def case11MRow_294 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_294_bind : case11MRow_294 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_294_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 294 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_294_ok : checkLimbsB 30 1073741824 1009 343 294 0 (spComb 0 case11MRow_294 case11NPacked) = true := case11Product (cached tabU16 tabV1 tabS3 (by decide +kernel))

def case11MRow_295 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_295_bind : case11MRow_295 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_295_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 295 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_295_ok : checkLimbsB 30 1073741824 1009 343 295 0 (spComb 0 case11MRow_295 case11NPacked) = true := case11Product (cached tabU16 tabV1 tabS4 (by decide +kernel))

def case11MRow_296 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_296_bind : case11MRow_296 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_296_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 296 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_296_ok : checkLimbsB 30 1073741824 1009 343 296 0 (spComb 0 case11MRow_296 case11NPacked) = true := case11Product (cached tabU16 tabV1 tabS83 (by decide +kernel))

def case11MRow_297 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_297_bind : case11MRow_297 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_297_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 297 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_297_ok : checkLimbsB 30 1073741824 1009 343 297 0 (spComb 0 case11MRow_297 case11NPacked) = true := case11Product (cached tabU16 tabV1 tabS84 (by decide +kernel))

def case11MRow_298 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_298_bind : case11MRow_298 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_298_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 298 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_298_ok : checkLimbsB 30 1073741824 1009 343 298 0 (spComb 0 case11MRow_298 case11NPacked) = true := case11Product (cached tabU16 tabV1 tabS85 (by decide +kernel))

def case11MRow_299 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_299_bind : case11MRow_299 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_299_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 299 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_299_ok : checkLimbsB 30 1073741824 1009 343 299 0 (spComb 0 case11MRow_299 case11NPacked) = true := case11Product (cached tabU16 tabV2 tabS83 (by decide +kernel))

def case11MRow_300 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_300_bind : case11MRow_300 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_300_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 300 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_300_ok : checkLimbsB 30 1073741824 1009 343 300 0 (spComb 0 case11MRow_300 case11NPacked) = true := case11Product (cached tabU16 tabV2 tabS84 (by decide +kernel))

def case11MRow_301 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_301_bind : case11MRow_301 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_301_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 301 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_301_ok : checkLimbsB 30 1073741824 1009 343 301 0 (spComb 0 case11MRow_301 case11NPacked) = true := case11Product (cached tabU16 tabV2 tabS85 (by decide +kernel))

def case11MRow_302 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_302_bind : case11MRow_302 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_302_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 302 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_302_ok : checkLimbsB 30 1073741824 1009 343 302 0 (spComb 0 case11MRow_302 case11NPacked) = true := case11Product (cached tabU16 tabV2 tabS86 (by decide +kernel))

def case11MRow_303 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_303_bind : case11MRow_303 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_303_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 303 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_303_ok : checkLimbsB 30 1073741824 1009 343 303 0 (spComb 0 case11MRow_303 case11NPacked) = true := case11Product (cached tabU16 tabV2 tabS90 (by decide +kernel))

def case11MRow_304 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_304_bind : case11MRow_304 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_304_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 304 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_304_ok : checkLimbsB 30 1073741824 1009 343 304 0 (spComb 0 case11MRow_304 case11NPacked) = true := case11Product (cached tabU16 tabV3 tabS83 (by decide +kernel))

def case11MRow_305 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_305_bind : case11MRow_305 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_305_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 305 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_305_ok : checkLimbsB 30 1073741824 1009 343 305 0 (spComb 0 case11MRow_305 case11NPacked) = true := case11Product (cached tabU16 tabV3 tabS84 (by decide +kernel))

def case11MRow_306 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_306_bind : case11MRow_306 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_306_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 306 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_306_ok : checkLimbsB 30 1073741824 1009 343 306 0 (spComb 0 case11MRow_306 case11NPacked) = true := case11Product (cached tabU16 tabV3 tabS85 (by decide +kernel))

def case11MRow_307 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_307_bind : case11MRow_307 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_307_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 307 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_307_ok : checkLimbsB 30 1073741824 1009 343 307 0 (spComb 0 case11MRow_307 case11NPacked) = true := case11Product (cached tabU16 tabV3 tabS86 (by decide +kernel))

def case11MRow_308 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_308_bind : case11MRow_308 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_308_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 308 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_308_ok : checkLimbsB 30 1073741824 1009 343 308 0 (spComb 0 case11MRow_308 case11NPacked) = true := case11Product (cached tabU16 tabV3 tabS87 (by decide +kernel))

def case11MRow_309 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_309_bind : case11MRow_309 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_309_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 309 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_309_ok : checkLimbsB 30 1073741824 1009 343 309 0 (spComb 0 case11MRow_309 case11NPacked) = true := case11Product (cached tabU16 tabV3 tabS90 (by decide +kernel))

def case11MRow_310 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_310_bind : case11MRow_310 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_310_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 310 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_310_ok : checkLimbsB 30 1073741824 1009 343 310 0 (spComb 0 case11MRow_310 case11NPacked) = true := case11Product (cached tabU16 tabV3 tabS91 (by decide +kernel))

def case11MRow_311 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_311_bind : case11MRow_311 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_311_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 311 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_311_ok : checkLimbsB 30 1073741824 1009 343 311 0 (spComb 0 case11MRow_311 case11NPacked) = true := case11Product (cached tabU16 tabV3 tabS92 (by decide +kernel))

def case11MRow_312 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_312_bind : case11MRow_312 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_312_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 312 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_312_ok : checkLimbsB 30 1073741824 1009 343 312 0 (spComb 0 case11MRow_312 case11NPacked) = true := case11Product (cached tabU16 tabV3 tabS94 (by decide +kernel))

def case11MRow_313 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_313_bind : case11MRow_313 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_313_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 313 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_313_ok : checkLimbsB 30 1073741824 1009 343 313 0 (spComb 0 case11MRow_313 case11NPacked) = true := case11Product (cached tabU17 tabV0 tabS3 (by decide +kernel))

def case11MRow_314 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_314_bind : case11MRow_314 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_314_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 314 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_314_ok : checkLimbsB 30 1073741824 1009 343 314 0 (spComb 0 case11MRow_314 case11NPacked) = true := case11Product (cached tabU17 tabV0 tabS4 (by decide +kernel))

def case11MRow_315 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_315_bind : case11MRow_315 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_315_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 315 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_315_ok : checkLimbsB 30 1073741824 1009 343 315 0 (spComb 0 case11MRow_315 case11NPacked) = true := case11Product (cached tabU17 tabV0 tabS5 (by decide +kernel))

def case11MRow_316 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_316_bind : case11MRow_316 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_316_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 316 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_316_ok : checkLimbsB 30 1073741824 1009 343 316 0 (spComb 0 case11MRow_316 case11NPacked) = true := case11Product (cached tabU17 tabV0 tabS83 (by decide +kernel))

def case11MRow_317 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_317_bind : case11MRow_317 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_317_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 317 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_317_ok : checkLimbsB 30 1073741824 1009 343 317 0 (spComb 0 case11MRow_317 case11NPacked) = true := case11Product (cached tabU17 tabV1 tabS3 (by decide +kernel))

def case11MRow_318 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_318_bind : case11MRow_318 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_318_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 318 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_318_ok : checkLimbsB 30 1073741824 1009 343 318 0 (spComb 0 case11MRow_318 case11NPacked) = true := case11Product (cached tabU17 tabV1 tabS83 (by decide +kernel))

def case11MRow_319 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_319_bind : case11MRow_319 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_319_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 319 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_319_ok : checkLimbsB 30 1073741824 1009 343 319 0 (spComb 0 case11MRow_319 case11NPacked) = true := case11Product (cached tabU17 tabV1 tabS84 (by decide +kernel))

def case11MRow_320 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_320_bind : case11MRow_320 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_320_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 320 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_320_ok : checkLimbsB 30 1073741824 1009 343 320 0 (spComb 0 case11MRow_320 case11NPacked) = true := case11Product (cached tabU17 tabV2 tabS83 (by decide +kernel))

def case11MRow_321 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_321_bind : case11MRow_321 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_321_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 321 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_321_ok : checkLimbsB 30 1073741824 1009 343 321 0 (spComb 0 case11MRow_321 case11NPacked) = true := case11Product (cached tabU17 tabV2 tabS84 (by decide +kernel))

def case11MRow_322 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_322_bind : case11MRow_322 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_322_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 322 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_322_ok : checkLimbsB 30 1073741824 1009 343 322 0 (spComb 0 case11MRow_322 case11NPacked) = true := case11Product (cached tabU17 tabV2 tabS85 (by decide +kernel))

def case11MRow_323 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_323_bind : case11MRow_323 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_323_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 323 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_323_ok : checkLimbsB 30 1073741824 1009 343 323 0 (spComb 0 case11MRow_323 case11NPacked) = true := case11Product (cached tabU17 tabV3 tabS83 (by decide +kernel))

def case11MRow_324 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_324_bind : case11MRow_324 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_324_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 324 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_324_ok : checkLimbsB 30 1073741824 1009 343 324 0 (spComb 0 case11MRow_324 case11NPacked) = true := case11Product (cached tabU17 tabV3 tabS84 (by decide +kernel))

def case11MRow_325 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_325_bind : case11MRow_325 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_325_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 325 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_325_ok : checkLimbsB 30 1073741824 1009 343 325 0 (spComb 0 case11MRow_325 case11NPacked) = true := case11Product (cached tabU17 tabV3 tabS85 (by decide +kernel))

def case11MRow_326 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_326_bind : case11MRow_326 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_326_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 326 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_326_ok : checkLimbsB 30 1073741824 1009 343 326 0 (spComb 0 case11MRow_326 case11NPacked) = true := case11Product (cached tabU17 tabV3 tabS86 (by decide +kernel))

def case11MRow_327 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_327_bind : case11MRow_327 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_327_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 327 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_327_ok : checkLimbsB 30 1073741824 1009 343 327 0 (spComb 0 case11MRow_327 case11NPacked) = true := case11Product (cached tabU17 tabV3 tabS90 (by decide +kernel))

def case11MRow_328 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_328_bind : case11MRow_328 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_328_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 328 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_328_ok : checkLimbsB 30 1073741824 1009 343 328 0 (spComb 0 case11MRow_328 case11NPacked) = true := case11Product (cached tabU17 tabV3 tabS91 (by decide +kernel))

def case11MRow_329 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_329_bind : case11MRow_329 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_329_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 329 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_329_ok : checkLimbsB 30 1073741824 1009 343 329 0 (spComb 0 case11MRow_329 case11NPacked) = true := case11Product (cached tabU18 tabV0 tabS3 (by decide +kernel))

def case11MRow_330 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_330_bind : case11MRow_330 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_330_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 330 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_330_ok : checkLimbsB 30 1073741824 1009 343 330 0 (spComb 0 case11MRow_330 case11NPacked) = true := case11Product (cached tabU18 tabV0 tabS4 (by decide +kernel))

def case11MRow_331 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_331_bind : case11MRow_331 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_331_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 331 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_331_ok : checkLimbsB 30 1073741824 1009 343 331 0 (spComb 0 case11MRow_331 case11NPacked) = true := case11Product (cached tabU18 tabV1 tabS83 (by decide +kernel))

def case11MRow_332 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_332_bind : case11MRow_332 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_332_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 332 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_332_ok : checkLimbsB 30 1073741824 1009 343 332 0 (spComb 0 case11MRow_332 case11NPacked) = true := case11Product (cached tabU18 tabV2 tabS83 (by decide +kernel))

def case11MRow_333 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_333_bind : case11MRow_333 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_333_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 333 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_333_ok : checkLimbsB 30 1073741824 1009 343 333 0 (spComb 0 case11MRow_333 case11NPacked) = true := case11Product (cached tabU18 tabV2 tabS84 (by decide +kernel))

def case11MRow_334 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_334_bind : case11MRow_334 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_334_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 334 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_334_ok : checkLimbsB 30 1073741824 1009 343 334 0 (spComb 0 case11MRow_334 case11NPacked) = true := case11Product (cached tabU18 tabV3 tabS83 (by decide +kernel))

def case11MRow_335 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_335_bind : case11MRow_335 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_335_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 335 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_335_ok : checkLimbsB 30 1073741824 1009 343 335 0 (spComb 0 case11MRow_335 case11NPacked) = true := case11Product (cached tabU18 tabV3 tabS84 (by decide +kernel))

def case11MRow_336 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_336_bind : case11MRow_336 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_336_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 336 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_336_ok : checkLimbsB 30 1073741824 1009 343 336 0 (spComb 0 case11MRow_336 case11NPacked) = true := case11Product (cached tabU18 tabV3 tabS85 (by decide +kernel))

def case11MRow_337 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_337_bind : case11MRow_337 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_337_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 337 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_337_ok : checkLimbsB 30 1073741824 1009 343 337 0 (spComb 0 case11MRow_337 case11NPacked) = true := case11Product (cached tabU18 tabV3 tabS90 (by decide +kernel))

def case11MRow_338 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_338_bind : case11MRow_338 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_338_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 338 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_338_ok : checkLimbsB 30 1073741824 1009 343 338 0 (spComb 0 case11MRow_338 case11NPacked) = true := case11Product (cached tabU19 tabV0 tabS3 (by decide +kernel))

def case11MRow_339 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_339_bind : case11MRow_339 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_339_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 339 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_339_ok : checkLimbsB 30 1073741824 1009 343 339 0 (spComb 0 case11MRow_339 case11NPacked) = true := case11Product (cached tabU19 tabV2 tabS83 (by decide +kernel))

def case11MRow_340 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_340_bind : case11MRow_340 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_340_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 340 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_340_ok : checkLimbsB 30 1073741824 1009 343 340 0 (spComb 0 case11MRow_340 case11NPacked) = true := case11Product (cached tabU19 tabV3 tabS83 (by decide +kernel))

def case11MRow_341 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_341_bind : case11MRow_341 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_341_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 341 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_341_ok : checkLimbsB 30 1073741824 1009 343 341 0 (spComb 0 case11MRow_341 case11NPacked) = true := case11Product (cached tabU19 tabV3 tabS84 (by decide +kernel))

def case11MRow_342 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_342_bind : case11MRow_342 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_342_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 342 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_342_ok : checkLimbsB 30 1073741824 1009 343 342 0 (spComb 0 case11MRow_342 case11NPacked) = true := case11Product (cached tabU20 tabV3 tabS83 (by decide +kernel))

end Conjectures.Erdos.P931
