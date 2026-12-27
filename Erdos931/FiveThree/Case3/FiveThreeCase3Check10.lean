module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_399 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 399 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_399_bind : case3MRow_399 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 399 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_399_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 399 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_399_ok : checkLimbsB 32 4294967296 1009 1649 399 0 (spComb 0 case3MRow_399 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_400 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 400 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_400_bind : case3MRow_400 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 400 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_400_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 400 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_400_ok : checkLimbsB 32 4294967296 1009 1649 400 0 (spComb 0 case3MRow_400 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_401 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 401 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_401_bind : case3MRow_401 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 401 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_401_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 401 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_401_ok : checkLimbsB 32 4294967296 1009 1649 401 0 (spComb 0 case3MRow_401 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_402 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 402 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_402_bind : case3MRow_402 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 402 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_402_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 402 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_402_ok : checkLimbsB 32 4294967296 1009 1649 402 0 (spComb 0 case3MRow_402 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_403 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 403 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_403_bind : case3MRow_403 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 403 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_403_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 403 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_403_ok : checkLimbsB 32 4294967296 1009 1649 403 0 (spComb 0 case3MRow_403 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_404 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 404 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_404_bind : case3MRow_404 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 404 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_404_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 404 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_404_ok : checkLimbsB 32 4294967296 1009 1649 404 0 (spComb 0 case3MRow_404 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_405 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 405 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_405_bind : case3MRow_405 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 405 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_405_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 405 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_405_ok : checkLimbsB 32 4294967296 1009 1649 405 0 (spComb 0 case3MRow_405 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_406 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 406 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_406_bind : case3MRow_406 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 406 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_406_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 406 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_406_ok : checkLimbsB 32 4294967296 1009 1649 406 0 (spComb 0 case3MRow_406 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_407 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 407 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_407_bind : case3MRow_407 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 407 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_407_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 407 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_407_ok : checkLimbsB 32 4294967296 1009 1649 407 0 (spComb 0 case3MRow_407 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_408 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 408 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_408_bind : case3MRow_408 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 408 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_408_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 408 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_408_ok : checkLimbsB 32 4294967296 1009 1649 408 0 (spComb 0 case3MRow_408 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_409 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 409 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_409_bind : case3MRow_409 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 409 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_409_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 409 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_409_ok : checkLimbsB 32 4294967296 1009 1649 409 0 (spComb 0 case3MRow_409 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_410 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 410 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_410_bind : case3MRow_410 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 410 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_410_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 410 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_410_ok : checkLimbsB 32 4294967296 1009 1649 410 0 (spComb 0 case3MRow_410 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_411 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 411 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_411_bind : case3MRow_411 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 411 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_411_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 411 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_411_ok : checkLimbsB 32 4294967296 1009 1649 411 0 (spComb 0 case3MRow_411 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_412 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 412 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_412_bind : case3MRow_412 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 412 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_412_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 412 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_412_ok : checkLimbsB 32 4294967296 1009 1649 412 0 (spComb 0 case3MRow_412 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_413 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 413 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_413_bind : case3MRow_413 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 413 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_413_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 413 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_413_ok : checkLimbsB 32 4294967296 1009 1649 413 0 (spComb 0 case3MRow_413 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_414 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 414 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_414_bind : case3MRow_414 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 414 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_414_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 414 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_414_ok : checkLimbsB 32 4294967296 1009 1649 414 0 (spComb 0 case3MRow_414 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_415 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 415 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_415_bind : case3MRow_415 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 415 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_415_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 415 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_415_ok : checkLimbsB 32 4294967296 1009 1649 415 0 (spComb 0 case3MRow_415 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_416 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 416 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_416_bind : case3MRow_416 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 416 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_416_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 416 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_416_ok : checkLimbsB 32 4294967296 1009 1649 416 0 (spComb 0 case3MRow_416 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_417 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 417 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_417_bind : case3MRow_417 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 417 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_417_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 417 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_417_ok : checkLimbsB 32 4294967296 1009 1649 417 0 (spComb 0 case3MRow_417 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_418 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 418 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_418_bind : case3MRow_418 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 418 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_418_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 418 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_418_ok : checkLimbsB 32 4294967296 1009 1649 418 0 (spComb 0 case3MRow_418 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_10 : List (List ℕ) := [
  case3MRow_399, case3MRow_400, case3MRow_401, case3MRow_402, case3MRow_403, case3MRow_404, case3MRow_405, case3MRow_406,
  case3MRow_407, case3MRow_408, case3MRow_409, case3MRow_410, case3MRow_411, case3MRow_412, case3MRow_413, case3MRow_414,
  case3MRow_415, case3MRow_416, case3MRow_417, case3MRow_418
]
theorem case3MRows_10_len : case3MRows_10.length = 20 := by simp only [case3MRows_10, List.length_cons, List.length_nil]

theorem case3NBound_c10 (i : ℕ) (h1 : 399 ≤ i) (h2 : i < 419) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 409
    (Packed53.rangeSplit 404
      (Packed53.rangeSplit 401
        (Packed53.rangeSplit 400
          (Packed53.rangeOne case3NBound_399_ok)
          (Packed53.rangeOne case3NBound_400_ok))
        (Packed53.rangeSplit 402
          (Packed53.rangeOne case3NBound_401_ok)
          (Packed53.rangeSplit 403
            (Packed53.rangeOne case3NBound_402_ok)
            (Packed53.rangeOne case3NBound_403_ok))))
      (Packed53.rangeSplit 406
        (Packed53.rangeSplit 405
          (Packed53.rangeOne case3NBound_404_ok)
          (Packed53.rangeOne case3NBound_405_ok))
        (Packed53.rangeSplit 407
          (Packed53.rangeOne case3NBound_406_ok)
          (Packed53.rangeSplit 408
            (Packed53.rangeOne case3NBound_407_ok)
            (Packed53.rangeOne case3NBound_408_ok)))))
    (Packed53.rangeSplit 414
      (Packed53.rangeSplit 411
        (Packed53.rangeSplit 410
          (Packed53.rangeOne case3NBound_409_ok)
          (Packed53.rangeOne case3NBound_410_ok))
        (Packed53.rangeSplit 412
          (Packed53.rangeOne case3NBound_411_ok)
          (Packed53.rangeSplit 413
            (Packed53.rangeOne case3NBound_412_ok)
            (Packed53.rangeOne case3NBound_413_ok))))
      (Packed53.rangeSplit 416
        (Packed53.rangeSplit 415
          (Packed53.rangeOne case3NBound_414_ok)
          (Packed53.rangeOne case3NBound_415_ok))
        (Packed53.rangeSplit 417
          (Packed53.rangeOne case3NBound_416_ok)
          (Packed53.rangeSplit 418
            (Packed53.rangeOne case3NBound_417_ok)
            (Packed53.rangeOne case3NBound_418_ok))))))

theorem case3MRow_bind_c10 (i : ℕ) (h1 : 399 ≤ i) (h2 : i < 419) :
    case3MRows_10.getD (i - 399) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 409
    (Packed53.rangeSplit 404
      (Packed53.rangeSplit 401
        (Packed53.rangeSplit 400
          (Packed53.rangeOne case3MRow_399_bind)
          (Packed53.rangeOne case3MRow_400_bind))
        (Packed53.rangeSplit 402
          (Packed53.rangeOne case3MRow_401_bind)
          (Packed53.rangeSplit 403
            (Packed53.rangeOne case3MRow_402_bind)
            (Packed53.rangeOne case3MRow_403_bind))))
      (Packed53.rangeSplit 406
        (Packed53.rangeSplit 405
          (Packed53.rangeOne case3MRow_404_bind)
          (Packed53.rangeOne case3MRow_405_bind))
        (Packed53.rangeSplit 407
          (Packed53.rangeOne case3MRow_406_bind)
          (Packed53.rangeSplit 408
            (Packed53.rangeOne case3MRow_407_bind)
            (Packed53.rangeOne case3MRow_408_bind)))))
    (Packed53.rangeSplit 414
      (Packed53.rangeSplit 411
        (Packed53.rangeSplit 410
          (Packed53.rangeOne case3MRow_409_bind)
          (Packed53.rangeOne case3MRow_410_bind))
        (Packed53.rangeSplit 412
          (Packed53.rangeOne case3MRow_411_bind)
          (Packed53.rangeSplit 413
            (Packed53.rangeOne case3MRow_412_bind)
            (Packed53.rangeOne case3MRow_413_bind))))
      (Packed53.rangeSplit 416
        (Packed53.rangeSplit 415
          (Packed53.rangeOne case3MRow_414_bind)
          (Packed53.rangeOne case3MRow_415_bind))
        (Packed53.rangeSplit 417
          (Packed53.rangeOne case3MRow_416_bind)
          (Packed53.rangeSplit 418
            (Packed53.rangeOne case3MRow_417_bind)
            (Packed53.rangeOne case3MRow_418_bind))))))

theorem case3Row_ok_c10 (i : ℕ) (h1 : 399 ≤ i) (h2 : i < 419) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_10.getD (i - 399) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 409
    (Packed53.rangeSplit 404
      (Packed53.rangeSplit 401
        (Packed53.rangeSplit 400
          (Packed53.rangeOne case3Row_399_ok)
          (Packed53.rangeOne case3Row_400_ok))
        (Packed53.rangeSplit 402
          (Packed53.rangeOne case3Row_401_ok)
          (Packed53.rangeSplit 403
            (Packed53.rangeOne case3Row_402_ok)
            (Packed53.rangeOne case3Row_403_ok))))
      (Packed53.rangeSplit 406
        (Packed53.rangeSplit 405
          (Packed53.rangeOne case3Row_404_ok)
          (Packed53.rangeOne case3Row_405_ok))
        (Packed53.rangeSplit 407
          (Packed53.rangeOne case3Row_406_ok)
          (Packed53.rangeSplit 408
            (Packed53.rangeOne case3Row_407_ok)
            (Packed53.rangeOne case3Row_408_ok)))))
    (Packed53.rangeSplit 414
      (Packed53.rangeSplit 411
        (Packed53.rangeSplit 410
          (Packed53.rangeOne case3Row_409_ok)
          (Packed53.rangeOne case3Row_410_ok))
        (Packed53.rangeSplit 412
          (Packed53.rangeOne case3Row_411_ok)
          (Packed53.rangeSplit 413
            (Packed53.rangeOne case3Row_412_ok)
            (Packed53.rangeOne case3Row_413_ok))))
      (Packed53.rangeSplit 416
        (Packed53.rangeSplit 415
          (Packed53.rangeOne case3Row_414_ok)
          (Packed53.rangeOne case3Row_415_ok))
        (Packed53.rangeSplit 417
          (Packed53.rangeOne case3Row_416_ok)
          (Packed53.rangeSplit 418
            (Packed53.rangeOne case3Row_417_ok)
            (Packed53.rangeOne case3Row_418_ok))))))

end Conjectures.Erdos.P931
