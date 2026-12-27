module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_1392 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1392 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1392_bind : case6MRow_1392 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1392 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1392_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1392 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1392_ok : checkLimbsB 32 4294967296 1009 1601 1392 0 (spComb 0 case6MRow_1392 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1393 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1393 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1393_bind : case6MRow_1393 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1393 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1393_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1393 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1393_ok : checkLimbsB 32 4294967296 1009 1601 1393 0 (spComb 0 case6MRow_1393 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1394 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1394 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1394_bind : case6MRow_1394 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1394 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1394_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1394 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1394_ok : checkLimbsB 32 4294967296 1009 1601 1394 0 (spComb 0 case6MRow_1394 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1395 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1395 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1395_bind : case6MRow_1395 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1395 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1395_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1395 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1395_ok : checkLimbsB 32 4294967296 1009 1601 1395 0 (spComb 0 case6MRow_1395 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1396 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1396 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1396_bind : case6MRow_1396 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1396 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1396_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1396 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1396_ok : checkLimbsB 32 4294967296 1009 1601 1396 0 (spComb 0 case6MRow_1396 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1397 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1397 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1397_bind : case6MRow_1397 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1397 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1397_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1397 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1397_ok : checkLimbsB 32 4294967296 1009 1601 1397 0 (spComb 0 case6MRow_1397 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1398 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1398 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1398_bind : case6MRow_1398 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1398 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1398_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1398 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1398_ok : checkLimbsB 32 4294967296 1009 1601 1398 0 (spComb 0 case6MRow_1398 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1399 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1399 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1399_bind : case6MRow_1399 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1399 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1399_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1399 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1399_ok : checkLimbsB 32 4294967296 1009 1601 1399 0 (spComb 0 case6MRow_1399 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1400 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1400 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1400_bind : case6MRow_1400 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1400 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1400_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1400 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1400_ok : checkLimbsB 32 4294967296 1009 1601 1400 0 (spComb 0 case6MRow_1400 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1401 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1401 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1401_bind : case6MRow_1401 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1401 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1401_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1401 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1401_ok : checkLimbsB 32 4294967296 1009 1601 1401 0 (spComb 0 case6MRow_1401 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1402 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1402 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1402_bind : case6MRow_1402 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1402 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1402_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1402 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1402_ok : checkLimbsB 32 4294967296 1009 1601 1402 0 (spComb 0 case6MRow_1402 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1403 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1403 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1403_bind : case6MRow_1403 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1403 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1403_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1403 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1403_ok : checkLimbsB 32 4294967296 1009 1601 1403 0 (spComb 0 case6MRow_1403 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1404 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1404 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1404_bind : case6MRow_1404 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1404 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1404_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1404 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1404_ok : checkLimbsB 32 4294967296 1009 1601 1404 0 (spComb 0 case6MRow_1404 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1405 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1405 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1405_bind : case6MRow_1405 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1405 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1405_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1405 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1405_ok : checkLimbsB 32 4294967296 1009 1601 1405 0 (spComb 0 case6MRow_1405 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1406 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1406 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1406_bind : case6MRow_1406 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1406 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1406_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1406 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1406_ok : checkLimbsB 32 4294967296 1009 1601 1406 0 (spComb 0 case6MRow_1406 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1407 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1407 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1407_bind : case6MRow_1407 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1407 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1407_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1407 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1407_ok : checkLimbsB 32 4294967296 1009 1601 1407 0 (spComb 0 case6MRow_1407 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1408 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1408 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1408_bind : case6MRow_1408 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1408 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1408_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1408 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1408_ok : checkLimbsB 32 4294967296 1009 1601 1408 0 (spComb 0 case6MRow_1408 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1409 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1409 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1409_bind : case6MRow_1409 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1409 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1409_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1409 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1409_ok : checkLimbsB 32 4294967296 1009 1601 1409 0 (spComb 0 case6MRow_1409 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1410 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1410 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1410_bind : case6MRow_1410 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1410 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1410_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1410 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1410_ok : checkLimbsB 32 4294967296 1009 1601 1410 0 (spComb 0 case6MRow_1410 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1411 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1411 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1411_bind : case6MRow_1411 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1411 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1411_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1411 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1411_ok : checkLimbsB 32 4294967296 1009 1601 1411 0 (spComb 0 case6MRow_1411 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1412 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1412 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1412_bind : case6MRow_1412 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1412 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1412_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1412 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1412_ok : checkLimbsB 32 4294967296 1009 1601 1412 0 (spComb 0 case6MRow_1412 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1413 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1413 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1413_bind : case6MRow_1413 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1413 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1413_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1413 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1413_ok : checkLimbsB 32 4294967296 1009 1601 1413 0 (spComb 0 case6MRow_1413 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_40 : List (List ℕ) := [
  case6MRow_1392, case6MRow_1393, case6MRow_1394, case6MRow_1395, case6MRow_1396, case6MRow_1397, case6MRow_1398, case6MRow_1399,
  case6MRow_1400, case6MRow_1401, case6MRow_1402, case6MRow_1403, case6MRow_1404, case6MRow_1405, case6MRow_1406, case6MRow_1407,
  case6MRow_1408, case6MRow_1409, case6MRow_1410, case6MRow_1411, case6MRow_1412, case6MRow_1413
]
theorem case6MRows_40_len : case6MRows_40.length = 22 := by simp only [case6MRows_40, List.length_cons, List.length_nil]

theorem case6NBound_c40 (i : ℕ) (h1 : 1392 ≤ i) (h2 : i < 1414) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1403
    (Packed53.rangeSplit 1397
      (Packed53.rangeSplit 1394
        (Packed53.rangeSplit 1393
          (Packed53.rangeOne case6NBound_1392_ok)
          (Packed53.rangeOne case6NBound_1393_ok))
        (Packed53.rangeSplit 1395
          (Packed53.rangeOne case6NBound_1394_ok)
          (Packed53.rangeSplit 1396
            (Packed53.rangeOne case6NBound_1395_ok)
            (Packed53.rangeOne case6NBound_1396_ok))))
      (Packed53.rangeSplit 1400
        (Packed53.rangeSplit 1398
          (Packed53.rangeOne case6NBound_1397_ok)
          (Packed53.rangeSplit 1399
            (Packed53.rangeOne case6NBound_1398_ok)
            (Packed53.rangeOne case6NBound_1399_ok)))
        (Packed53.rangeSplit 1401
          (Packed53.rangeOne case6NBound_1400_ok)
          (Packed53.rangeSplit 1402
            (Packed53.rangeOne case6NBound_1401_ok)
            (Packed53.rangeOne case6NBound_1402_ok)))))
    (Packed53.rangeSplit 1408
      (Packed53.rangeSplit 1405
        (Packed53.rangeSplit 1404
          (Packed53.rangeOne case6NBound_1403_ok)
          (Packed53.rangeOne case6NBound_1404_ok))
        (Packed53.rangeSplit 1406
          (Packed53.rangeOne case6NBound_1405_ok)
          (Packed53.rangeSplit 1407
            (Packed53.rangeOne case6NBound_1406_ok)
            (Packed53.rangeOne case6NBound_1407_ok))))
      (Packed53.rangeSplit 1411
        (Packed53.rangeSplit 1409
          (Packed53.rangeOne case6NBound_1408_ok)
          (Packed53.rangeSplit 1410
            (Packed53.rangeOne case6NBound_1409_ok)
            (Packed53.rangeOne case6NBound_1410_ok)))
        (Packed53.rangeSplit 1412
          (Packed53.rangeOne case6NBound_1411_ok)
          (Packed53.rangeSplit 1413
            (Packed53.rangeOne case6NBound_1412_ok)
            (Packed53.rangeOne case6NBound_1413_ok))))))

theorem case6MRow_bind_c40 (i : ℕ) (h1 : 1392 ≤ i) (h2 : i < 1414) :
    case6MRows_40.getD (i - 1392) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1403
    (Packed53.rangeSplit 1397
      (Packed53.rangeSplit 1394
        (Packed53.rangeSplit 1393
          (Packed53.rangeOne case6MRow_1392_bind)
          (Packed53.rangeOne case6MRow_1393_bind))
        (Packed53.rangeSplit 1395
          (Packed53.rangeOne case6MRow_1394_bind)
          (Packed53.rangeSplit 1396
            (Packed53.rangeOne case6MRow_1395_bind)
            (Packed53.rangeOne case6MRow_1396_bind))))
      (Packed53.rangeSplit 1400
        (Packed53.rangeSplit 1398
          (Packed53.rangeOne case6MRow_1397_bind)
          (Packed53.rangeSplit 1399
            (Packed53.rangeOne case6MRow_1398_bind)
            (Packed53.rangeOne case6MRow_1399_bind)))
        (Packed53.rangeSplit 1401
          (Packed53.rangeOne case6MRow_1400_bind)
          (Packed53.rangeSplit 1402
            (Packed53.rangeOne case6MRow_1401_bind)
            (Packed53.rangeOne case6MRow_1402_bind)))))
    (Packed53.rangeSplit 1408
      (Packed53.rangeSplit 1405
        (Packed53.rangeSplit 1404
          (Packed53.rangeOne case6MRow_1403_bind)
          (Packed53.rangeOne case6MRow_1404_bind))
        (Packed53.rangeSplit 1406
          (Packed53.rangeOne case6MRow_1405_bind)
          (Packed53.rangeSplit 1407
            (Packed53.rangeOne case6MRow_1406_bind)
            (Packed53.rangeOne case6MRow_1407_bind))))
      (Packed53.rangeSplit 1411
        (Packed53.rangeSplit 1409
          (Packed53.rangeOne case6MRow_1408_bind)
          (Packed53.rangeSplit 1410
            (Packed53.rangeOne case6MRow_1409_bind)
            (Packed53.rangeOne case6MRow_1410_bind)))
        (Packed53.rangeSplit 1412
          (Packed53.rangeOne case6MRow_1411_bind)
          (Packed53.rangeSplit 1413
            (Packed53.rangeOne case6MRow_1412_bind)
            (Packed53.rangeOne case6MRow_1413_bind))))))

theorem case6Row_ok_c40 (i : ℕ) (h1 : 1392 ≤ i) (h2 : i < 1414) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_40.getD (i - 1392) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1403
    (Packed53.rangeSplit 1397
      (Packed53.rangeSplit 1394
        (Packed53.rangeSplit 1393
          (Packed53.rangeOne case6Row_1392_ok)
          (Packed53.rangeOne case6Row_1393_ok))
        (Packed53.rangeSplit 1395
          (Packed53.rangeOne case6Row_1394_ok)
          (Packed53.rangeSplit 1396
            (Packed53.rangeOne case6Row_1395_ok)
            (Packed53.rangeOne case6Row_1396_ok))))
      (Packed53.rangeSplit 1400
        (Packed53.rangeSplit 1398
          (Packed53.rangeOne case6Row_1397_ok)
          (Packed53.rangeSplit 1399
            (Packed53.rangeOne case6Row_1398_ok)
            (Packed53.rangeOne case6Row_1399_ok)))
        (Packed53.rangeSplit 1401
          (Packed53.rangeOne case6Row_1400_ok)
          (Packed53.rangeSplit 1402
            (Packed53.rangeOne case6Row_1401_ok)
            (Packed53.rangeOne case6Row_1402_ok)))))
    (Packed53.rangeSplit 1408
      (Packed53.rangeSplit 1405
        (Packed53.rangeSplit 1404
          (Packed53.rangeOne case6Row_1403_ok)
          (Packed53.rangeOne case6Row_1404_ok))
        (Packed53.rangeSplit 1406
          (Packed53.rangeOne case6Row_1405_ok)
          (Packed53.rangeSplit 1407
            (Packed53.rangeOne case6Row_1406_ok)
            (Packed53.rangeOne case6Row_1407_ok))))
      (Packed53.rangeSplit 1411
        (Packed53.rangeSplit 1409
          (Packed53.rangeOne case6Row_1408_ok)
          (Packed53.rangeSplit 1410
            (Packed53.rangeOne case6Row_1409_ok)
            (Packed53.rangeOne case6Row_1410_ok)))
        (Packed53.rangeSplit 1412
          (Packed53.rangeOne case6Row_1411_ok)
          (Packed53.rangeSplit 1413
            (Packed53.rangeOne case6Row_1412_ok)
            (Packed53.rangeOne case6Row_1413_ok))))))

end Conjectures.Erdos.P931
