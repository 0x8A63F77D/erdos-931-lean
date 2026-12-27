module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_1388 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1388 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1388_bind : case7MRow_1388 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1388 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1388_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1388 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1388_ok : checkLimbsB 32 4294967296 1009 1601 1388 0 (spComb 0 case7MRow_1388 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1389 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1389 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1389_bind : case7MRow_1389 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1389 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1389_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1389 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1389_ok : checkLimbsB 32 4294967296 1009 1601 1389 0 (spComb 0 case7MRow_1389 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1390 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1390 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1390_bind : case7MRow_1390 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1390 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1390_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1390 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1390_ok : checkLimbsB 32 4294967296 1009 1601 1390 0 (spComb 0 case7MRow_1390 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1391 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1391 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1391_bind : case7MRow_1391 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1391 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1391_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1391 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1391_ok : checkLimbsB 32 4294967296 1009 1601 1391 0 (spComb 0 case7MRow_1391 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1392 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1392 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1392_bind : case7MRow_1392 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1392 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1392_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1392 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1392_ok : checkLimbsB 32 4294967296 1009 1601 1392 0 (spComb 0 case7MRow_1392 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1393 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1393 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1393_bind : case7MRow_1393 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1393 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1393_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1393 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1393_ok : checkLimbsB 32 4294967296 1009 1601 1393 0 (spComb 0 case7MRow_1393 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1394 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1394 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1394_bind : case7MRow_1394 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1394 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1394_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1394 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1394_ok : checkLimbsB 32 4294967296 1009 1601 1394 0 (spComb 0 case7MRow_1394 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1395 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1395 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1395_bind : case7MRow_1395 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1395 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1395_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1395 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1395_ok : checkLimbsB 32 4294967296 1009 1601 1395 0 (spComb 0 case7MRow_1395 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1396 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1396 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1396_bind : case7MRow_1396 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1396 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1396_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1396 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1396_ok : checkLimbsB 32 4294967296 1009 1601 1396 0 (spComb 0 case7MRow_1396 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1397 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1397 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1397_bind : case7MRow_1397 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1397 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1397_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1397 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1397_ok : checkLimbsB 32 4294967296 1009 1601 1397 0 (spComb 0 case7MRow_1397 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1398 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1398 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1398_bind : case7MRow_1398 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1398 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1398_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1398 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1398_ok : checkLimbsB 32 4294967296 1009 1601 1398 0 (spComb 0 case7MRow_1398 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1399 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1399 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1399_bind : case7MRow_1399 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1399 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1399_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1399 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1399_ok : checkLimbsB 32 4294967296 1009 1601 1399 0 (spComb 0 case7MRow_1399 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1400 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1400 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1400_bind : case7MRow_1400 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1400 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1400_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1400 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1400_ok : checkLimbsB 32 4294967296 1009 1601 1400 0 (spComb 0 case7MRow_1400 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1401 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1401 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1401_bind : case7MRow_1401 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1401 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1401_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1401 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1401_ok : checkLimbsB 32 4294967296 1009 1601 1401 0 (spComb 0 case7MRow_1401 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1402 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1402 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1402_bind : case7MRow_1402 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1402 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1402_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1402 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1402_ok : checkLimbsB 32 4294967296 1009 1601 1402 0 (spComb 0 case7MRow_1402 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1403 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1403 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1403_bind : case7MRow_1403 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1403 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1403_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1403 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1403_ok : checkLimbsB 32 4294967296 1009 1601 1403 0 (spComb 0 case7MRow_1403 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1404 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1404 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1404_bind : case7MRow_1404 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1404 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1404_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1404 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1404_ok : checkLimbsB 32 4294967296 1009 1601 1404 0 (spComb 0 case7MRow_1404 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1405 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1405 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1405_bind : case7MRow_1405 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1405 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1405_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1405 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1405_ok : checkLimbsB 32 4294967296 1009 1601 1405 0 (spComb 0 case7MRow_1405 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1406 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1406 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1406_bind : case7MRow_1406 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1406 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1406_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1406 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1406_ok : checkLimbsB 32 4294967296 1009 1601 1406 0 (spComb 0 case7MRow_1406 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1407 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1407 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1407_bind : case7MRow_1407 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1407 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1407_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1407 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1407_ok : checkLimbsB 32 4294967296 1009 1601 1407 0 (spComb 0 case7MRow_1407 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1408 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1408 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1408_bind : case7MRow_1408 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1408 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1408_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1408 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1408_ok : checkLimbsB 32 4294967296 1009 1601 1408 0 (spComb 0 case7MRow_1408 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1409 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1409 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1409_bind : case7MRow_1409 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1409 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1409_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1409 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1409_ok : checkLimbsB 32 4294967296 1009 1601 1409 0 (spComb 0 case7MRow_1409 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_40 : List (List ℕ) := [
  case7MRow_1388, case7MRow_1389, case7MRow_1390, case7MRow_1391, case7MRow_1392, case7MRow_1393, case7MRow_1394, case7MRow_1395,
  case7MRow_1396, case7MRow_1397, case7MRow_1398, case7MRow_1399, case7MRow_1400, case7MRow_1401, case7MRow_1402, case7MRow_1403,
  case7MRow_1404, case7MRow_1405, case7MRow_1406, case7MRow_1407, case7MRow_1408, case7MRow_1409
]
theorem case7MRows_40_len : case7MRows_40.length = 22 := by simp only [case7MRows_40, List.length_cons, List.length_nil]

theorem case7NBound_c40 (i : ℕ) (h1 : 1388 ≤ i) (h2 : i < 1410) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1399
    (Packed53.rangeSplit 1393
      (Packed53.rangeSplit 1390
        (Packed53.rangeSplit 1389
          (Packed53.rangeOne case7NBound_1388_ok)
          (Packed53.rangeOne case7NBound_1389_ok))
        (Packed53.rangeSplit 1391
          (Packed53.rangeOne case7NBound_1390_ok)
          (Packed53.rangeSplit 1392
            (Packed53.rangeOne case7NBound_1391_ok)
            (Packed53.rangeOne case7NBound_1392_ok))))
      (Packed53.rangeSplit 1396
        (Packed53.rangeSplit 1394
          (Packed53.rangeOne case7NBound_1393_ok)
          (Packed53.rangeSplit 1395
            (Packed53.rangeOne case7NBound_1394_ok)
            (Packed53.rangeOne case7NBound_1395_ok)))
        (Packed53.rangeSplit 1397
          (Packed53.rangeOne case7NBound_1396_ok)
          (Packed53.rangeSplit 1398
            (Packed53.rangeOne case7NBound_1397_ok)
            (Packed53.rangeOne case7NBound_1398_ok)))))
    (Packed53.rangeSplit 1404
      (Packed53.rangeSplit 1401
        (Packed53.rangeSplit 1400
          (Packed53.rangeOne case7NBound_1399_ok)
          (Packed53.rangeOne case7NBound_1400_ok))
        (Packed53.rangeSplit 1402
          (Packed53.rangeOne case7NBound_1401_ok)
          (Packed53.rangeSplit 1403
            (Packed53.rangeOne case7NBound_1402_ok)
            (Packed53.rangeOne case7NBound_1403_ok))))
      (Packed53.rangeSplit 1407
        (Packed53.rangeSplit 1405
          (Packed53.rangeOne case7NBound_1404_ok)
          (Packed53.rangeSplit 1406
            (Packed53.rangeOne case7NBound_1405_ok)
            (Packed53.rangeOne case7NBound_1406_ok)))
        (Packed53.rangeSplit 1408
          (Packed53.rangeOne case7NBound_1407_ok)
          (Packed53.rangeSplit 1409
            (Packed53.rangeOne case7NBound_1408_ok)
            (Packed53.rangeOne case7NBound_1409_ok))))))

theorem case7MRow_bind_c40 (i : ℕ) (h1 : 1388 ≤ i) (h2 : i < 1410) :
    case7MRows_40.getD (i - 1388) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1399
    (Packed53.rangeSplit 1393
      (Packed53.rangeSplit 1390
        (Packed53.rangeSplit 1389
          (Packed53.rangeOne case7MRow_1388_bind)
          (Packed53.rangeOne case7MRow_1389_bind))
        (Packed53.rangeSplit 1391
          (Packed53.rangeOne case7MRow_1390_bind)
          (Packed53.rangeSplit 1392
            (Packed53.rangeOne case7MRow_1391_bind)
            (Packed53.rangeOne case7MRow_1392_bind))))
      (Packed53.rangeSplit 1396
        (Packed53.rangeSplit 1394
          (Packed53.rangeOne case7MRow_1393_bind)
          (Packed53.rangeSplit 1395
            (Packed53.rangeOne case7MRow_1394_bind)
            (Packed53.rangeOne case7MRow_1395_bind)))
        (Packed53.rangeSplit 1397
          (Packed53.rangeOne case7MRow_1396_bind)
          (Packed53.rangeSplit 1398
            (Packed53.rangeOne case7MRow_1397_bind)
            (Packed53.rangeOne case7MRow_1398_bind)))))
    (Packed53.rangeSplit 1404
      (Packed53.rangeSplit 1401
        (Packed53.rangeSplit 1400
          (Packed53.rangeOne case7MRow_1399_bind)
          (Packed53.rangeOne case7MRow_1400_bind))
        (Packed53.rangeSplit 1402
          (Packed53.rangeOne case7MRow_1401_bind)
          (Packed53.rangeSplit 1403
            (Packed53.rangeOne case7MRow_1402_bind)
            (Packed53.rangeOne case7MRow_1403_bind))))
      (Packed53.rangeSplit 1407
        (Packed53.rangeSplit 1405
          (Packed53.rangeOne case7MRow_1404_bind)
          (Packed53.rangeSplit 1406
            (Packed53.rangeOne case7MRow_1405_bind)
            (Packed53.rangeOne case7MRow_1406_bind)))
        (Packed53.rangeSplit 1408
          (Packed53.rangeOne case7MRow_1407_bind)
          (Packed53.rangeSplit 1409
            (Packed53.rangeOne case7MRow_1408_bind)
            (Packed53.rangeOne case7MRow_1409_bind))))))

theorem case7Row_ok_c40 (i : ℕ) (h1 : 1388 ≤ i) (h2 : i < 1410) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_40.getD (i - 1388) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1399
    (Packed53.rangeSplit 1393
      (Packed53.rangeSplit 1390
        (Packed53.rangeSplit 1389
          (Packed53.rangeOne case7Row_1388_ok)
          (Packed53.rangeOne case7Row_1389_ok))
        (Packed53.rangeSplit 1391
          (Packed53.rangeOne case7Row_1390_ok)
          (Packed53.rangeSplit 1392
            (Packed53.rangeOne case7Row_1391_ok)
            (Packed53.rangeOne case7Row_1392_ok))))
      (Packed53.rangeSplit 1396
        (Packed53.rangeSplit 1394
          (Packed53.rangeOne case7Row_1393_ok)
          (Packed53.rangeSplit 1395
            (Packed53.rangeOne case7Row_1394_ok)
            (Packed53.rangeOne case7Row_1395_ok)))
        (Packed53.rangeSplit 1397
          (Packed53.rangeOne case7Row_1396_ok)
          (Packed53.rangeSplit 1398
            (Packed53.rangeOne case7Row_1397_ok)
            (Packed53.rangeOne case7Row_1398_ok)))))
    (Packed53.rangeSplit 1404
      (Packed53.rangeSplit 1401
        (Packed53.rangeSplit 1400
          (Packed53.rangeOne case7Row_1399_ok)
          (Packed53.rangeOne case7Row_1400_ok))
        (Packed53.rangeSplit 1402
          (Packed53.rangeOne case7Row_1401_ok)
          (Packed53.rangeSplit 1403
            (Packed53.rangeOne case7Row_1402_ok)
            (Packed53.rangeOne case7Row_1403_ok))))
      (Packed53.rangeSplit 1407
        (Packed53.rangeSplit 1405
          (Packed53.rangeOne case7Row_1404_ok)
          (Packed53.rangeSplit 1406
            (Packed53.rangeOne case7Row_1405_ok)
            (Packed53.rangeOne case7Row_1406_ok)))
        (Packed53.rangeSplit 1408
          (Packed53.rangeOne case7Row_1407_ok)
          (Packed53.rangeSplit 1409
            (Packed53.rangeOne case7Row_1408_ok)
            (Packed53.rangeOne case7Row_1409_ok))))))

end Conjectures.Erdos.P931
