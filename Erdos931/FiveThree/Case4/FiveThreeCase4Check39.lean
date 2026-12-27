module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_1382 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1382 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1382_bind : case4MRow_1382 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1382 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1382_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1382 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1382_ok : checkLimbsB 32 4294967296 1009 1664 1382 0 (spComb 0 case4MRow_1382 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1383 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1383 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1383_bind : case4MRow_1383 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1383 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1383_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1383 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1383_ok : checkLimbsB 32 4294967296 1009 1664 1383 0 (spComb 0 case4MRow_1383 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1384 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1384 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1384_bind : case4MRow_1384 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1384 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1384_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1384 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1384_ok : checkLimbsB 32 4294967296 1009 1664 1384 0 (spComb 0 case4MRow_1384 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1385 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1385 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1385_bind : case4MRow_1385 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1385 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1385_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1385 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1385_ok : checkLimbsB 32 4294967296 1009 1664 1385 0 (spComb 0 case4MRow_1385 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1386 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1386 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1386_bind : case4MRow_1386 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1386 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1386_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1386 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1386_ok : checkLimbsB 32 4294967296 1009 1664 1386 0 (spComb 0 case4MRow_1386 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1387 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1387 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1387_bind : case4MRow_1387 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1387 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1387_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1387 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1387_ok : checkLimbsB 32 4294967296 1009 1664 1387 0 (spComb 0 case4MRow_1387 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1388 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1388 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1388_bind : case4MRow_1388 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1388 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1388_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1388 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1388_ok : checkLimbsB 32 4294967296 1009 1664 1388 0 (spComb 0 case4MRow_1388 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1389 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1389 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1389_bind : case4MRow_1389 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1389 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1389_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1389 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1389_ok : checkLimbsB 32 4294967296 1009 1664 1389 0 (spComb 0 case4MRow_1389 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1390 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1390 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1390_bind : case4MRow_1390 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1390 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1390_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1390 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1390_ok : checkLimbsB 32 4294967296 1009 1664 1390 0 (spComb 0 case4MRow_1390 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1391 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1391 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1391_bind : case4MRow_1391 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1391 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1391_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1391 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1391_ok : checkLimbsB 32 4294967296 1009 1664 1391 0 (spComb 0 case4MRow_1391 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1392 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1392 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1392_bind : case4MRow_1392 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1392 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1392_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1392 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1392_ok : checkLimbsB 32 4294967296 1009 1664 1392 0 (spComb 0 case4MRow_1392 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1393 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1393 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1393_bind : case4MRow_1393 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1393 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1393_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1393 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1393_ok : checkLimbsB 32 4294967296 1009 1664 1393 0 (spComb 0 case4MRow_1393 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1394 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1394 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1394_bind : case4MRow_1394 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1394 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1394_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1394 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1394_ok : checkLimbsB 32 4294967296 1009 1664 1394 0 (spComb 0 case4MRow_1394 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1395 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1395 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1395_bind : case4MRow_1395 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1395 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1395_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1395 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1395_ok : checkLimbsB 32 4294967296 1009 1664 1395 0 (spComb 0 case4MRow_1395 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1396 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1396 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1396_bind : case4MRow_1396 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1396 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1396_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1396 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1396_ok : checkLimbsB 32 4294967296 1009 1664 1396 0 (spComb 0 case4MRow_1396 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1397 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1397 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1397_bind : case4MRow_1397 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1397 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1397_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1397 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1397_ok : checkLimbsB 32 4294967296 1009 1664 1397 0 (spComb 0 case4MRow_1397 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1398 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1398 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1398_bind : case4MRow_1398 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1398 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1398_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1398 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1398_ok : checkLimbsB 32 4294967296 1009 1664 1398 0 (spComb 0 case4MRow_1398 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1399 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1399 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1399_bind : case4MRow_1399 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1399 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1399_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1399 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1399_ok : checkLimbsB 32 4294967296 1009 1664 1399 0 (spComb 0 case4MRow_1399 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1400 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1400 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1400_bind : case4MRow_1400 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1400 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1400_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1400 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1400_ok : checkLimbsB 32 4294967296 1009 1664 1400 0 (spComb 0 case4MRow_1400 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1401 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1401 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1401_bind : case4MRow_1401 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1401 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1401_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1401 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1401_ok : checkLimbsB 32 4294967296 1009 1664 1401 0 (spComb 0 case4MRow_1401 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1402 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1402 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1402_bind : case4MRow_1402 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1402 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1402_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1402 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1402_ok : checkLimbsB 32 4294967296 1009 1664 1402 0 (spComb 0 case4MRow_1402 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1403 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1403 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1403_bind : case4MRow_1403 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1403 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1403_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1403 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1403_ok : checkLimbsB 32 4294967296 1009 1664 1403 0 (spComb 0 case4MRow_1403 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_39 : List (List ℕ) := [
  case4MRow_1382, case4MRow_1383, case4MRow_1384, case4MRow_1385, case4MRow_1386, case4MRow_1387, case4MRow_1388, case4MRow_1389,
  case4MRow_1390, case4MRow_1391, case4MRow_1392, case4MRow_1393, case4MRow_1394, case4MRow_1395, case4MRow_1396, case4MRow_1397,
  case4MRow_1398, case4MRow_1399, case4MRow_1400, case4MRow_1401, case4MRow_1402, case4MRow_1403
]
theorem case4MRows_39_len : case4MRows_39.length = 22 := by simp only [case4MRows_39, List.length_cons, List.length_nil]

theorem case4NBound_c39 (i : ℕ) (h1 : 1382 ≤ i) (h2 : i < 1404) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1393
    (Packed53.rangeSplit 1387
      (Packed53.rangeSplit 1384
        (Packed53.rangeSplit 1383
          (Packed53.rangeOne case4NBound_1382_ok)
          (Packed53.rangeOne case4NBound_1383_ok))
        (Packed53.rangeSplit 1385
          (Packed53.rangeOne case4NBound_1384_ok)
          (Packed53.rangeSplit 1386
            (Packed53.rangeOne case4NBound_1385_ok)
            (Packed53.rangeOne case4NBound_1386_ok))))
      (Packed53.rangeSplit 1390
        (Packed53.rangeSplit 1388
          (Packed53.rangeOne case4NBound_1387_ok)
          (Packed53.rangeSplit 1389
            (Packed53.rangeOne case4NBound_1388_ok)
            (Packed53.rangeOne case4NBound_1389_ok)))
        (Packed53.rangeSplit 1391
          (Packed53.rangeOne case4NBound_1390_ok)
          (Packed53.rangeSplit 1392
            (Packed53.rangeOne case4NBound_1391_ok)
            (Packed53.rangeOne case4NBound_1392_ok)))))
    (Packed53.rangeSplit 1398
      (Packed53.rangeSplit 1395
        (Packed53.rangeSplit 1394
          (Packed53.rangeOne case4NBound_1393_ok)
          (Packed53.rangeOne case4NBound_1394_ok))
        (Packed53.rangeSplit 1396
          (Packed53.rangeOne case4NBound_1395_ok)
          (Packed53.rangeSplit 1397
            (Packed53.rangeOne case4NBound_1396_ok)
            (Packed53.rangeOne case4NBound_1397_ok))))
      (Packed53.rangeSplit 1401
        (Packed53.rangeSplit 1399
          (Packed53.rangeOne case4NBound_1398_ok)
          (Packed53.rangeSplit 1400
            (Packed53.rangeOne case4NBound_1399_ok)
            (Packed53.rangeOne case4NBound_1400_ok)))
        (Packed53.rangeSplit 1402
          (Packed53.rangeOne case4NBound_1401_ok)
          (Packed53.rangeSplit 1403
            (Packed53.rangeOne case4NBound_1402_ok)
            (Packed53.rangeOne case4NBound_1403_ok))))))

theorem case4MRow_bind_c39 (i : ℕ) (h1 : 1382 ≤ i) (h2 : i < 1404) :
    case4MRows_39.getD (i - 1382) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1393
    (Packed53.rangeSplit 1387
      (Packed53.rangeSplit 1384
        (Packed53.rangeSplit 1383
          (Packed53.rangeOne case4MRow_1382_bind)
          (Packed53.rangeOne case4MRow_1383_bind))
        (Packed53.rangeSplit 1385
          (Packed53.rangeOne case4MRow_1384_bind)
          (Packed53.rangeSplit 1386
            (Packed53.rangeOne case4MRow_1385_bind)
            (Packed53.rangeOne case4MRow_1386_bind))))
      (Packed53.rangeSplit 1390
        (Packed53.rangeSplit 1388
          (Packed53.rangeOne case4MRow_1387_bind)
          (Packed53.rangeSplit 1389
            (Packed53.rangeOne case4MRow_1388_bind)
            (Packed53.rangeOne case4MRow_1389_bind)))
        (Packed53.rangeSplit 1391
          (Packed53.rangeOne case4MRow_1390_bind)
          (Packed53.rangeSplit 1392
            (Packed53.rangeOne case4MRow_1391_bind)
            (Packed53.rangeOne case4MRow_1392_bind)))))
    (Packed53.rangeSplit 1398
      (Packed53.rangeSplit 1395
        (Packed53.rangeSplit 1394
          (Packed53.rangeOne case4MRow_1393_bind)
          (Packed53.rangeOne case4MRow_1394_bind))
        (Packed53.rangeSplit 1396
          (Packed53.rangeOne case4MRow_1395_bind)
          (Packed53.rangeSplit 1397
            (Packed53.rangeOne case4MRow_1396_bind)
            (Packed53.rangeOne case4MRow_1397_bind))))
      (Packed53.rangeSplit 1401
        (Packed53.rangeSplit 1399
          (Packed53.rangeOne case4MRow_1398_bind)
          (Packed53.rangeSplit 1400
            (Packed53.rangeOne case4MRow_1399_bind)
            (Packed53.rangeOne case4MRow_1400_bind)))
        (Packed53.rangeSplit 1402
          (Packed53.rangeOne case4MRow_1401_bind)
          (Packed53.rangeSplit 1403
            (Packed53.rangeOne case4MRow_1402_bind)
            (Packed53.rangeOne case4MRow_1403_bind))))))

theorem case4Row_ok_c39 (i : ℕ) (h1 : 1382 ≤ i) (h2 : i < 1404) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_39.getD (i - 1382) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1393
    (Packed53.rangeSplit 1387
      (Packed53.rangeSplit 1384
        (Packed53.rangeSplit 1383
          (Packed53.rangeOne case4Row_1382_ok)
          (Packed53.rangeOne case4Row_1383_ok))
        (Packed53.rangeSplit 1385
          (Packed53.rangeOne case4Row_1384_ok)
          (Packed53.rangeSplit 1386
            (Packed53.rangeOne case4Row_1385_ok)
            (Packed53.rangeOne case4Row_1386_ok))))
      (Packed53.rangeSplit 1390
        (Packed53.rangeSplit 1388
          (Packed53.rangeOne case4Row_1387_ok)
          (Packed53.rangeSplit 1389
            (Packed53.rangeOne case4Row_1388_ok)
            (Packed53.rangeOne case4Row_1389_ok)))
        (Packed53.rangeSplit 1391
          (Packed53.rangeOne case4Row_1390_ok)
          (Packed53.rangeSplit 1392
            (Packed53.rangeOne case4Row_1391_ok)
            (Packed53.rangeOne case4Row_1392_ok)))))
    (Packed53.rangeSplit 1398
      (Packed53.rangeSplit 1395
        (Packed53.rangeSplit 1394
          (Packed53.rangeOne case4Row_1393_ok)
          (Packed53.rangeOne case4Row_1394_ok))
        (Packed53.rangeSplit 1396
          (Packed53.rangeOne case4Row_1395_ok)
          (Packed53.rangeSplit 1397
            (Packed53.rangeOne case4Row_1396_ok)
            (Packed53.rangeOne case4Row_1397_ok))))
      (Packed53.rangeSplit 1401
        (Packed53.rangeSplit 1399
          (Packed53.rangeOne case4Row_1398_ok)
          (Packed53.rangeSplit 1400
            (Packed53.rangeOne case4Row_1399_ok)
            (Packed53.rangeOne case4Row_1400_ok)))
        (Packed53.rangeSplit 1402
          (Packed53.rangeOne case4Row_1401_ok)
          (Packed53.rangeSplit 1403
            (Packed53.rangeOne case4Row_1402_ok)
            (Packed53.rangeOne case4Row_1403_ok))))))

end Conjectures.Erdos.P931
