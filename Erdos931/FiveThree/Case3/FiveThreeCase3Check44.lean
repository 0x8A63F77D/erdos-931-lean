module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_1440 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1440 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1440_bind : case3MRow_1440 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1440 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1440_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1440 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1440_ok : checkLimbsB 32 4294967296 1009 1649 1440 0 (spComb 0 case3MRow_1440 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1441 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1441 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1441_bind : case3MRow_1441 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1441 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1441_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1441 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1441_ok : checkLimbsB 32 4294967296 1009 1649 1441 0 (spComb 0 case3MRow_1441 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1442 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1442 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1442_bind : case3MRow_1442 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1442 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1442_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1442 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1442_ok : checkLimbsB 32 4294967296 1009 1649 1442 0 (spComb 0 case3MRow_1442 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1443 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1443 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1443_bind : case3MRow_1443 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1443 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1443_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1443 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1443_ok : checkLimbsB 32 4294967296 1009 1649 1443 0 (spComb 0 case3MRow_1443 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1444 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1444 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1444_bind : case3MRow_1444 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1444 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1444_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1444 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1444_ok : checkLimbsB 32 4294967296 1009 1649 1444 0 (spComb 0 case3MRow_1444 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1445 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1445 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1445_bind : case3MRow_1445 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1445 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1445_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1445 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1445_ok : checkLimbsB 32 4294967296 1009 1649 1445 0 (spComb 0 case3MRow_1445 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1446 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1446 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1446_bind : case3MRow_1446 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1446 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1446_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1446 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1446_ok : checkLimbsB 32 4294967296 1009 1649 1446 0 (spComb 0 case3MRow_1446 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1447 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1447 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1447_bind : case3MRow_1447 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1447 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1447_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1447 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1447_ok : checkLimbsB 32 4294967296 1009 1649 1447 0 (spComb 0 case3MRow_1447 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1448 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1448 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1448_bind : case3MRow_1448 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1448 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1448_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1448 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1448_ok : checkLimbsB 32 4294967296 1009 1649 1448 0 (spComb 0 case3MRow_1448 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1449 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1449 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1449_bind : case3MRow_1449 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1449 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1449_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1449 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1449_ok : checkLimbsB 32 4294967296 1009 1649 1449 0 (spComb 0 case3MRow_1449 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1450 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1450 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1450_bind : case3MRow_1450 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1450 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1450_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1450 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1450_ok : checkLimbsB 32 4294967296 1009 1649 1450 0 (spComb 0 case3MRow_1450 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1451 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1451 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1451_bind : case3MRow_1451 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1451 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1451_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1451 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1451_ok : checkLimbsB 32 4294967296 1009 1649 1451 0 (spComb 0 case3MRow_1451 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1452 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1452 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1452_bind : case3MRow_1452 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1452 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1452_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1452 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1452_ok : checkLimbsB 32 4294967296 1009 1649 1452 0 (spComb 0 case3MRow_1452 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1453 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1453 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1453_bind : case3MRow_1453 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1453 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1453_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1453 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1453_ok : checkLimbsB 32 4294967296 1009 1649 1453 0 (spComb 0 case3MRow_1453 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1454 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1454 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1454_bind : case3MRow_1454 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1454 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1454_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1454 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1454_ok : checkLimbsB 32 4294967296 1009 1649 1454 0 (spComb 0 case3MRow_1454 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1455 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1455 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1455_bind : case3MRow_1455 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1455 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1455_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1455 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1455_ok : checkLimbsB 32 4294967296 1009 1649 1455 0 (spComb 0 case3MRow_1455 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1456 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1456 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1456_bind : case3MRow_1456 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1456 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1456_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1456 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1456_ok : checkLimbsB 32 4294967296 1009 1649 1456 0 (spComb 0 case3MRow_1456 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1457 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1457 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1457_bind : case3MRow_1457 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1457 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1457_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1457 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1457_ok : checkLimbsB 32 4294967296 1009 1649 1457 0 (spComb 0 case3MRow_1457 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1458 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1458 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1458_bind : case3MRow_1458 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1458 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1458_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1458 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1458_ok : checkLimbsB 32 4294967296 1009 1649 1458 0 (spComb 0 case3MRow_1458 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1459 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1459 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1459_bind : case3MRow_1459 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1459 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1459_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1459 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1459_ok : checkLimbsB 32 4294967296 1009 1649 1459 0 (spComb 0 case3MRow_1459 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1460 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1460 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1460_bind : case3MRow_1460 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1460 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1460_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1460 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1460_ok : checkLimbsB 32 4294967296 1009 1649 1460 0 (spComb 0 case3MRow_1460 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1461 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1461 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1461_bind : case3MRow_1461 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1461 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1461_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1461 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1461_ok : checkLimbsB 32 4294967296 1009 1649 1461 0 (spComb 0 case3MRow_1461 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_44 : List (List ℕ) := [
  case3MRow_1440, case3MRow_1441, case3MRow_1442, case3MRow_1443, case3MRow_1444, case3MRow_1445, case3MRow_1446, case3MRow_1447,
  case3MRow_1448, case3MRow_1449, case3MRow_1450, case3MRow_1451, case3MRow_1452, case3MRow_1453, case3MRow_1454, case3MRow_1455,
  case3MRow_1456, case3MRow_1457, case3MRow_1458, case3MRow_1459, case3MRow_1460, case3MRow_1461
]
theorem case3MRows_44_len : case3MRows_44.length = 22 := by simp only [case3MRows_44, List.length_cons, List.length_nil]

theorem case3NBound_c44 (i : ℕ) (h1 : 1440 ≤ i) (h2 : i < 1462) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1451
    (Packed53.rangeSplit 1445
      (Packed53.rangeSplit 1442
        (Packed53.rangeSplit 1441
          (Packed53.rangeOne case3NBound_1440_ok)
          (Packed53.rangeOne case3NBound_1441_ok))
        (Packed53.rangeSplit 1443
          (Packed53.rangeOne case3NBound_1442_ok)
          (Packed53.rangeSplit 1444
            (Packed53.rangeOne case3NBound_1443_ok)
            (Packed53.rangeOne case3NBound_1444_ok))))
      (Packed53.rangeSplit 1448
        (Packed53.rangeSplit 1446
          (Packed53.rangeOne case3NBound_1445_ok)
          (Packed53.rangeSplit 1447
            (Packed53.rangeOne case3NBound_1446_ok)
            (Packed53.rangeOne case3NBound_1447_ok)))
        (Packed53.rangeSplit 1449
          (Packed53.rangeOne case3NBound_1448_ok)
          (Packed53.rangeSplit 1450
            (Packed53.rangeOne case3NBound_1449_ok)
            (Packed53.rangeOne case3NBound_1450_ok)))))
    (Packed53.rangeSplit 1456
      (Packed53.rangeSplit 1453
        (Packed53.rangeSplit 1452
          (Packed53.rangeOne case3NBound_1451_ok)
          (Packed53.rangeOne case3NBound_1452_ok))
        (Packed53.rangeSplit 1454
          (Packed53.rangeOne case3NBound_1453_ok)
          (Packed53.rangeSplit 1455
            (Packed53.rangeOne case3NBound_1454_ok)
            (Packed53.rangeOne case3NBound_1455_ok))))
      (Packed53.rangeSplit 1459
        (Packed53.rangeSplit 1457
          (Packed53.rangeOne case3NBound_1456_ok)
          (Packed53.rangeSplit 1458
            (Packed53.rangeOne case3NBound_1457_ok)
            (Packed53.rangeOne case3NBound_1458_ok)))
        (Packed53.rangeSplit 1460
          (Packed53.rangeOne case3NBound_1459_ok)
          (Packed53.rangeSplit 1461
            (Packed53.rangeOne case3NBound_1460_ok)
            (Packed53.rangeOne case3NBound_1461_ok))))))

theorem case3MRow_bind_c44 (i : ℕ) (h1 : 1440 ≤ i) (h2 : i < 1462) :
    case3MRows_44.getD (i - 1440) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1451
    (Packed53.rangeSplit 1445
      (Packed53.rangeSplit 1442
        (Packed53.rangeSplit 1441
          (Packed53.rangeOne case3MRow_1440_bind)
          (Packed53.rangeOne case3MRow_1441_bind))
        (Packed53.rangeSplit 1443
          (Packed53.rangeOne case3MRow_1442_bind)
          (Packed53.rangeSplit 1444
            (Packed53.rangeOne case3MRow_1443_bind)
            (Packed53.rangeOne case3MRow_1444_bind))))
      (Packed53.rangeSplit 1448
        (Packed53.rangeSplit 1446
          (Packed53.rangeOne case3MRow_1445_bind)
          (Packed53.rangeSplit 1447
            (Packed53.rangeOne case3MRow_1446_bind)
            (Packed53.rangeOne case3MRow_1447_bind)))
        (Packed53.rangeSplit 1449
          (Packed53.rangeOne case3MRow_1448_bind)
          (Packed53.rangeSplit 1450
            (Packed53.rangeOne case3MRow_1449_bind)
            (Packed53.rangeOne case3MRow_1450_bind)))))
    (Packed53.rangeSplit 1456
      (Packed53.rangeSplit 1453
        (Packed53.rangeSplit 1452
          (Packed53.rangeOne case3MRow_1451_bind)
          (Packed53.rangeOne case3MRow_1452_bind))
        (Packed53.rangeSplit 1454
          (Packed53.rangeOne case3MRow_1453_bind)
          (Packed53.rangeSplit 1455
            (Packed53.rangeOne case3MRow_1454_bind)
            (Packed53.rangeOne case3MRow_1455_bind))))
      (Packed53.rangeSplit 1459
        (Packed53.rangeSplit 1457
          (Packed53.rangeOne case3MRow_1456_bind)
          (Packed53.rangeSplit 1458
            (Packed53.rangeOne case3MRow_1457_bind)
            (Packed53.rangeOne case3MRow_1458_bind)))
        (Packed53.rangeSplit 1460
          (Packed53.rangeOne case3MRow_1459_bind)
          (Packed53.rangeSplit 1461
            (Packed53.rangeOne case3MRow_1460_bind)
            (Packed53.rangeOne case3MRow_1461_bind))))))

theorem case3Row_ok_c44 (i : ℕ) (h1 : 1440 ≤ i) (h2 : i < 1462) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_44.getD (i - 1440) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1451
    (Packed53.rangeSplit 1445
      (Packed53.rangeSplit 1442
        (Packed53.rangeSplit 1441
          (Packed53.rangeOne case3Row_1440_ok)
          (Packed53.rangeOne case3Row_1441_ok))
        (Packed53.rangeSplit 1443
          (Packed53.rangeOne case3Row_1442_ok)
          (Packed53.rangeSplit 1444
            (Packed53.rangeOne case3Row_1443_ok)
            (Packed53.rangeOne case3Row_1444_ok))))
      (Packed53.rangeSplit 1448
        (Packed53.rangeSplit 1446
          (Packed53.rangeOne case3Row_1445_ok)
          (Packed53.rangeSplit 1447
            (Packed53.rangeOne case3Row_1446_ok)
            (Packed53.rangeOne case3Row_1447_ok)))
        (Packed53.rangeSplit 1449
          (Packed53.rangeOne case3Row_1448_ok)
          (Packed53.rangeSplit 1450
            (Packed53.rangeOne case3Row_1449_ok)
            (Packed53.rangeOne case3Row_1450_ok)))))
    (Packed53.rangeSplit 1456
      (Packed53.rangeSplit 1453
        (Packed53.rangeSplit 1452
          (Packed53.rangeOne case3Row_1451_ok)
          (Packed53.rangeOne case3Row_1452_ok))
        (Packed53.rangeSplit 1454
          (Packed53.rangeOne case3Row_1453_ok)
          (Packed53.rangeSplit 1455
            (Packed53.rangeOne case3Row_1454_ok)
            (Packed53.rangeOne case3Row_1455_ok))))
      (Packed53.rangeSplit 1459
        (Packed53.rangeSplit 1457
          (Packed53.rangeOne case3Row_1456_ok)
          (Packed53.rangeSplit 1458
            (Packed53.rangeOne case3Row_1457_ok)
            (Packed53.rangeOne case3Row_1458_ok)))
        (Packed53.rangeSplit 1460
          (Packed53.rangeOne case3Row_1459_ok)
          (Packed53.rangeSplit 1461
            (Packed53.rangeOne case3Row_1460_ok)
            (Packed53.rangeOne case3Row_1461_ok))))))

end Conjectures.Erdos.P931
