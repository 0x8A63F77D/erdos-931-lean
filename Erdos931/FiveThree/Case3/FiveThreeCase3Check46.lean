module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_1496 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1496 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1496_bind : case3MRow_1496 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1496 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1496_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1496 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1496_ok : checkLimbsB 32 4294967296 1009 1649 1496 0 (spComb 0 case3MRow_1496 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1497 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1497 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1497_bind : case3MRow_1497 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1497 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1497_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1497 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1497_ok : checkLimbsB 32 4294967296 1009 1649 1497 0 (spComb 0 case3MRow_1497 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1498 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1498 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1498_bind : case3MRow_1498 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1498 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1498_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1498 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1498_ok : checkLimbsB 32 4294967296 1009 1649 1498 0 (spComb 0 case3MRow_1498 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1499 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1499 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1499_bind : case3MRow_1499 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1499 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1499_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1499 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1499_ok : checkLimbsB 32 4294967296 1009 1649 1499 0 (spComb 0 case3MRow_1499 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1500 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1500 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1500_bind : case3MRow_1500 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1500 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1500_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1500 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1500_ok : checkLimbsB 32 4294967296 1009 1649 1500 0 (spComb 0 case3MRow_1500 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1501 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1501 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1501_bind : case3MRow_1501 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1501 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1501_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1501 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1501_ok : checkLimbsB 32 4294967296 1009 1649 1501 0 (spComb 0 case3MRow_1501 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1502 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1502 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1502_bind : case3MRow_1502 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1502 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1502_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1502 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1502_ok : checkLimbsB 32 4294967296 1009 1649 1502 0 (spComb 0 case3MRow_1502 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1503 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1503 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1503_bind : case3MRow_1503 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1503 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1503_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1503 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1503_ok : checkLimbsB 32 4294967296 1009 1649 1503 0 (spComb 0 case3MRow_1503 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1504 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1504 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1504_bind : case3MRow_1504 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1504 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1504_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1504 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1504_ok : checkLimbsB 32 4294967296 1009 1649 1504 0 (spComb 0 case3MRow_1504 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1505 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1505 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1505_bind : case3MRow_1505 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1505 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1505_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1505 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1505_ok : checkLimbsB 32 4294967296 1009 1649 1505 0 (spComb 0 case3MRow_1505 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1506 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1506 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1506_bind : case3MRow_1506 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1506 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1506_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1506 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1506_ok : checkLimbsB 32 4294967296 1009 1649 1506 0 (spComb 0 case3MRow_1506 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1507 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1507 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1507_bind : case3MRow_1507 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1507 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1507_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1507 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1507_ok : checkLimbsB 32 4294967296 1009 1649 1507 0 (spComb 0 case3MRow_1507 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1508 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1508 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1508_bind : case3MRow_1508 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1508 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1508_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1508 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1508_ok : checkLimbsB 32 4294967296 1009 1649 1508 0 (spComb 0 case3MRow_1508 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1509 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1509 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1509_bind : case3MRow_1509 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1509 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1509_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1509 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1509_ok : checkLimbsB 32 4294967296 1009 1649 1509 0 (spComb 0 case3MRow_1509 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1510 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1510 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1510_bind : case3MRow_1510 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1510 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1510_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1510 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1510_ok : checkLimbsB 32 4294967296 1009 1649 1510 0 (spComb 0 case3MRow_1510 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1511 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1511 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1511_bind : case3MRow_1511 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1511 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1511_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1511 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1511_ok : checkLimbsB 32 4294967296 1009 1649 1511 0 (spComb 0 case3MRow_1511 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1512 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1512 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1512_bind : case3MRow_1512 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1512 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1512_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1512 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1512_ok : checkLimbsB 32 4294967296 1009 1649 1512 0 (spComb 0 case3MRow_1512 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1513 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1513 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1513_bind : case3MRow_1513 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1513 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1513_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1513 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1513_ok : checkLimbsB 32 4294967296 1009 1649 1513 0 (spComb 0 case3MRow_1513 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1514 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1514 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1514_bind : case3MRow_1514 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1514 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1514_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1514 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1514_ok : checkLimbsB 32 4294967296 1009 1649 1514 0 (spComb 0 case3MRow_1514 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1515 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1515 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1515_bind : case3MRow_1515 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1515 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1515_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1515 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1515_ok : checkLimbsB 32 4294967296 1009 1649 1515 0 (spComb 0 case3MRow_1515 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1516 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1516 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1516_bind : case3MRow_1516 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1516 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1516_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1516 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1516_ok : checkLimbsB 32 4294967296 1009 1649 1516 0 (spComb 0 case3MRow_1516 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1517 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1517 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1517_bind : case3MRow_1517 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1517 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1517_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1517 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1517_ok : checkLimbsB 32 4294967296 1009 1649 1517 0 (spComb 0 case3MRow_1517 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1518 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1518 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1518_bind : case3MRow_1518 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1518 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1518_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1518 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1518_ok : checkLimbsB 32 4294967296 1009 1649 1518 0 (spComb 0 case3MRow_1518 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1519 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1519 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1519_bind : case3MRow_1519 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1519 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1519_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1519 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1519_ok : checkLimbsB 32 4294967296 1009 1649 1519 0 (spComb 0 case3MRow_1519 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_46 : List (List ℕ) := [
  case3MRow_1496, case3MRow_1497, case3MRow_1498, case3MRow_1499, case3MRow_1500, case3MRow_1501, case3MRow_1502, case3MRow_1503,
  case3MRow_1504, case3MRow_1505, case3MRow_1506, case3MRow_1507, case3MRow_1508, case3MRow_1509, case3MRow_1510, case3MRow_1511,
  case3MRow_1512, case3MRow_1513, case3MRow_1514, case3MRow_1515, case3MRow_1516, case3MRow_1517, case3MRow_1518, case3MRow_1519
]
theorem case3MRows_46_len : case3MRows_46.length = 24 := by simp only [case3MRows_46, List.length_cons, List.length_nil]

theorem case3NBound_c46 (i : ℕ) (h1 : 1496 ≤ i) (h2 : i < 1520) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1508
    (Packed53.rangeSplit 1502
      (Packed53.rangeSplit 1499
        (Packed53.rangeSplit 1497
          (Packed53.rangeOne case3NBound_1496_ok)
          (Packed53.rangeSplit 1498
            (Packed53.rangeOne case3NBound_1497_ok)
            (Packed53.rangeOne case3NBound_1498_ok)))
        (Packed53.rangeSplit 1500
          (Packed53.rangeOne case3NBound_1499_ok)
          (Packed53.rangeSplit 1501
            (Packed53.rangeOne case3NBound_1500_ok)
            (Packed53.rangeOne case3NBound_1501_ok))))
      (Packed53.rangeSplit 1505
        (Packed53.rangeSplit 1503
          (Packed53.rangeOne case3NBound_1502_ok)
          (Packed53.rangeSplit 1504
            (Packed53.rangeOne case3NBound_1503_ok)
            (Packed53.rangeOne case3NBound_1504_ok)))
        (Packed53.rangeSplit 1506
          (Packed53.rangeOne case3NBound_1505_ok)
          (Packed53.rangeSplit 1507
            (Packed53.rangeOne case3NBound_1506_ok)
            (Packed53.rangeOne case3NBound_1507_ok)))))
    (Packed53.rangeSplit 1514
      (Packed53.rangeSplit 1511
        (Packed53.rangeSplit 1509
          (Packed53.rangeOne case3NBound_1508_ok)
          (Packed53.rangeSplit 1510
            (Packed53.rangeOne case3NBound_1509_ok)
            (Packed53.rangeOne case3NBound_1510_ok)))
        (Packed53.rangeSplit 1512
          (Packed53.rangeOne case3NBound_1511_ok)
          (Packed53.rangeSplit 1513
            (Packed53.rangeOne case3NBound_1512_ok)
            (Packed53.rangeOne case3NBound_1513_ok))))
      (Packed53.rangeSplit 1517
        (Packed53.rangeSplit 1515
          (Packed53.rangeOne case3NBound_1514_ok)
          (Packed53.rangeSplit 1516
            (Packed53.rangeOne case3NBound_1515_ok)
            (Packed53.rangeOne case3NBound_1516_ok)))
        (Packed53.rangeSplit 1518
          (Packed53.rangeOne case3NBound_1517_ok)
          (Packed53.rangeSplit 1519
            (Packed53.rangeOne case3NBound_1518_ok)
            (Packed53.rangeOne case3NBound_1519_ok))))))

theorem case3MRow_bind_c46 (i : ℕ) (h1 : 1496 ≤ i) (h2 : i < 1520) :
    case3MRows_46.getD (i - 1496) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1508
    (Packed53.rangeSplit 1502
      (Packed53.rangeSplit 1499
        (Packed53.rangeSplit 1497
          (Packed53.rangeOne case3MRow_1496_bind)
          (Packed53.rangeSplit 1498
            (Packed53.rangeOne case3MRow_1497_bind)
            (Packed53.rangeOne case3MRow_1498_bind)))
        (Packed53.rangeSplit 1500
          (Packed53.rangeOne case3MRow_1499_bind)
          (Packed53.rangeSplit 1501
            (Packed53.rangeOne case3MRow_1500_bind)
            (Packed53.rangeOne case3MRow_1501_bind))))
      (Packed53.rangeSplit 1505
        (Packed53.rangeSplit 1503
          (Packed53.rangeOne case3MRow_1502_bind)
          (Packed53.rangeSplit 1504
            (Packed53.rangeOne case3MRow_1503_bind)
            (Packed53.rangeOne case3MRow_1504_bind)))
        (Packed53.rangeSplit 1506
          (Packed53.rangeOne case3MRow_1505_bind)
          (Packed53.rangeSplit 1507
            (Packed53.rangeOne case3MRow_1506_bind)
            (Packed53.rangeOne case3MRow_1507_bind)))))
    (Packed53.rangeSplit 1514
      (Packed53.rangeSplit 1511
        (Packed53.rangeSplit 1509
          (Packed53.rangeOne case3MRow_1508_bind)
          (Packed53.rangeSplit 1510
            (Packed53.rangeOne case3MRow_1509_bind)
            (Packed53.rangeOne case3MRow_1510_bind)))
        (Packed53.rangeSplit 1512
          (Packed53.rangeOne case3MRow_1511_bind)
          (Packed53.rangeSplit 1513
            (Packed53.rangeOne case3MRow_1512_bind)
            (Packed53.rangeOne case3MRow_1513_bind))))
      (Packed53.rangeSplit 1517
        (Packed53.rangeSplit 1515
          (Packed53.rangeOne case3MRow_1514_bind)
          (Packed53.rangeSplit 1516
            (Packed53.rangeOne case3MRow_1515_bind)
            (Packed53.rangeOne case3MRow_1516_bind)))
        (Packed53.rangeSplit 1518
          (Packed53.rangeOne case3MRow_1517_bind)
          (Packed53.rangeSplit 1519
            (Packed53.rangeOne case3MRow_1518_bind)
            (Packed53.rangeOne case3MRow_1519_bind))))))

theorem case3Row_ok_c46 (i : ℕ) (h1 : 1496 ≤ i) (h2 : i < 1520) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_46.getD (i - 1496) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1508
    (Packed53.rangeSplit 1502
      (Packed53.rangeSplit 1499
        (Packed53.rangeSplit 1497
          (Packed53.rangeOne case3Row_1496_ok)
          (Packed53.rangeSplit 1498
            (Packed53.rangeOne case3Row_1497_ok)
            (Packed53.rangeOne case3Row_1498_ok)))
        (Packed53.rangeSplit 1500
          (Packed53.rangeOne case3Row_1499_ok)
          (Packed53.rangeSplit 1501
            (Packed53.rangeOne case3Row_1500_ok)
            (Packed53.rangeOne case3Row_1501_ok))))
      (Packed53.rangeSplit 1505
        (Packed53.rangeSplit 1503
          (Packed53.rangeOne case3Row_1502_ok)
          (Packed53.rangeSplit 1504
            (Packed53.rangeOne case3Row_1503_ok)
            (Packed53.rangeOne case3Row_1504_ok)))
        (Packed53.rangeSplit 1506
          (Packed53.rangeOne case3Row_1505_ok)
          (Packed53.rangeSplit 1507
            (Packed53.rangeOne case3Row_1506_ok)
            (Packed53.rangeOne case3Row_1507_ok)))))
    (Packed53.rangeSplit 1514
      (Packed53.rangeSplit 1511
        (Packed53.rangeSplit 1509
          (Packed53.rangeOne case3Row_1508_ok)
          (Packed53.rangeSplit 1510
            (Packed53.rangeOne case3Row_1509_ok)
            (Packed53.rangeOne case3Row_1510_ok)))
        (Packed53.rangeSplit 1512
          (Packed53.rangeOne case3Row_1511_ok)
          (Packed53.rangeSplit 1513
            (Packed53.rangeOne case3Row_1512_ok)
            (Packed53.rangeOne case3Row_1513_ok))))
      (Packed53.rangeSplit 1517
        (Packed53.rangeSplit 1515
          (Packed53.rangeOne case3Row_1514_ok)
          (Packed53.rangeSplit 1516
            (Packed53.rangeOne case3Row_1515_ok)
            (Packed53.rangeOne case3Row_1516_ok)))
        (Packed53.rangeSplit 1518
          (Packed53.rangeOne case3Row_1517_ok)
          (Packed53.rangeSplit 1519
            (Packed53.rangeOne case3Row_1518_ok)
            (Packed53.rangeOne case3Row_1519_ok))))))

end Conjectures.Erdos.P931
