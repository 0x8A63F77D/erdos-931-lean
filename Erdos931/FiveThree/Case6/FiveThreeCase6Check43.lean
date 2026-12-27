module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_1482 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1482 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1482_bind : case6MRow_1482 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1482 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1482_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1482 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1482_ok : checkLimbsB 32 4294967296 1009 1601 1482 0 (spComb 0 case6MRow_1482 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1483 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1483 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1483_bind : case6MRow_1483 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1483 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1483_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1483 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1483_ok : checkLimbsB 32 4294967296 1009 1601 1483 0 (spComb 0 case6MRow_1483 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1484 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1484 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1484_bind : case6MRow_1484 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1484 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1484_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1484 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1484_ok : checkLimbsB 32 4294967296 1009 1601 1484 0 (spComb 0 case6MRow_1484 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1485 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1485 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1485_bind : case6MRow_1485 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1485 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1485_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1485 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1485_ok : checkLimbsB 32 4294967296 1009 1601 1485 0 (spComb 0 case6MRow_1485 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1486 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1486 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1486_bind : case6MRow_1486 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1486 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1486_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1486 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1486_ok : checkLimbsB 32 4294967296 1009 1601 1486 0 (spComb 0 case6MRow_1486 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1487 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1487 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1487_bind : case6MRow_1487 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1487 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1487_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1487 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1487_ok : checkLimbsB 32 4294967296 1009 1601 1487 0 (spComb 0 case6MRow_1487 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1488 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1488 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1488_bind : case6MRow_1488 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1488 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1488_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1488 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1488_ok : checkLimbsB 32 4294967296 1009 1601 1488 0 (spComb 0 case6MRow_1488 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1489 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1489 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1489_bind : case6MRow_1489 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1489 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1489_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1489 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1489_ok : checkLimbsB 32 4294967296 1009 1601 1489 0 (spComb 0 case6MRow_1489 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1490 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1490 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1490_bind : case6MRow_1490 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1490 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1490_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1490 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1490_ok : checkLimbsB 32 4294967296 1009 1601 1490 0 (spComb 0 case6MRow_1490 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1491 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1491 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1491_bind : case6MRow_1491 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1491 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1491_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1491 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1491_ok : checkLimbsB 32 4294967296 1009 1601 1491 0 (spComb 0 case6MRow_1491 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1492 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1492 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1492_bind : case6MRow_1492 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1492 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1492_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1492 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1492_ok : checkLimbsB 32 4294967296 1009 1601 1492 0 (spComb 0 case6MRow_1492 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1493 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1493 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1493_bind : case6MRow_1493 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1493 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1493_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1493 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1493_ok : checkLimbsB 32 4294967296 1009 1601 1493 0 (spComb 0 case6MRow_1493 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1494 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1494 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1494_bind : case6MRow_1494 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1494 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1494_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1494 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1494_ok : checkLimbsB 32 4294967296 1009 1601 1494 0 (spComb 0 case6MRow_1494 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1495 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1495 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1495_bind : case6MRow_1495 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1495 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1495_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1495 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1495_ok : checkLimbsB 32 4294967296 1009 1601 1495 0 (spComb 0 case6MRow_1495 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1496 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1496 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1496_bind : case6MRow_1496 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1496 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1496_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1496 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1496_ok : checkLimbsB 32 4294967296 1009 1601 1496 0 (spComb 0 case6MRow_1496 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1497 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1497 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1497_bind : case6MRow_1497 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1497 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1497_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1497 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1497_ok : checkLimbsB 32 4294967296 1009 1601 1497 0 (spComb 0 case6MRow_1497 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1498 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1498 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1498_bind : case6MRow_1498 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1498 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1498_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1498 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1498_ok : checkLimbsB 32 4294967296 1009 1601 1498 0 (spComb 0 case6MRow_1498 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1499 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1499 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1499_bind : case6MRow_1499 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1499 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1499_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1499 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1499_ok : checkLimbsB 32 4294967296 1009 1601 1499 0 (spComb 0 case6MRow_1499 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1500 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1500 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1500_bind : case6MRow_1500 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1500 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1500_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1500 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1500_ok : checkLimbsB 32 4294967296 1009 1601 1500 0 (spComb 0 case6MRow_1500 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1501 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1501 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1501_bind : case6MRow_1501 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1501 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1501_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1501 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1501_ok : checkLimbsB 32 4294967296 1009 1601 1501 0 (spComb 0 case6MRow_1501 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1502 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1502 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1502_bind : case6MRow_1502 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1502 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1502_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1502 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1502_ok : checkLimbsB 32 4294967296 1009 1601 1502 0 (spComb 0 case6MRow_1502 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1503 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1503 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1503_bind : case6MRow_1503 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1503 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1503_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1503 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1503_ok : checkLimbsB 32 4294967296 1009 1601 1503 0 (spComb 0 case6MRow_1503 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1504 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1504 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1504_bind : case6MRow_1504 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1504 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1504_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1504 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1504_ok : checkLimbsB 32 4294967296 1009 1601 1504 0 (spComb 0 case6MRow_1504 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1505 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1505 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1505_bind : case6MRow_1505 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1505 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1505_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1505 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1505_ok : checkLimbsB 32 4294967296 1009 1601 1505 0 (spComb 0 case6MRow_1505 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1506 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1506 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1506_bind : case6MRow_1506 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1506 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1506_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1506 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1506_ok : checkLimbsB 32 4294967296 1009 1601 1506 0 (spComb 0 case6MRow_1506 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1507 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1507 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1507_bind : case6MRow_1507 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1507 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1507_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1507 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1507_ok : checkLimbsB 32 4294967296 1009 1601 1507 0 (spComb 0 case6MRow_1507 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1508 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1508 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1508_bind : case6MRow_1508 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1508 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1508_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1508 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1508_ok : checkLimbsB 32 4294967296 1009 1601 1508 0 (spComb 0 case6MRow_1508 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1509 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1509 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1509_bind : case6MRow_1509 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1509 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1509_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1509 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1509_ok : checkLimbsB 32 4294967296 1009 1601 1509 0 (spComb 0 case6MRow_1509 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_43 : List (List ℕ) := [
  case6MRow_1482, case6MRow_1483, case6MRow_1484, case6MRow_1485, case6MRow_1486, case6MRow_1487, case6MRow_1488, case6MRow_1489,
  case6MRow_1490, case6MRow_1491, case6MRow_1492, case6MRow_1493, case6MRow_1494, case6MRow_1495, case6MRow_1496, case6MRow_1497,
  case6MRow_1498, case6MRow_1499, case6MRow_1500, case6MRow_1501, case6MRow_1502, case6MRow_1503, case6MRow_1504, case6MRow_1505,
  case6MRow_1506, case6MRow_1507, case6MRow_1508, case6MRow_1509
]
theorem case6MRows_43_len : case6MRows_43.length = 28 := by simp only [case6MRows_43, List.length_cons, List.length_nil]

theorem case6NBound_c43 (i : ℕ) (h1 : 1482 ≤ i) (h2 : i < 1510) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1496
    (Packed53.rangeSplit 1489
      (Packed53.rangeSplit 1485
        (Packed53.rangeSplit 1483
          (Packed53.rangeOne case6NBound_1482_ok)
          (Packed53.rangeSplit 1484
            (Packed53.rangeOne case6NBound_1483_ok)
            (Packed53.rangeOne case6NBound_1484_ok)))
        (Packed53.rangeSplit 1487
          (Packed53.rangeSplit 1486
            (Packed53.rangeOne case6NBound_1485_ok)
            (Packed53.rangeOne case6NBound_1486_ok))
          (Packed53.rangeSplit 1488
            (Packed53.rangeOne case6NBound_1487_ok)
            (Packed53.rangeOne case6NBound_1488_ok))))
      (Packed53.rangeSplit 1492
        (Packed53.rangeSplit 1490
          (Packed53.rangeOne case6NBound_1489_ok)
          (Packed53.rangeSplit 1491
            (Packed53.rangeOne case6NBound_1490_ok)
            (Packed53.rangeOne case6NBound_1491_ok)))
        (Packed53.rangeSplit 1494
          (Packed53.rangeSplit 1493
            (Packed53.rangeOne case6NBound_1492_ok)
            (Packed53.rangeOne case6NBound_1493_ok))
          (Packed53.rangeSplit 1495
            (Packed53.rangeOne case6NBound_1494_ok)
            (Packed53.rangeOne case6NBound_1495_ok)))))
    (Packed53.rangeSplit 1503
      (Packed53.rangeSplit 1499
        (Packed53.rangeSplit 1497
          (Packed53.rangeOne case6NBound_1496_ok)
          (Packed53.rangeSplit 1498
            (Packed53.rangeOne case6NBound_1497_ok)
            (Packed53.rangeOne case6NBound_1498_ok)))
        (Packed53.rangeSplit 1501
          (Packed53.rangeSplit 1500
            (Packed53.rangeOne case6NBound_1499_ok)
            (Packed53.rangeOne case6NBound_1500_ok))
          (Packed53.rangeSplit 1502
            (Packed53.rangeOne case6NBound_1501_ok)
            (Packed53.rangeOne case6NBound_1502_ok))))
      (Packed53.rangeSplit 1506
        (Packed53.rangeSplit 1504
          (Packed53.rangeOne case6NBound_1503_ok)
          (Packed53.rangeSplit 1505
            (Packed53.rangeOne case6NBound_1504_ok)
            (Packed53.rangeOne case6NBound_1505_ok)))
        (Packed53.rangeSplit 1508
          (Packed53.rangeSplit 1507
            (Packed53.rangeOne case6NBound_1506_ok)
            (Packed53.rangeOne case6NBound_1507_ok))
          (Packed53.rangeSplit 1509
            (Packed53.rangeOne case6NBound_1508_ok)
            (Packed53.rangeOne case6NBound_1509_ok))))))

theorem case6MRow_bind_c43 (i : ℕ) (h1 : 1482 ≤ i) (h2 : i < 1510) :
    case6MRows_43.getD (i - 1482) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1496
    (Packed53.rangeSplit 1489
      (Packed53.rangeSplit 1485
        (Packed53.rangeSplit 1483
          (Packed53.rangeOne case6MRow_1482_bind)
          (Packed53.rangeSplit 1484
            (Packed53.rangeOne case6MRow_1483_bind)
            (Packed53.rangeOne case6MRow_1484_bind)))
        (Packed53.rangeSplit 1487
          (Packed53.rangeSplit 1486
            (Packed53.rangeOne case6MRow_1485_bind)
            (Packed53.rangeOne case6MRow_1486_bind))
          (Packed53.rangeSplit 1488
            (Packed53.rangeOne case6MRow_1487_bind)
            (Packed53.rangeOne case6MRow_1488_bind))))
      (Packed53.rangeSplit 1492
        (Packed53.rangeSplit 1490
          (Packed53.rangeOne case6MRow_1489_bind)
          (Packed53.rangeSplit 1491
            (Packed53.rangeOne case6MRow_1490_bind)
            (Packed53.rangeOne case6MRow_1491_bind)))
        (Packed53.rangeSplit 1494
          (Packed53.rangeSplit 1493
            (Packed53.rangeOne case6MRow_1492_bind)
            (Packed53.rangeOne case6MRow_1493_bind))
          (Packed53.rangeSplit 1495
            (Packed53.rangeOne case6MRow_1494_bind)
            (Packed53.rangeOne case6MRow_1495_bind)))))
    (Packed53.rangeSplit 1503
      (Packed53.rangeSplit 1499
        (Packed53.rangeSplit 1497
          (Packed53.rangeOne case6MRow_1496_bind)
          (Packed53.rangeSplit 1498
            (Packed53.rangeOne case6MRow_1497_bind)
            (Packed53.rangeOne case6MRow_1498_bind)))
        (Packed53.rangeSplit 1501
          (Packed53.rangeSplit 1500
            (Packed53.rangeOne case6MRow_1499_bind)
            (Packed53.rangeOne case6MRow_1500_bind))
          (Packed53.rangeSplit 1502
            (Packed53.rangeOne case6MRow_1501_bind)
            (Packed53.rangeOne case6MRow_1502_bind))))
      (Packed53.rangeSplit 1506
        (Packed53.rangeSplit 1504
          (Packed53.rangeOne case6MRow_1503_bind)
          (Packed53.rangeSplit 1505
            (Packed53.rangeOne case6MRow_1504_bind)
            (Packed53.rangeOne case6MRow_1505_bind)))
        (Packed53.rangeSplit 1508
          (Packed53.rangeSplit 1507
            (Packed53.rangeOne case6MRow_1506_bind)
            (Packed53.rangeOne case6MRow_1507_bind))
          (Packed53.rangeSplit 1509
            (Packed53.rangeOne case6MRow_1508_bind)
            (Packed53.rangeOne case6MRow_1509_bind))))))

theorem case6Row_ok_c43 (i : ℕ) (h1 : 1482 ≤ i) (h2 : i < 1510) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_43.getD (i - 1482) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1496
    (Packed53.rangeSplit 1489
      (Packed53.rangeSplit 1485
        (Packed53.rangeSplit 1483
          (Packed53.rangeOne case6Row_1482_ok)
          (Packed53.rangeSplit 1484
            (Packed53.rangeOne case6Row_1483_ok)
            (Packed53.rangeOne case6Row_1484_ok)))
        (Packed53.rangeSplit 1487
          (Packed53.rangeSplit 1486
            (Packed53.rangeOne case6Row_1485_ok)
            (Packed53.rangeOne case6Row_1486_ok))
          (Packed53.rangeSplit 1488
            (Packed53.rangeOne case6Row_1487_ok)
            (Packed53.rangeOne case6Row_1488_ok))))
      (Packed53.rangeSplit 1492
        (Packed53.rangeSplit 1490
          (Packed53.rangeOne case6Row_1489_ok)
          (Packed53.rangeSplit 1491
            (Packed53.rangeOne case6Row_1490_ok)
            (Packed53.rangeOne case6Row_1491_ok)))
        (Packed53.rangeSplit 1494
          (Packed53.rangeSplit 1493
            (Packed53.rangeOne case6Row_1492_ok)
            (Packed53.rangeOne case6Row_1493_ok))
          (Packed53.rangeSplit 1495
            (Packed53.rangeOne case6Row_1494_ok)
            (Packed53.rangeOne case6Row_1495_ok)))))
    (Packed53.rangeSplit 1503
      (Packed53.rangeSplit 1499
        (Packed53.rangeSplit 1497
          (Packed53.rangeOne case6Row_1496_ok)
          (Packed53.rangeSplit 1498
            (Packed53.rangeOne case6Row_1497_ok)
            (Packed53.rangeOne case6Row_1498_ok)))
        (Packed53.rangeSplit 1501
          (Packed53.rangeSplit 1500
            (Packed53.rangeOne case6Row_1499_ok)
            (Packed53.rangeOne case6Row_1500_ok))
          (Packed53.rangeSplit 1502
            (Packed53.rangeOne case6Row_1501_ok)
            (Packed53.rangeOne case6Row_1502_ok))))
      (Packed53.rangeSplit 1506
        (Packed53.rangeSplit 1504
          (Packed53.rangeOne case6Row_1503_ok)
          (Packed53.rangeSplit 1505
            (Packed53.rangeOne case6Row_1504_ok)
            (Packed53.rangeOne case6Row_1505_ok)))
        (Packed53.rangeSplit 1508
          (Packed53.rangeSplit 1507
            (Packed53.rangeOne case6Row_1506_ok)
            (Packed53.rangeOne case6Row_1507_ok))
          (Packed53.rangeSplit 1509
            (Packed53.rangeOne case6Row_1508_ok)
            (Packed53.rangeOne case6Row_1509_ok))))))

end Conjectures.Erdos.P931
