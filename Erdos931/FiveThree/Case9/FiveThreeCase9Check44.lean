module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1481 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1481 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1481_bind : case9MRow_1481 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1481 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1481_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1481 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1481_ok : checkLimbsB 32 4294967296 1009 1919 1481 0 (spComb 0 case9MRow_1481 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1482 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1482 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1482_bind : case9MRow_1482 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1482 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1482_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1482 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1482_ok : checkLimbsB 32 4294967296 1009 1919 1482 0 (spComb 0 case9MRow_1482 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1483 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1483 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1483_bind : case9MRow_1483 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1483 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1483_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1483 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1483_ok : checkLimbsB 32 4294967296 1009 1919 1483 0 (spComb 0 case9MRow_1483 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1484 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1484 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1484_bind : case9MRow_1484 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1484 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1484_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1484 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1484_ok : checkLimbsB 32 4294967296 1009 1919 1484 0 (spComb 0 case9MRow_1484 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1485 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1485 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1485_bind : case9MRow_1485 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1485 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1485_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1485 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1485_ok : checkLimbsB 32 4294967296 1009 1919 1485 0 (spComb 0 case9MRow_1485 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1486 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1486 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1486_bind : case9MRow_1486 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1486 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1486_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1486 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1486_ok : checkLimbsB 32 4294967296 1009 1919 1486 0 (spComb 0 case9MRow_1486 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1487 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1487 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1487_bind : case9MRow_1487 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1487 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1487_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1487 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1487_ok : checkLimbsB 32 4294967296 1009 1919 1487 0 (spComb 0 case9MRow_1487 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1488 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1488 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1488_bind : case9MRow_1488 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1488 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1488_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1488 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1488_ok : checkLimbsB 32 4294967296 1009 1919 1488 0 (spComb 0 case9MRow_1488 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1489 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1489 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1489_bind : case9MRow_1489 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1489 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1489_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1489 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1489_ok : checkLimbsB 32 4294967296 1009 1919 1489 0 (spComb 0 case9MRow_1489 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1490 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1490 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1490_bind : case9MRow_1490 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1490 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1490_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1490 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1490_ok : checkLimbsB 32 4294967296 1009 1919 1490 0 (spComb 0 case9MRow_1490 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1491 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1491 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1491_bind : case9MRow_1491 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1491 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1491_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1491 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1491_ok : checkLimbsB 32 4294967296 1009 1919 1491 0 (spComb 0 case9MRow_1491 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1492 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1492 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1492_bind : case9MRow_1492 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1492 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1492_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1492 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1492_ok : checkLimbsB 32 4294967296 1009 1919 1492 0 (spComb 0 case9MRow_1492 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1493 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1493 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1493_bind : case9MRow_1493 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1493 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1493_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1493 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1493_ok : checkLimbsB 32 4294967296 1009 1919 1493 0 (spComb 0 case9MRow_1493 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1494 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1494 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1494_bind : case9MRow_1494 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1494 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1494_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1494 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1494_ok : checkLimbsB 32 4294967296 1009 1919 1494 0 (spComb 0 case9MRow_1494 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1495 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1495 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1495_bind : case9MRow_1495 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1495 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1495_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1495 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1495_ok : checkLimbsB 32 4294967296 1009 1919 1495 0 (spComb 0 case9MRow_1495 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1496 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1496 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1496_bind : case9MRow_1496 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1496 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1496_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1496 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1496_ok : checkLimbsB 32 4294967296 1009 1919 1496 0 (spComb 0 case9MRow_1496 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1497 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1497 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1497_bind : case9MRow_1497 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1497 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1497_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1497 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1497_ok : checkLimbsB 32 4294967296 1009 1919 1497 0 (spComb 0 case9MRow_1497 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1498 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1498 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1498_bind : case9MRow_1498 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1498 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1498_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1498 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1498_ok : checkLimbsB 32 4294967296 1009 1919 1498 0 (spComb 0 case9MRow_1498 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1499 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1499 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1499_bind : case9MRow_1499 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1499 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1499_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1499 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1499_ok : checkLimbsB 32 4294967296 1009 1919 1499 0 (spComb 0 case9MRow_1499 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1500 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1500 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1500_bind : case9MRow_1500 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1500 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1500_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1500 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1500_ok : checkLimbsB 32 4294967296 1009 1919 1500 0 (spComb 0 case9MRow_1500 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1501 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1501 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1501_bind : case9MRow_1501 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1501 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1501_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1501 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1501_ok : checkLimbsB 32 4294967296 1009 1919 1501 0 (spComb 0 case9MRow_1501 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1502 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1502 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1502_bind : case9MRow_1502 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1502 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1502_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1502 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1502_ok : checkLimbsB 32 4294967296 1009 1919 1502 0 (spComb 0 case9MRow_1502 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1503 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1503 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1503_bind : case9MRow_1503 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1503 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1503_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1503 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1503_ok : checkLimbsB 32 4294967296 1009 1919 1503 0 (spComb 0 case9MRow_1503 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1504 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1504 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1504_bind : case9MRow_1504 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1504 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1504_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1504 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1504_ok : checkLimbsB 32 4294967296 1009 1919 1504 0 (spComb 0 case9MRow_1504 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1505 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1505 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1505_bind : case9MRow_1505 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1505 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1505_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1505 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1505_ok : checkLimbsB 32 4294967296 1009 1919 1505 0 (spComb 0 case9MRow_1505 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1506 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1506 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1506_bind : case9MRow_1506 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1506 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1506_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1506 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1506_ok : checkLimbsB 32 4294967296 1009 1919 1506 0 (spComb 0 case9MRow_1506 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1507 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1507 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1507_bind : case9MRow_1507 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1507 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1507_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1507 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1507_ok : checkLimbsB 32 4294967296 1009 1919 1507 0 (spComb 0 case9MRow_1507 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1508 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1508 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1508_bind : case9MRow_1508 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1508 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1508_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1508 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1508_ok : checkLimbsB 32 4294967296 1009 1919 1508 0 (spComb 0 case9MRow_1508 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1509 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1509 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1509_bind : case9MRow_1509 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1509 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1509_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1509 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1509_ok : checkLimbsB 32 4294967296 1009 1919 1509 0 (spComb 0 case9MRow_1509 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1510 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1510 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1510_bind : case9MRow_1510 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1510 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1510_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1510 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1510_ok : checkLimbsB 32 4294967296 1009 1919 1510 0 (spComb 0 case9MRow_1510 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1511 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1511 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1511_bind : case9MRow_1511 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1511 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1511_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1511 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1511_ok : checkLimbsB 32 4294967296 1009 1919 1511 0 (spComb 0 case9MRow_1511 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1512 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1512 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1512_bind : case9MRow_1512 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1512 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1512_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1512 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1512_ok : checkLimbsB 32 4294967296 1009 1919 1512 0 (spComb 0 case9MRow_1512 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1513 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1513 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1513_bind : case9MRow_1513 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1513 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1513_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1513 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1513_ok : checkLimbsB 32 4294967296 1009 1919 1513 0 (spComb 0 case9MRow_1513 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1514 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1514 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1514_bind : case9MRow_1514 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1514 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1514_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1514 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1514_ok : checkLimbsB 32 4294967296 1009 1919 1514 0 (spComb 0 case9MRow_1514 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1515 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1515 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1515_bind : case9MRow_1515 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1515 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1515_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1515 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1515_ok : checkLimbsB 32 4294967296 1009 1919 1515 0 (spComb 0 case9MRow_1515 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1516 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1516 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1516_bind : case9MRow_1516 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1516 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1516_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1516 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1516_ok : checkLimbsB 32 4294967296 1009 1919 1516 0 (spComb 0 case9MRow_1516 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1517 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1517 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1517_bind : case9MRow_1517 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1517 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1517_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1517 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1517_ok : checkLimbsB 32 4294967296 1009 1919 1517 0 (spComb 0 case9MRow_1517 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1518 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1518 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1518_bind : case9MRow_1518 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1518 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1518_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1518 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1518_ok : checkLimbsB 32 4294967296 1009 1919 1518 0 (spComb 0 case9MRow_1518 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1519 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1519 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1519_bind : case9MRow_1519 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1519 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1519_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1519 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1519_ok : checkLimbsB 32 4294967296 1009 1919 1519 0 (spComb 0 case9MRow_1519 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1520 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1520 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1520_bind : case9MRow_1520 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1520 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1520_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1520 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1520_ok : checkLimbsB 32 4294967296 1009 1919 1520 0 (spComb 0 case9MRow_1520 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1521 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1521 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1521_bind : case9MRow_1521 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1521 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1521_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1521 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1521_ok : checkLimbsB 32 4294967296 1009 1919 1521 0 (spComb 0 case9MRow_1521 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1522 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1522 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1522_bind : case9MRow_1522 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1522 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1522_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1522 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1522_ok : checkLimbsB 32 4294967296 1009 1919 1522 0 (spComb 0 case9MRow_1522 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1523 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1523 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1523_bind : case9MRow_1523 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1523 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1523_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1523 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1523_ok : checkLimbsB 32 4294967296 1009 1919 1523 0 (spComb 0 case9MRow_1523 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1524 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1524 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1524_bind : case9MRow_1524 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1524 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1524_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1524 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1524_ok : checkLimbsB 32 4294967296 1009 1919 1524 0 (spComb 0 case9MRow_1524 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1525 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1525 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1525_bind : case9MRow_1525 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1525 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1525_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1525 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1525_ok : checkLimbsB 32 4294967296 1009 1919 1525 0 (spComb 0 case9MRow_1525 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
