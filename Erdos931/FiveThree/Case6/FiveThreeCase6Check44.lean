module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_1510 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1510 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1510_bind : case6MRow_1510 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1510 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1510_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1510 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1510_ok : checkLimbsB 32 4294967296 1009 1601 1510 0 (spComb 0 case6MRow_1510 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1511 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1511 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1511_bind : case6MRow_1511 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1511 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1511_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1511 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1511_ok : checkLimbsB 32 4294967296 1009 1601 1511 0 (spComb 0 case6MRow_1511 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1512 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1512 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1512_bind : case6MRow_1512 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1512 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1512_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1512 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1512_ok : checkLimbsB 32 4294967296 1009 1601 1512 0 (spComb 0 case6MRow_1512 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1513 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1513 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1513_bind : case6MRow_1513 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1513 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1513_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1513 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1513_ok : checkLimbsB 32 4294967296 1009 1601 1513 0 (spComb 0 case6MRow_1513 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1514 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1514 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1514_bind : case6MRow_1514 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1514 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1514_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1514 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1514_ok : checkLimbsB 32 4294967296 1009 1601 1514 0 (spComb 0 case6MRow_1514 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1515 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1515 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1515_bind : case6MRow_1515 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1515 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1515_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1515 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1515_ok : checkLimbsB 32 4294967296 1009 1601 1515 0 (spComb 0 case6MRow_1515 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1516 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1516 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1516_bind : case6MRow_1516 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1516 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1516_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1516 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1516_ok : checkLimbsB 32 4294967296 1009 1601 1516 0 (spComb 0 case6MRow_1516 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1517 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1517 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1517_bind : case6MRow_1517 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1517 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1517_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1517 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1517_ok : checkLimbsB 32 4294967296 1009 1601 1517 0 (spComb 0 case6MRow_1517 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1518 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1518 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1518_bind : case6MRow_1518 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1518 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1518_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1518 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1518_ok : checkLimbsB 32 4294967296 1009 1601 1518 0 (spComb 0 case6MRow_1518 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1519 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1519 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1519_bind : case6MRow_1519 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1519 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1519_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1519 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1519_ok : checkLimbsB 32 4294967296 1009 1601 1519 0 (spComb 0 case6MRow_1519 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1520 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1520 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1520_bind : case6MRow_1520 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1520 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1520_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1520 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1520_ok : checkLimbsB 32 4294967296 1009 1601 1520 0 (spComb 0 case6MRow_1520 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1521 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1521 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1521_bind : case6MRow_1521 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1521 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1521_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1521 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1521_ok : checkLimbsB 32 4294967296 1009 1601 1521 0 (spComb 0 case6MRow_1521 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1522 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1522 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1522_bind : case6MRow_1522 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1522 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1522_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1522 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1522_ok : checkLimbsB 32 4294967296 1009 1601 1522 0 (spComb 0 case6MRow_1522 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1523 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1523 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1523_bind : case6MRow_1523 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1523 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1523_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1523 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1523_ok : checkLimbsB 32 4294967296 1009 1601 1523 0 (spComb 0 case6MRow_1523 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1524 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1524 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1524_bind : case6MRow_1524 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1524 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1524_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1524 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1524_ok : checkLimbsB 32 4294967296 1009 1601 1524 0 (spComb 0 case6MRow_1524 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1525 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1525 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1525_bind : case6MRow_1525 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1525 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1525_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1525 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1525_ok : checkLimbsB 32 4294967296 1009 1601 1525 0 (spComb 0 case6MRow_1525 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1526 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1526 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1526_bind : case6MRow_1526 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1526 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1526_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1526 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1526_ok : checkLimbsB 32 4294967296 1009 1601 1526 0 (spComb 0 case6MRow_1526 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1527 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1527 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1527_bind : case6MRow_1527 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1527 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1527_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1527 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1527_ok : checkLimbsB 32 4294967296 1009 1601 1527 0 (spComb 0 case6MRow_1527 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1528 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1528 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1528_bind : case6MRow_1528 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1528 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1528_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1528 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1528_ok : checkLimbsB 32 4294967296 1009 1601 1528 0 (spComb 0 case6MRow_1528 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1529 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1529 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1529_bind : case6MRow_1529 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1529 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1529_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1529 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1529_ok : checkLimbsB 32 4294967296 1009 1601 1529 0 (spComb 0 case6MRow_1529 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1530 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1530 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1530_bind : case6MRow_1530 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1530 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1530_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1530 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1530_ok : checkLimbsB 32 4294967296 1009 1601 1530 0 (spComb 0 case6MRow_1530 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1531 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1531 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1531_bind : case6MRow_1531 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1531 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1531_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1531 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1531_ok : checkLimbsB 32 4294967296 1009 1601 1531 0 (spComb 0 case6MRow_1531 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1532 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1532 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1532_bind : case6MRow_1532 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1532 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1532_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1532 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1532_ok : checkLimbsB 32 4294967296 1009 1601 1532 0 (spComb 0 case6MRow_1532 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1533 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1533 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1533_bind : case6MRow_1533 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1533 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1533_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1533 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1533_ok : checkLimbsB 32 4294967296 1009 1601 1533 0 (spComb 0 case6MRow_1533 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1534 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1534 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1534_bind : case6MRow_1534 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1534 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1534_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1534 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1534_ok : checkLimbsB 32 4294967296 1009 1601 1534 0 (spComb 0 case6MRow_1534 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1535 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1535 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1535_bind : case6MRow_1535 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1535 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1535_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1535 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1535_ok : checkLimbsB 32 4294967296 1009 1601 1535 0 (spComb 0 case6MRow_1535 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1536 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1536 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1536_bind : case6MRow_1536 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1536 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1536_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1536 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1536_ok : checkLimbsB 32 4294967296 1009 1601 1536 0 (spComb 0 case6MRow_1536 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1537 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1537 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1537_bind : case6MRow_1537 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1537 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1537_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1537 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1537_ok : checkLimbsB 32 4294967296 1009 1601 1537 0 (spComb 0 case6MRow_1537 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1538 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1538 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1538_bind : case6MRow_1538 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1538 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1538_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1538 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1538_ok : checkLimbsB 32 4294967296 1009 1601 1538 0 (spComb 0 case6MRow_1538 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1539 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1539 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1539_bind : case6MRow_1539 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1539 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1539_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1539 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1539_ok : checkLimbsB 32 4294967296 1009 1601 1539 0 (spComb 0 case6MRow_1539 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1540 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1540 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1540_bind : case6MRow_1540 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1540 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1540_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1540 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1540_ok : checkLimbsB 32 4294967296 1009 1601 1540 0 (spComb 0 case6MRow_1540 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1541 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1541 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1541_bind : case6MRow_1541 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1541 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1541_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1541 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1541_ok : checkLimbsB 32 4294967296 1009 1601 1541 0 (spComb 0 case6MRow_1541 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_44 : List (List ℕ) := [
  case6MRow_1510, case6MRow_1511, case6MRow_1512, case6MRow_1513, case6MRow_1514, case6MRow_1515, case6MRow_1516, case6MRow_1517,
  case6MRow_1518, case6MRow_1519, case6MRow_1520, case6MRow_1521, case6MRow_1522, case6MRow_1523, case6MRow_1524, case6MRow_1525,
  case6MRow_1526, case6MRow_1527, case6MRow_1528, case6MRow_1529, case6MRow_1530, case6MRow_1531, case6MRow_1532, case6MRow_1533,
  case6MRow_1534, case6MRow_1535, case6MRow_1536, case6MRow_1537, case6MRow_1538, case6MRow_1539, case6MRow_1540, case6MRow_1541
]
theorem case6MRows_44_len : case6MRows_44.length = 32 := by simp only [case6MRows_44, List.length_cons, List.length_nil]

theorem case6NBound_c44 (i : ℕ) (h1 : 1510 ≤ i) (h2 : i < 1542) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1526
    (Packed53.rangeSplit 1518
      (Packed53.rangeSplit 1514
        (Packed53.rangeSplit 1512
          (Packed53.rangeSplit 1511
            (Packed53.rangeOne case6NBound_1510_ok)
            (Packed53.rangeOne case6NBound_1511_ok))
          (Packed53.rangeSplit 1513
            (Packed53.rangeOne case6NBound_1512_ok)
            (Packed53.rangeOne case6NBound_1513_ok)))
        (Packed53.rangeSplit 1516
          (Packed53.rangeSplit 1515
            (Packed53.rangeOne case6NBound_1514_ok)
            (Packed53.rangeOne case6NBound_1515_ok))
          (Packed53.rangeSplit 1517
            (Packed53.rangeOne case6NBound_1516_ok)
            (Packed53.rangeOne case6NBound_1517_ok))))
      (Packed53.rangeSplit 1522
        (Packed53.rangeSplit 1520
          (Packed53.rangeSplit 1519
            (Packed53.rangeOne case6NBound_1518_ok)
            (Packed53.rangeOne case6NBound_1519_ok))
          (Packed53.rangeSplit 1521
            (Packed53.rangeOne case6NBound_1520_ok)
            (Packed53.rangeOne case6NBound_1521_ok)))
        (Packed53.rangeSplit 1524
          (Packed53.rangeSplit 1523
            (Packed53.rangeOne case6NBound_1522_ok)
            (Packed53.rangeOne case6NBound_1523_ok))
          (Packed53.rangeSplit 1525
            (Packed53.rangeOne case6NBound_1524_ok)
            (Packed53.rangeOne case6NBound_1525_ok)))))
    (Packed53.rangeSplit 1534
      (Packed53.rangeSplit 1530
        (Packed53.rangeSplit 1528
          (Packed53.rangeSplit 1527
            (Packed53.rangeOne case6NBound_1526_ok)
            (Packed53.rangeOne case6NBound_1527_ok))
          (Packed53.rangeSplit 1529
            (Packed53.rangeOne case6NBound_1528_ok)
            (Packed53.rangeOne case6NBound_1529_ok)))
        (Packed53.rangeSplit 1532
          (Packed53.rangeSplit 1531
            (Packed53.rangeOne case6NBound_1530_ok)
            (Packed53.rangeOne case6NBound_1531_ok))
          (Packed53.rangeSplit 1533
            (Packed53.rangeOne case6NBound_1532_ok)
            (Packed53.rangeOne case6NBound_1533_ok))))
      (Packed53.rangeSplit 1538
        (Packed53.rangeSplit 1536
          (Packed53.rangeSplit 1535
            (Packed53.rangeOne case6NBound_1534_ok)
            (Packed53.rangeOne case6NBound_1535_ok))
          (Packed53.rangeSplit 1537
            (Packed53.rangeOne case6NBound_1536_ok)
            (Packed53.rangeOne case6NBound_1537_ok)))
        (Packed53.rangeSplit 1540
          (Packed53.rangeSplit 1539
            (Packed53.rangeOne case6NBound_1538_ok)
            (Packed53.rangeOne case6NBound_1539_ok))
          (Packed53.rangeSplit 1541
            (Packed53.rangeOne case6NBound_1540_ok)
            (Packed53.rangeOne case6NBound_1541_ok))))))

theorem case6MRow_bind_c44 (i : ℕ) (h1 : 1510 ≤ i) (h2 : i < 1542) :
    case6MRows_44.getD (i - 1510) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1526
    (Packed53.rangeSplit 1518
      (Packed53.rangeSplit 1514
        (Packed53.rangeSplit 1512
          (Packed53.rangeSplit 1511
            (Packed53.rangeOne case6MRow_1510_bind)
            (Packed53.rangeOne case6MRow_1511_bind))
          (Packed53.rangeSplit 1513
            (Packed53.rangeOne case6MRow_1512_bind)
            (Packed53.rangeOne case6MRow_1513_bind)))
        (Packed53.rangeSplit 1516
          (Packed53.rangeSplit 1515
            (Packed53.rangeOne case6MRow_1514_bind)
            (Packed53.rangeOne case6MRow_1515_bind))
          (Packed53.rangeSplit 1517
            (Packed53.rangeOne case6MRow_1516_bind)
            (Packed53.rangeOne case6MRow_1517_bind))))
      (Packed53.rangeSplit 1522
        (Packed53.rangeSplit 1520
          (Packed53.rangeSplit 1519
            (Packed53.rangeOne case6MRow_1518_bind)
            (Packed53.rangeOne case6MRow_1519_bind))
          (Packed53.rangeSplit 1521
            (Packed53.rangeOne case6MRow_1520_bind)
            (Packed53.rangeOne case6MRow_1521_bind)))
        (Packed53.rangeSplit 1524
          (Packed53.rangeSplit 1523
            (Packed53.rangeOne case6MRow_1522_bind)
            (Packed53.rangeOne case6MRow_1523_bind))
          (Packed53.rangeSplit 1525
            (Packed53.rangeOne case6MRow_1524_bind)
            (Packed53.rangeOne case6MRow_1525_bind)))))
    (Packed53.rangeSplit 1534
      (Packed53.rangeSplit 1530
        (Packed53.rangeSplit 1528
          (Packed53.rangeSplit 1527
            (Packed53.rangeOne case6MRow_1526_bind)
            (Packed53.rangeOne case6MRow_1527_bind))
          (Packed53.rangeSplit 1529
            (Packed53.rangeOne case6MRow_1528_bind)
            (Packed53.rangeOne case6MRow_1529_bind)))
        (Packed53.rangeSplit 1532
          (Packed53.rangeSplit 1531
            (Packed53.rangeOne case6MRow_1530_bind)
            (Packed53.rangeOne case6MRow_1531_bind))
          (Packed53.rangeSplit 1533
            (Packed53.rangeOne case6MRow_1532_bind)
            (Packed53.rangeOne case6MRow_1533_bind))))
      (Packed53.rangeSplit 1538
        (Packed53.rangeSplit 1536
          (Packed53.rangeSplit 1535
            (Packed53.rangeOne case6MRow_1534_bind)
            (Packed53.rangeOne case6MRow_1535_bind))
          (Packed53.rangeSplit 1537
            (Packed53.rangeOne case6MRow_1536_bind)
            (Packed53.rangeOne case6MRow_1537_bind)))
        (Packed53.rangeSplit 1540
          (Packed53.rangeSplit 1539
            (Packed53.rangeOne case6MRow_1538_bind)
            (Packed53.rangeOne case6MRow_1539_bind))
          (Packed53.rangeSplit 1541
            (Packed53.rangeOne case6MRow_1540_bind)
            (Packed53.rangeOne case6MRow_1541_bind))))))

theorem case6Row_ok_c44 (i : ℕ) (h1 : 1510 ≤ i) (h2 : i < 1542) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_44.getD (i - 1510) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1526
    (Packed53.rangeSplit 1518
      (Packed53.rangeSplit 1514
        (Packed53.rangeSplit 1512
          (Packed53.rangeSplit 1511
            (Packed53.rangeOne case6Row_1510_ok)
            (Packed53.rangeOne case6Row_1511_ok))
          (Packed53.rangeSplit 1513
            (Packed53.rangeOne case6Row_1512_ok)
            (Packed53.rangeOne case6Row_1513_ok)))
        (Packed53.rangeSplit 1516
          (Packed53.rangeSplit 1515
            (Packed53.rangeOne case6Row_1514_ok)
            (Packed53.rangeOne case6Row_1515_ok))
          (Packed53.rangeSplit 1517
            (Packed53.rangeOne case6Row_1516_ok)
            (Packed53.rangeOne case6Row_1517_ok))))
      (Packed53.rangeSplit 1522
        (Packed53.rangeSplit 1520
          (Packed53.rangeSplit 1519
            (Packed53.rangeOne case6Row_1518_ok)
            (Packed53.rangeOne case6Row_1519_ok))
          (Packed53.rangeSplit 1521
            (Packed53.rangeOne case6Row_1520_ok)
            (Packed53.rangeOne case6Row_1521_ok)))
        (Packed53.rangeSplit 1524
          (Packed53.rangeSplit 1523
            (Packed53.rangeOne case6Row_1522_ok)
            (Packed53.rangeOne case6Row_1523_ok))
          (Packed53.rangeSplit 1525
            (Packed53.rangeOne case6Row_1524_ok)
            (Packed53.rangeOne case6Row_1525_ok)))))
    (Packed53.rangeSplit 1534
      (Packed53.rangeSplit 1530
        (Packed53.rangeSplit 1528
          (Packed53.rangeSplit 1527
            (Packed53.rangeOne case6Row_1526_ok)
            (Packed53.rangeOne case6Row_1527_ok))
          (Packed53.rangeSplit 1529
            (Packed53.rangeOne case6Row_1528_ok)
            (Packed53.rangeOne case6Row_1529_ok)))
        (Packed53.rangeSplit 1532
          (Packed53.rangeSplit 1531
            (Packed53.rangeOne case6Row_1530_ok)
            (Packed53.rangeOne case6Row_1531_ok))
          (Packed53.rangeSplit 1533
            (Packed53.rangeOne case6Row_1532_ok)
            (Packed53.rangeOne case6Row_1533_ok))))
      (Packed53.rangeSplit 1538
        (Packed53.rangeSplit 1536
          (Packed53.rangeSplit 1535
            (Packed53.rangeOne case6Row_1534_ok)
            (Packed53.rangeOne case6Row_1535_ok))
          (Packed53.rangeSplit 1537
            (Packed53.rangeOne case6Row_1536_ok)
            (Packed53.rangeOne case6Row_1537_ok)))
        (Packed53.rangeSplit 1540
          (Packed53.rangeSplit 1539
            (Packed53.rangeOne case6Row_1538_ok)
            (Packed53.rangeOne case6Row_1539_ok))
          (Packed53.rangeSplit 1541
            (Packed53.rangeOne case6Row_1540_ok)
            (Packed53.rangeOne case6Row_1541_ok))))))

end Conjectures.Erdos.P931
