module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_1505 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1505 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1505_bind : case7MRow_1505 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1505 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1505_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1505 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1505_ok : checkLimbsB 32 4294967296 1009 1601 1505 0 (spComb 0 case7MRow_1505 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1506 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1506 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1506_bind : case7MRow_1506 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1506 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1506_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1506 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1506_ok : checkLimbsB 32 4294967296 1009 1601 1506 0 (spComb 0 case7MRow_1506 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1507 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1507 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1507_bind : case7MRow_1507 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1507 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1507_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1507 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1507_ok : checkLimbsB 32 4294967296 1009 1601 1507 0 (spComb 0 case7MRow_1507 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1508 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1508 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1508_bind : case7MRow_1508 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1508 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1508_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1508 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1508_ok : checkLimbsB 32 4294967296 1009 1601 1508 0 (spComb 0 case7MRow_1508 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1509 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1509 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1509_bind : case7MRow_1509 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1509 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1509_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1509 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1509_ok : checkLimbsB 32 4294967296 1009 1601 1509 0 (spComb 0 case7MRow_1509 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1510 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1510 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1510_bind : case7MRow_1510 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1510 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1510_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1510 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1510_ok : checkLimbsB 32 4294967296 1009 1601 1510 0 (spComb 0 case7MRow_1510 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1511 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1511 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1511_bind : case7MRow_1511 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1511 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1511_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1511 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1511_ok : checkLimbsB 32 4294967296 1009 1601 1511 0 (spComb 0 case7MRow_1511 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1512 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1512 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1512_bind : case7MRow_1512 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1512 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1512_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1512 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1512_ok : checkLimbsB 32 4294967296 1009 1601 1512 0 (spComb 0 case7MRow_1512 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1513 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1513 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1513_bind : case7MRow_1513 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1513 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1513_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1513 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1513_ok : checkLimbsB 32 4294967296 1009 1601 1513 0 (spComb 0 case7MRow_1513 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1514 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1514 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1514_bind : case7MRow_1514 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1514 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1514_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1514 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1514_ok : checkLimbsB 32 4294967296 1009 1601 1514 0 (spComb 0 case7MRow_1514 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1515 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1515 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1515_bind : case7MRow_1515 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1515 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1515_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1515 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1515_ok : checkLimbsB 32 4294967296 1009 1601 1515 0 (spComb 0 case7MRow_1515 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1516 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1516 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1516_bind : case7MRow_1516 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1516 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1516_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1516 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1516_ok : checkLimbsB 32 4294967296 1009 1601 1516 0 (spComb 0 case7MRow_1516 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1517 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1517 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1517_bind : case7MRow_1517 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1517 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1517_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1517 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1517_ok : checkLimbsB 32 4294967296 1009 1601 1517 0 (spComb 0 case7MRow_1517 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1518 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1518 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1518_bind : case7MRow_1518 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1518 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1518_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1518 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1518_ok : checkLimbsB 32 4294967296 1009 1601 1518 0 (spComb 0 case7MRow_1518 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1519 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1519 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1519_bind : case7MRow_1519 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1519 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1519_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1519 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1519_ok : checkLimbsB 32 4294967296 1009 1601 1519 0 (spComb 0 case7MRow_1519 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1520 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1520 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1520_bind : case7MRow_1520 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1520 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1520_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1520 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1520_ok : checkLimbsB 32 4294967296 1009 1601 1520 0 (spComb 0 case7MRow_1520 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1521 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1521 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1521_bind : case7MRow_1521 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1521 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1521_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1521 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1521_ok : checkLimbsB 32 4294967296 1009 1601 1521 0 (spComb 0 case7MRow_1521 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1522 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1522 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1522_bind : case7MRow_1522 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1522 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1522_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1522 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1522_ok : checkLimbsB 32 4294967296 1009 1601 1522 0 (spComb 0 case7MRow_1522 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1523 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1523 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1523_bind : case7MRow_1523 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1523 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1523_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1523 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1523_ok : checkLimbsB 32 4294967296 1009 1601 1523 0 (spComb 0 case7MRow_1523 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1524 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1524 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1524_bind : case7MRow_1524 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1524 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1524_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1524 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1524_ok : checkLimbsB 32 4294967296 1009 1601 1524 0 (spComb 0 case7MRow_1524 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1525 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1525 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1525_bind : case7MRow_1525 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1525 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1525_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1525 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1525_ok : checkLimbsB 32 4294967296 1009 1601 1525 0 (spComb 0 case7MRow_1525 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1526 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1526 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1526_bind : case7MRow_1526 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1526 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1526_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1526 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1526_ok : checkLimbsB 32 4294967296 1009 1601 1526 0 (spComb 0 case7MRow_1526 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1527 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1527 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1527_bind : case7MRow_1527 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1527 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1527_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1527 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1527_ok : checkLimbsB 32 4294967296 1009 1601 1527 0 (spComb 0 case7MRow_1527 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1528 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1528 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1528_bind : case7MRow_1528 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1528 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1528_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1528 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1528_ok : checkLimbsB 32 4294967296 1009 1601 1528 0 (spComb 0 case7MRow_1528 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1529 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1529 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1529_bind : case7MRow_1529 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1529 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1529_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1529 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1529_ok : checkLimbsB 32 4294967296 1009 1601 1529 0 (spComb 0 case7MRow_1529 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1530 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1530 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1530_bind : case7MRow_1530 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1530 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1530_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1530 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1530_ok : checkLimbsB 32 4294967296 1009 1601 1530 0 (spComb 0 case7MRow_1530 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1531 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1531 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1531_bind : case7MRow_1531 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1531 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1531_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1531 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1531_ok : checkLimbsB 32 4294967296 1009 1601 1531 0 (spComb 0 case7MRow_1531 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1532 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1532 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1532_bind : case7MRow_1532 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1532 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1532_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1532 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1532_ok : checkLimbsB 32 4294967296 1009 1601 1532 0 (spComb 0 case7MRow_1532 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1533 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1533 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1533_bind : case7MRow_1533 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1533 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1533_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1533 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1533_ok : checkLimbsB 32 4294967296 1009 1601 1533 0 (spComb 0 case7MRow_1533 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1534 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1534 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1534_bind : case7MRow_1534 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1534 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1534_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1534 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1534_ok : checkLimbsB 32 4294967296 1009 1601 1534 0 (spComb 0 case7MRow_1534 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1535 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1535 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1535_bind : case7MRow_1535 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1535 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1535_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1535 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1535_ok : checkLimbsB 32 4294967296 1009 1601 1535 0 (spComb 0 case7MRow_1535 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_44 : List (List ℕ) := [
  case7MRow_1505, case7MRow_1506, case7MRow_1507, case7MRow_1508, case7MRow_1509, case7MRow_1510, case7MRow_1511, case7MRow_1512,
  case7MRow_1513, case7MRow_1514, case7MRow_1515, case7MRow_1516, case7MRow_1517, case7MRow_1518, case7MRow_1519, case7MRow_1520,
  case7MRow_1521, case7MRow_1522, case7MRow_1523, case7MRow_1524, case7MRow_1525, case7MRow_1526, case7MRow_1527, case7MRow_1528,
  case7MRow_1529, case7MRow_1530, case7MRow_1531, case7MRow_1532, case7MRow_1533, case7MRow_1534, case7MRow_1535
]
theorem case7MRows_44_len : case7MRows_44.length = 31 := by simp only [case7MRows_44, List.length_cons, List.length_nil]

theorem case7NBound_c44 (i : ℕ) (h1 : 1505 ≤ i) (h2 : i < 1536) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1520
    (Packed53.rangeSplit 1512
      (Packed53.rangeSplit 1508
        (Packed53.rangeSplit 1506
          (Packed53.rangeOne case7NBound_1505_ok)
          (Packed53.rangeSplit 1507
            (Packed53.rangeOne case7NBound_1506_ok)
            (Packed53.rangeOne case7NBound_1507_ok)))
        (Packed53.rangeSplit 1510
          (Packed53.rangeSplit 1509
            (Packed53.rangeOne case7NBound_1508_ok)
            (Packed53.rangeOne case7NBound_1509_ok))
          (Packed53.rangeSplit 1511
            (Packed53.rangeOne case7NBound_1510_ok)
            (Packed53.rangeOne case7NBound_1511_ok))))
      (Packed53.rangeSplit 1516
        (Packed53.rangeSplit 1514
          (Packed53.rangeSplit 1513
            (Packed53.rangeOne case7NBound_1512_ok)
            (Packed53.rangeOne case7NBound_1513_ok))
          (Packed53.rangeSplit 1515
            (Packed53.rangeOne case7NBound_1514_ok)
            (Packed53.rangeOne case7NBound_1515_ok)))
        (Packed53.rangeSplit 1518
          (Packed53.rangeSplit 1517
            (Packed53.rangeOne case7NBound_1516_ok)
            (Packed53.rangeOne case7NBound_1517_ok))
          (Packed53.rangeSplit 1519
            (Packed53.rangeOne case7NBound_1518_ok)
            (Packed53.rangeOne case7NBound_1519_ok)))))
    (Packed53.rangeSplit 1528
      (Packed53.rangeSplit 1524
        (Packed53.rangeSplit 1522
          (Packed53.rangeSplit 1521
            (Packed53.rangeOne case7NBound_1520_ok)
            (Packed53.rangeOne case7NBound_1521_ok))
          (Packed53.rangeSplit 1523
            (Packed53.rangeOne case7NBound_1522_ok)
            (Packed53.rangeOne case7NBound_1523_ok)))
        (Packed53.rangeSplit 1526
          (Packed53.rangeSplit 1525
            (Packed53.rangeOne case7NBound_1524_ok)
            (Packed53.rangeOne case7NBound_1525_ok))
          (Packed53.rangeSplit 1527
            (Packed53.rangeOne case7NBound_1526_ok)
            (Packed53.rangeOne case7NBound_1527_ok))))
      (Packed53.rangeSplit 1532
        (Packed53.rangeSplit 1530
          (Packed53.rangeSplit 1529
            (Packed53.rangeOne case7NBound_1528_ok)
            (Packed53.rangeOne case7NBound_1529_ok))
          (Packed53.rangeSplit 1531
            (Packed53.rangeOne case7NBound_1530_ok)
            (Packed53.rangeOne case7NBound_1531_ok)))
        (Packed53.rangeSplit 1534
          (Packed53.rangeSplit 1533
            (Packed53.rangeOne case7NBound_1532_ok)
            (Packed53.rangeOne case7NBound_1533_ok))
          (Packed53.rangeSplit 1535
            (Packed53.rangeOne case7NBound_1534_ok)
            (Packed53.rangeOne case7NBound_1535_ok))))))

theorem case7MRow_bind_c44 (i : ℕ) (h1 : 1505 ≤ i) (h2 : i < 1536) :
    case7MRows_44.getD (i - 1505) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1520
    (Packed53.rangeSplit 1512
      (Packed53.rangeSplit 1508
        (Packed53.rangeSplit 1506
          (Packed53.rangeOne case7MRow_1505_bind)
          (Packed53.rangeSplit 1507
            (Packed53.rangeOne case7MRow_1506_bind)
            (Packed53.rangeOne case7MRow_1507_bind)))
        (Packed53.rangeSplit 1510
          (Packed53.rangeSplit 1509
            (Packed53.rangeOne case7MRow_1508_bind)
            (Packed53.rangeOne case7MRow_1509_bind))
          (Packed53.rangeSplit 1511
            (Packed53.rangeOne case7MRow_1510_bind)
            (Packed53.rangeOne case7MRow_1511_bind))))
      (Packed53.rangeSplit 1516
        (Packed53.rangeSplit 1514
          (Packed53.rangeSplit 1513
            (Packed53.rangeOne case7MRow_1512_bind)
            (Packed53.rangeOne case7MRow_1513_bind))
          (Packed53.rangeSplit 1515
            (Packed53.rangeOne case7MRow_1514_bind)
            (Packed53.rangeOne case7MRow_1515_bind)))
        (Packed53.rangeSplit 1518
          (Packed53.rangeSplit 1517
            (Packed53.rangeOne case7MRow_1516_bind)
            (Packed53.rangeOne case7MRow_1517_bind))
          (Packed53.rangeSplit 1519
            (Packed53.rangeOne case7MRow_1518_bind)
            (Packed53.rangeOne case7MRow_1519_bind)))))
    (Packed53.rangeSplit 1528
      (Packed53.rangeSplit 1524
        (Packed53.rangeSplit 1522
          (Packed53.rangeSplit 1521
            (Packed53.rangeOne case7MRow_1520_bind)
            (Packed53.rangeOne case7MRow_1521_bind))
          (Packed53.rangeSplit 1523
            (Packed53.rangeOne case7MRow_1522_bind)
            (Packed53.rangeOne case7MRow_1523_bind)))
        (Packed53.rangeSplit 1526
          (Packed53.rangeSplit 1525
            (Packed53.rangeOne case7MRow_1524_bind)
            (Packed53.rangeOne case7MRow_1525_bind))
          (Packed53.rangeSplit 1527
            (Packed53.rangeOne case7MRow_1526_bind)
            (Packed53.rangeOne case7MRow_1527_bind))))
      (Packed53.rangeSplit 1532
        (Packed53.rangeSplit 1530
          (Packed53.rangeSplit 1529
            (Packed53.rangeOne case7MRow_1528_bind)
            (Packed53.rangeOne case7MRow_1529_bind))
          (Packed53.rangeSplit 1531
            (Packed53.rangeOne case7MRow_1530_bind)
            (Packed53.rangeOne case7MRow_1531_bind)))
        (Packed53.rangeSplit 1534
          (Packed53.rangeSplit 1533
            (Packed53.rangeOne case7MRow_1532_bind)
            (Packed53.rangeOne case7MRow_1533_bind))
          (Packed53.rangeSplit 1535
            (Packed53.rangeOne case7MRow_1534_bind)
            (Packed53.rangeOne case7MRow_1535_bind))))))

theorem case7Row_ok_c44 (i : ℕ) (h1 : 1505 ≤ i) (h2 : i < 1536) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_44.getD (i - 1505) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1520
    (Packed53.rangeSplit 1512
      (Packed53.rangeSplit 1508
        (Packed53.rangeSplit 1506
          (Packed53.rangeOne case7Row_1505_ok)
          (Packed53.rangeSplit 1507
            (Packed53.rangeOne case7Row_1506_ok)
            (Packed53.rangeOne case7Row_1507_ok)))
        (Packed53.rangeSplit 1510
          (Packed53.rangeSplit 1509
            (Packed53.rangeOne case7Row_1508_ok)
            (Packed53.rangeOne case7Row_1509_ok))
          (Packed53.rangeSplit 1511
            (Packed53.rangeOne case7Row_1510_ok)
            (Packed53.rangeOne case7Row_1511_ok))))
      (Packed53.rangeSplit 1516
        (Packed53.rangeSplit 1514
          (Packed53.rangeSplit 1513
            (Packed53.rangeOne case7Row_1512_ok)
            (Packed53.rangeOne case7Row_1513_ok))
          (Packed53.rangeSplit 1515
            (Packed53.rangeOne case7Row_1514_ok)
            (Packed53.rangeOne case7Row_1515_ok)))
        (Packed53.rangeSplit 1518
          (Packed53.rangeSplit 1517
            (Packed53.rangeOne case7Row_1516_ok)
            (Packed53.rangeOne case7Row_1517_ok))
          (Packed53.rangeSplit 1519
            (Packed53.rangeOne case7Row_1518_ok)
            (Packed53.rangeOne case7Row_1519_ok)))))
    (Packed53.rangeSplit 1528
      (Packed53.rangeSplit 1524
        (Packed53.rangeSplit 1522
          (Packed53.rangeSplit 1521
            (Packed53.rangeOne case7Row_1520_ok)
            (Packed53.rangeOne case7Row_1521_ok))
          (Packed53.rangeSplit 1523
            (Packed53.rangeOne case7Row_1522_ok)
            (Packed53.rangeOne case7Row_1523_ok)))
        (Packed53.rangeSplit 1526
          (Packed53.rangeSplit 1525
            (Packed53.rangeOne case7Row_1524_ok)
            (Packed53.rangeOne case7Row_1525_ok))
          (Packed53.rangeSplit 1527
            (Packed53.rangeOne case7Row_1526_ok)
            (Packed53.rangeOne case7Row_1527_ok))))
      (Packed53.rangeSplit 1532
        (Packed53.rangeSplit 1530
          (Packed53.rangeSplit 1529
            (Packed53.rangeOne case7Row_1528_ok)
            (Packed53.rangeOne case7Row_1529_ok))
          (Packed53.rangeSplit 1531
            (Packed53.rangeOne case7Row_1530_ok)
            (Packed53.rangeOne case7Row_1531_ok)))
        (Packed53.rangeSplit 1534
          (Packed53.rangeSplit 1533
            (Packed53.rangeOne case7Row_1532_ok)
            (Packed53.rangeOne case7Row_1533_ok))
          (Packed53.rangeSplit 1535
            (Packed53.rangeOne case7Row_1534_ok)
            (Packed53.rangeOne case7Row_1535_ok))))))

end Conjectures.Erdos.P931
