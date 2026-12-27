module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_1503 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1503 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1503_bind : case4MRow_1503 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1503 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1503_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1503 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1503_ok : checkLimbsB 32 4294967296 1009 1664 1503 0 (spComb 0 case4MRow_1503 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1504 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1504 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1504_bind : case4MRow_1504 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1504 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1504_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1504 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1504_ok : checkLimbsB 32 4294967296 1009 1664 1504 0 (spComb 0 case4MRow_1504 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1505 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1505 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1505_bind : case4MRow_1505 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1505 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1505_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1505 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1505_ok : checkLimbsB 32 4294967296 1009 1664 1505 0 (spComb 0 case4MRow_1505 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1506 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1506 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1506_bind : case4MRow_1506 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1506 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1506_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1506 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1506_ok : checkLimbsB 32 4294967296 1009 1664 1506 0 (spComb 0 case4MRow_1506 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1507 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1507 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1507_bind : case4MRow_1507 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1507 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1507_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1507 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1507_ok : checkLimbsB 32 4294967296 1009 1664 1507 0 (spComb 0 case4MRow_1507 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1508 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1508 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1508_bind : case4MRow_1508 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1508 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1508_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1508 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1508_ok : checkLimbsB 32 4294967296 1009 1664 1508 0 (spComb 0 case4MRow_1508 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1509 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1509 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1509_bind : case4MRow_1509 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1509 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1509_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1509 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1509_ok : checkLimbsB 32 4294967296 1009 1664 1509 0 (spComb 0 case4MRow_1509 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1510 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1510 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1510_bind : case4MRow_1510 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1510 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1510_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1510 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1510_ok : checkLimbsB 32 4294967296 1009 1664 1510 0 (spComb 0 case4MRow_1510 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1511 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1511 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1511_bind : case4MRow_1511 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1511 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1511_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1511 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1511_ok : checkLimbsB 32 4294967296 1009 1664 1511 0 (spComb 0 case4MRow_1511 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1512 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1512 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1512_bind : case4MRow_1512 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1512 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1512_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1512 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1512_ok : checkLimbsB 32 4294967296 1009 1664 1512 0 (spComb 0 case4MRow_1512 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1513 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1513 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1513_bind : case4MRow_1513 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1513 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1513_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1513 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1513_ok : checkLimbsB 32 4294967296 1009 1664 1513 0 (spComb 0 case4MRow_1513 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1514 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1514 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1514_bind : case4MRow_1514 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1514 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1514_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1514 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1514_ok : checkLimbsB 32 4294967296 1009 1664 1514 0 (spComb 0 case4MRow_1514 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1515 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1515 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1515_bind : case4MRow_1515 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1515 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1515_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1515 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1515_ok : checkLimbsB 32 4294967296 1009 1664 1515 0 (spComb 0 case4MRow_1515 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1516 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1516 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1516_bind : case4MRow_1516 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1516 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1516_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1516 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1516_ok : checkLimbsB 32 4294967296 1009 1664 1516 0 (spComb 0 case4MRow_1516 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1517 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1517 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1517_bind : case4MRow_1517 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1517 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1517_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1517 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1517_ok : checkLimbsB 32 4294967296 1009 1664 1517 0 (spComb 0 case4MRow_1517 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1518 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1518 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1518_bind : case4MRow_1518 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1518 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1518_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1518 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1518_ok : checkLimbsB 32 4294967296 1009 1664 1518 0 (spComb 0 case4MRow_1518 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1519 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1519 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1519_bind : case4MRow_1519 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1519 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1519_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1519 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1519_ok : checkLimbsB 32 4294967296 1009 1664 1519 0 (spComb 0 case4MRow_1519 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1520 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1520 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1520_bind : case4MRow_1520 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1520 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1520_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1520 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1520_ok : checkLimbsB 32 4294967296 1009 1664 1520 0 (spComb 0 case4MRow_1520 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1521 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1521 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1521_bind : case4MRow_1521 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1521 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1521_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1521 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1521_ok : checkLimbsB 32 4294967296 1009 1664 1521 0 (spComb 0 case4MRow_1521 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1522 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1522 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1522_bind : case4MRow_1522 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1522 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1522_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1522 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1522_ok : checkLimbsB 32 4294967296 1009 1664 1522 0 (spComb 0 case4MRow_1522 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1523 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1523 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1523_bind : case4MRow_1523 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1523 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1523_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1523 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1523_ok : checkLimbsB 32 4294967296 1009 1664 1523 0 (spComb 0 case4MRow_1523 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1524 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1524 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1524_bind : case4MRow_1524 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1524 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1524_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1524 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1524_ok : checkLimbsB 32 4294967296 1009 1664 1524 0 (spComb 0 case4MRow_1524 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1525 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1525 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1525_bind : case4MRow_1525 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1525 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1525_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1525 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1525_ok : checkLimbsB 32 4294967296 1009 1664 1525 0 (spComb 0 case4MRow_1525 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1526 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1526 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1526_bind : case4MRow_1526 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1526 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1526_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1526 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1526_ok : checkLimbsB 32 4294967296 1009 1664 1526 0 (spComb 0 case4MRow_1526 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1527 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1527 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1527_bind : case4MRow_1527 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1527 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1527_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1527 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1527_ok : checkLimbsB 32 4294967296 1009 1664 1527 0 (spComb 0 case4MRow_1527 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1528 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1528 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1528_bind : case4MRow_1528 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1528 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1528_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1528 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1528_ok : checkLimbsB 32 4294967296 1009 1664 1528 0 (spComb 0 case4MRow_1528 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_43 : List (List ℕ) := [
  case4MRow_1503, case4MRow_1504, case4MRow_1505, case4MRow_1506, case4MRow_1507, case4MRow_1508, case4MRow_1509, case4MRow_1510,
  case4MRow_1511, case4MRow_1512, case4MRow_1513, case4MRow_1514, case4MRow_1515, case4MRow_1516, case4MRow_1517, case4MRow_1518,
  case4MRow_1519, case4MRow_1520, case4MRow_1521, case4MRow_1522, case4MRow_1523, case4MRow_1524, case4MRow_1525, case4MRow_1526,
  case4MRow_1527, case4MRow_1528
]
theorem case4MRows_43_len : case4MRows_43.length = 26 := by simp only [case4MRows_43, List.length_cons, List.length_nil]

theorem case4NBound_c43 (i : ℕ) (h1 : 1503 ≤ i) (h2 : i < 1529) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1516
    (Packed53.rangeSplit 1509
      (Packed53.rangeSplit 1506
        (Packed53.rangeSplit 1504
          (Packed53.rangeOne case4NBound_1503_ok)
          (Packed53.rangeSplit 1505
            (Packed53.rangeOne case4NBound_1504_ok)
            (Packed53.rangeOne case4NBound_1505_ok)))
        (Packed53.rangeSplit 1507
          (Packed53.rangeOne case4NBound_1506_ok)
          (Packed53.rangeSplit 1508
            (Packed53.rangeOne case4NBound_1507_ok)
            (Packed53.rangeOne case4NBound_1508_ok))))
      (Packed53.rangeSplit 1512
        (Packed53.rangeSplit 1510
          (Packed53.rangeOne case4NBound_1509_ok)
          (Packed53.rangeSplit 1511
            (Packed53.rangeOne case4NBound_1510_ok)
            (Packed53.rangeOne case4NBound_1511_ok)))
        (Packed53.rangeSplit 1514
          (Packed53.rangeSplit 1513
            (Packed53.rangeOne case4NBound_1512_ok)
            (Packed53.rangeOne case4NBound_1513_ok))
          (Packed53.rangeSplit 1515
            (Packed53.rangeOne case4NBound_1514_ok)
            (Packed53.rangeOne case4NBound_1515_ok)))))
    (Packed53.rangeSplit 1522
      (Packed53.rangeSplit 1519
        (Packed53.rangeSplit 1517
          (Packed53.rangeOne case4NBound_1516_ok)
          (Packed53.rangeSplit 1518
            (Packed53.rangeOne case4NBound_1517_ok)
            (Packed53.rangeOne case4NBound_1518_ok)))
        (Packed53.rangeSplit 1520
          (Packed53.rangeOne case4NBound_1519_ok)
          (Packed53.rangeSplit 1521
            (Packed53.rangeOne case4NBound_1520_ok)
            (Packed53.rangeOne case4NBound_1521_ok))))
      (Packed53.rangeSplit 1525
        (Packed53.rangeSplit 1523
          (Packed53.rangeOne case4NBound_1522_ok)
          (Packed53.rangeSplit 1524
            (Packed53.rangeOne case4NBound_1523_ok)
            (Packed53.rangeOne case4NBound_1524_ok)))
        (Packed53.rangeSplit 1527
          (Packed53.rangeSplit 1526
            (Packed53.rangeOne case4NBound_1525_ok)
            (Packed53.rangeOne case4NBound_1526_ok))
          (Packed53.rangeSplit 1528
            (Packed53.rangeOne case4NBound_1527_ok)
            (Packed53.rangeOne case4NBound_1528_ok))))))

theorem case4MRow_bind_c43 (i : ℕ) (h1 : 1503 ≤ i) (h2 : i < 1529) :
    case4MRows_43.getD (i - 1503) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1516
    (Packed53.rangeSplit 1509
      (Packed53.rangeSplit 1506
        (Packed53.rangeSplit 1504
          (Packed53.rangeOne case4MRow_1503_bind)
          (Packed53.rangeSplit 1505
            (Packed53.rangeOne case4MRow_1504_bind)
            (Packed53.rangeOne case4MRow_1505_bind)))
        (Packed53.rangeSplit 1507
          (Packed53.rangeOne case4MRow_1506_bind)
          (Packed53.rangeSplit 1508
            (Packed53.rangeOne case4MRow_1507_bind)
            (Packed53.rangeOne case4MRow_1508_bind))))
      (Packed53.rangeSplit 1512
        (Packed53.rangeSplit 1510
          (Packed53.rangeOne case4MRow_1509_bind)
          (Packed53.rangeSplit 1511
            (Packed53.rangeOne case4MRow_1510_bind)
            (Packed53.rangeOne case4MRow_1511_bind)))
        (Packed53.rangeSplit 1514
          (Packed53.rangeSplit 1513
            (Packed53.rangeOne case4MRow_1512_bind)
            (Packed53.rangeOne case4MRow_1513_bind))
          (Packed53.rangeSplit 1515
            (Packed53.rangeOne case4MRow_1514_bind)
            (Packed53.rangeOne case4MRow_1515_bind)))))
    (Packed53.rangeSplit 1522
      (Packed53.rangeSplit 1519
        (Packed53.rangeSplit 1517
          (Packed53.rangeOne case4MRow_1516_bind)
          (Packed53.rangeSplit 1518
            (Packed53.rangeOne case4MRow_1517_bind)
            (Packed53.rangeOne case4MRow_1518_bind)))
        (Packed53.rangeSplit 1520
          (Packed53.rangeOne case4MRow_1519_bind)
          (Packed53.rangeSplit 1521
            (Packed53.rangeOne case4MRow_1520_bind)
            (Packed53.rangeOne case4MRow_1521_bind))))
      (Packed53.rangeSplit 1525
        (Packed53.rangeSplit 1523
          (Packed53.rangeOne case4MRow_1522_bind)
          (Packed53.rangeSplit 1524
            (Packed53.rangeOne case4MRow_1523_bind)
            (Packed53.rangeOne case4MRow_1524_bind)))
        (Packed53.rangeSplit 1527
          (Packed53.rangeSplit 1526
            (Packed53.rangeOne case4MRow_1525_bind)
            (Packed53.rangeOne case4MRow_1526_bind))
          (Packed53.rangeSplit 1528
            (Packed53.rangeOne case4MRow_1527_bind)
            (Packed53.rangeOne case4MRow_1528_bind))))))

theorem case4Row_ok_c43 (i : ℕ) (h1 : 1503 ≤ i) (h2 : i < 1529) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_43.getD (i - 1503) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1516
    (Packed53.rangeSplit 1509
      (Packed53.rangeSplit 1506
        (Packed53.rangeSplit 1504
          (Packed53.rangeOne case4Row_1503_ok)
          (Packed53.rangeSplit 1505
            (Packed53.rangeOne case4Row_1504_ok)
            (Packed53.rangeOne case4Row_1505_ok)))
        (Packed53.rangeSplit 1507
          (Packed53.rangeOne case4Row_1506_ok)
          (Packed53.rangeSplit 1508
            (Packed53.rangeOne case4Row_1507_ok)
            (Packed53.rangeOne case4Row_1508_ok))))
      (Packed53.rangeSplit 1512
        (Packed53.rangeSplit 1510
          (Packed53.rangeOne case4Row_1509_ok)
          (Packed53.rangeSplit 1511
            (Packed53.rangeOne case4Row_1510_ok)
            (Packed53.rangeOne case4Row_1511_ok)))
        (Packed53.rangeSplit 1514
          (Packed53.rangeSplit 1513
            (Packed53.rangeOne case4Row_1512_ok)
            (Packed53.rangeOne case4Row_1513_ok))
          (Packed53.rangeSplit 1515
            (Packed53.rangeOne case4Row_1514_ok)
            (Packed53.rangeOne case4Row_1515_ok)))))
    (Packed53.rangeSplit 1522
      (Packed53.rangeSplit 1519
        (Packed53.rangeSplit 1517
          (Packed53.rangeOne case4Row_1516_ok)
          (Packed53.rangeSplit 1518
            (Packed53.rangeOne case4Row_1517_ok)
            (Packed53.rangeOne case4Row_1518_ok)))
        (Packed53.rangeSplit 1520
          (Packed53.rangeOne case4Row_1519_ok)
          (Packed53.rangeSplit 1521
            (Packed53.rangeOne case4Row_1520_ok)
            (Packed53.rangeOne case4Row_1521_ok))))
      (Packed53.rangeSplit 1525
        (Packed53.rangeSplit 1523
          (Packed53.rangeOne case4Row_1522_ok)
          (Packed53.rangeSplit 1524
            (Packed53.rangeOne case4Row_1523_ok)
            (Packed53.rangeOne case4Row_1524_ok)))
        (Packed53.rangeSplit 1527
          (Packed53.rangeSplit 1526
            (Packed53.rangeOne case4Row_1525_ok)
            (Packed53.rangeOne case4Row_1526_ok))
          (Packed53.rangeSplit 1528
            (Packed53.rangeOne case4Row_1527_ok)
            (Packed53.rangeOne case4Row_1528_ok))))))

end Conjectures.Erdos.P931
