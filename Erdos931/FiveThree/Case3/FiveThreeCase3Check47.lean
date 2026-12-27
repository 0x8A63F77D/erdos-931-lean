module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_1520 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1520 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1520_bind : case3MRow_1520 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1520 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1520_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1520 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1520_ok : checkLimbsB 32 4294967296 1009 1649 1520 0 (spComb 0 case3MRow_1520 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1521 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1521 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1521_bind : case3MRow_1521 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1521 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1521_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1521 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1521_ok : checkLimbsB 32 4294967296 1009 1649 1521 0 (spComb 0 case3MRow_1521 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1522 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1522 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1522_bind : case3MRow_1522 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1522 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1522_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1522 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1522_ok : checkLimbsB 32 4294967296 1009 1649 1522 0 (spComb 0 case3MRow_1522 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1523 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1523 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1523_bind : case3MRow_1523 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1523 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1523_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1523 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1523_ok : checkLimbsB 32 4294967296 1009 1649 1523 0 (spComb 0 case3MRow_1523 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1524 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1524 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1524_bind : case3MRow_1524 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1524 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1524_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1524 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1524_ok : checkLimbsB 32 4294967296 1009 1649 1524 0 (spComb 0 case3MRow_1524 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1525 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1525 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1525_bind : case3MRow_1525 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1525 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1525_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1525 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1525_ok : checkLimbsB 32 4294967296 1009 1649 1525 0 (spComb 0 case3MRow_1525 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1526 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1526 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1526_bind : case3MRow_1526 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1526 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1526_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1526 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1526_ok : checkLimbsB 32 4294967296 1009 1649 1526 0 (spComb 0 case3MRow_1526 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1527 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1527 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1527_bind : case3MRow_1527 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1527 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1527_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1527 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1527_ok : checkLimbsB 32 4294967296 1009 1649 1527 0 (spComb 0 case3MRow_1527 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1528 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1528 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1528_bind : case3MRow_1528 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1528 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1528_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1528 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1528_ok : checkLimbsB 32 4294967296 1009 1649 1528 0 (spComb 0 case3MRow_1528 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1529 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1529 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1529_bind : case3MRow_1529 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1529 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1529_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1529 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1529_ok : checkLimbsB 32 4294967296 1009 1649 1529 0 (spComb 0 case3MRow_1529 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1530 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1530 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1530_bind : case3MRow_1530 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1530 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1530_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1530 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1530_ok : checkLimbsB 32 4294967296 1009 1649 1530 0 (spComb 0 case3MRow_1530 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1531 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1531 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1531_bind : case3MRow_1531 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1531 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1531_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1531 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1531_ok : checkLimbsB 32 4294967296 1009 1649 1531 0 (spComb 0 case3MRow_1531 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1532 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1532 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1532_bind : case3MRow_1532 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1532 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1532_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1532 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1532_ok : checkLimbsB 32 4294967296 1009 1649 1532 0 (spComb 0 case3MRow_1532 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1533 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1533 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1533_bind : case3MRow_1533 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1533 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1533_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1533 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1533_ok : checkLimbsB 32 4294967296 1009 1649 1533 0 (spComb 0 case3MRow_1533 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1534 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1534 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1534_bind : case3MRow_1534 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1534 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1534_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1534 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1534_ok : checkLimbsB 32 4294967296 1009 1649 1534 0 (spComb 0 case3MRow_1534 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1535 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1535 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1535_bind : case3MRow_1535 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1535 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1535_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1535 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1535_ok : checkLimbsB 32 4294967296 1009 1649 1535 0 (spComb 0 case3MRow_1535 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1536 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1536 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1536_bind : case3MRow_1536 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1536 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1536_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1536 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1536_ok : checkLimbsB 32 4294967296 1009 1649 1536 0 (spComb 0 case3MRow_1536 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1537 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1537 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1537_bind : case3MRow_1537 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1537 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1537_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1537 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1537_ok : checkLimbsB 32 4294967296 1009 1649 1537 0 (spComb 0 case3MRow_1537 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1538 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1538 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1538_bind : case3MRow_1538 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1538 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1538_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1538 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1538_ok : checkLimbsB 32 4294967296 1009 1649 1538 0 (spComb 0 case3MRow_1538 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1539 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1539 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1539_bind : case3MRow_1539 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1539 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1539_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1539 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1539_ok : checkLimbsB 32 4294967296 1009 1649 1539 0 (spComb 0 case3MRow_1539 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1540 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1540 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1540_bind : case3MRow_1540 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1540 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1540_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1540 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1540_ok : checkLimbsB 32 4294967296 1009 1649 1540 0 (spComb 0 case3MRow_1540 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1541 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1541 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1541_bind : case3MRow_1541 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1541 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1541_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1541 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1541_ok : checkLimbsB 32 4294967296 1009 1649 1541 0 (spComb 0 case3MRow_1541 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1542 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1542 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1542_bind : case3MRow_1542 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1542 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1542_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1542 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1542_ok : checkLimbsB 32 4294967296 1009 1649 1542 0 (spComb 0 case3MRow_1542 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1543 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1543 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1543_bind : case3MRow_1543 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1543 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1543_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1543 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1543_ok : checkLimbsB 32 4294967296 1009 1649 1543 0 (spComb 0 case3MRow_1543 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1544 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1544 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1544_bind : case3MRow_1544 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1544 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1544_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1544 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1544_ok : checkLimbsB 32 4294967296 1009 1649 1544 0 (spComb 0 case3MRow_1544 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1545 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1545 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1545_bind : case3MRow_1545 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1545 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1545_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1545 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1545_ok : checkLimbsB 32 4294967296 1009 1649 1545 0 (spComb 0 case3MRow_1545 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1546 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1546 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1546_bind : case3MRow_1546 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1546 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1546_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1546 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1546_ok : checkLimbsB 32 4294967296 1009 1649 1546 0 (spComb 0 case3MRow_1546 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1547 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1547 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1547_bind : case3MRow_1547 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1547 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1547_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1547 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1547_ok : checkLimbsB 32 4294967296 1009 1649 1547 0 (spComb 0 case3MRow_1547 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1548 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1548 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1548_bind : case3MRow_1548 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1548 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1548_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1548 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1548_ok : checkLimbsB 32 4294967296 1009 1649 1548 0 (spComb 0 case3MRow_1548 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1549 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1549 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1549_bind : case3MRow_1549 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1549 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1549_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1549 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1549_ok : checkLimbsB 32 4294967296 1009 1649 1549 0 (spComb 0 case3MRow_1549 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1550 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1550 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1550_bind : case3MRow_1550 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1550 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1550_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1550 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1550_ok : checkLimbsB 32 4294967296 1009 1649 1550 0 (spComb 0 case3MRow_1550 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1551 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1551 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1551_bind : case3MRow_1551 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1551 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1551_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1551 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1551_ok : checkLimbsB 32 4294967296 1009 1649 1551 0 (spComb 0 case3MRow_1551 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_47 : List (List ℕ) := [
  case3MRow_1520, case3MRow_1521, case3MRow_1522, case3MRow_1523, case3MRow_1524, case3MRow_1525, case3MRow_1526, case3MRow_1527,
  case3MRow_1528, case3MRow_1529, case3MRow_1530, case3MRow_1531, case3MRow_1532, case3MRow_1533, case3MRow_1534, case3MRow_1535,
  case3MRow_1536, case3MRow_1537, case3MRow_1538, case3MRow_1539, case3MRow_1540, case3MRow_1541, case3MRow_1542, case3MRow_1543,
  case3MRow_1544, case3MRow_1545, case3MRow_1546, case3MRow_1547, case3MRow_1548, case3MRow_1549, case3MRow_1550, case3MRow_1551
]
theorem case3MRows_47_len : case3MRows_47.length = 32 := by simp only [case3MRows_47, List.length_cons, List.length_nil]

theorem case3NBound_c47 (i : ℕ) (h1 : 1520 ≤ i) (h2 : i < 1552) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1536
    (Packed53.rangeSplit 1528
      (Packed53.rangeSplit 1524
        (Packed53.rangeSplit 1522
          (Packed53.rangeSplit 1521
            (Packed53.rangeOne case3NBound_1520_ok)
            (Packed53.rangeOne case3NBound_1521_ok))
          (Packed53.rangeSplit 1523
            (Packed53.rangeOne case3NBound_1522_ok)
            (Packed53.rangeOne case3NBound_1523_ok)))
        (Packed53.rangeSplit 1526
          (Packed53.rangeSplit 1525
            (Packed53.rangeOne case3NBound_1524_ok)
            (Packed53.rangeOne case3NBound_1525_ok))
          (Packed53.rangeSplit 1527
            (Packed53.rangeOne case3NBound_1526_ok)
            (Packed53.rangeOne case3NBound_1527_ok))))
      (Packed53.rangeSplit 1532
        (Packed53.rangeSplit 1530
          (Packed53.rangeSplit 1529
            (Packed53.rangeOne case3NBound_1528_ok)
            (Packed53.rangeOne case3NBound_1529_ok))
          (Packed53.rangeSplit 1531
            (Packed53.rangeOne case3NBound_1530_ok)
            (Packed53.rangeOne case3NBound_1531_ok)))
        (Packed53.rangeSplit 1534
          (Packed53.rangeSplit 1533
            (Packed53.rangeOne case3NBound_1532_ok)
            (Packed53.rangeOne case3NBound_1533_ok))
          (Packed53.rangeSplit 1535
            (Packed53.rangeOne case3NBound_1534_ok)
            (Packed53.rangeOne case3NBound_1535_ok)))))
    (Packed53.rangeSplit 1544
      (Packed53.rangeSplit 1540
        (Packed53.rangeSplit 1538
          (Packed53.rangeSplit 1537
            (Packed53.rangeOne case3NBound_1536_ok)
            (Packed53.rangeOne case3NBound_1537_ok))
          (Packed53.rangeSplit 1539
            (Packed53.rangeOne case3NBound_1538_ok)
            (Packed53.rangeOne case3NBound_1539_ok)))
        (Packed53.rangeSplit 1542
          (Packed53.rangeSplit 1541
            (Packed53.rangeOne case3NBound_1540_ok)
            (Packed53.rangeOne case3NBound_1541_ok))
          (Packed53.rangeSplit 1543
            (Packed53.rangeOne case3NBound_1542_ok)
            (Packed53.rangeOne case3NBound_1543_ok))))
      (Packed53.rangeSplit 1548
        (Packed53.rangeSplit 1546
          (Packed53.rangeSplit 1545
            (Packed53.rangeOne case3NBound_1544_ok)
            (Packed53.rangeOne case3NBound_1545_ok))
          (Packed53.rangeSplit 1547
            (Packed53.rangeOne case3NBound_1546_ok)
            (Packed53.rangeOne case3NBound_1547_ok)))
        (Packed53.rangeSplit 1550
          (Packed53.rangeSplit 1549
            (Packed53.rangeOne case3NBound_1548_ok)
            (Packed53.rangeOne case3NBound_1549_ok))
          (Packed53.rangeSplit 1551
            (Packed53.rangeOne case3NBound_1550_ok)
            (Packed53.rangeOne case3NBound_1551_ok))))))

theorem case3MRow_bind_c47 (i : ℕ) (h1 : 1520 ≤ i) (h2 : i < 1552) :
    case3MRows_47.getD (i - 1520) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1536
    (Packed53.rangeSplit 1528
      (Packed53.rangeSplit 1524
        (Packed53.rangeSplit 1522
          (Packed53.rangeSplit 1521
            (Packed53.rangeOne case3MRow_1520_bind)
            (Packed53.rangeOne case3MRow_1521_bind))
          (Packed53.rangeSplit 1523
            (Packed53.rangeOne case3MRow_1522_bind)
            (Packed53.rangeOne case3MRow_1523_bind)))
        (Packed53.rangeSplit 1526
          (Packed53.rangeSplit 1525
            (Packed53.rangeOne case3MRow_1524_bind)
            (Packed53.rangeOne case3MRow_1525_bind))
          (Packed53.rangeSplit 1527
            (Packed53.rangeOne case3MRow_1526_bind)
            (Packed53.rangeOne case3MRow_1527_bind))))
      (Packed53.rangeSplit 1532
        (Packed53.rangeSplit 1530
          (Packed53.rangeSplit 1529
            (Packed53.rangeOne case3MRow_1528_bind)
            (Packed53.rangeOne case3MRow_1529_bind))
          (Packed53.rangeSplit 1531
            (Packed53.rangeOne case3MRow_1530_bind)
            (Packed53.rangeOne case3MRow_1531_bind)))
        (Packed53.rangeSplit 1534
          (Packed53.rangeSplit 1533
            (Packed53.rangeOne case3MRow_1532_bind)
            (Packed53.rangeOne case3MRow_1533_bind))
          (Packed53.rangeSplit 1535
            (Packed53.rangeOne case3MRow_1534_bind)
            (Packed53.rangeOne case3MRow_1535_bind)))))
    (Packed53.rangeSplit 1544
      (Packed53.rangeSplit 1540
        (Packed53.rangeSplit 1538
          (Packed53.rangeSplit 1537
            (Packed53.rangeOne case3MRow_1536_bind)
            (Packed53.rangeOne case3MRow_1537_bind))
          (Packed53.rangeSplit 1539
            (Packed53.rangeOne case3MRow_1538_bind)
            (Packed53.rangeOne case3MRow_1539_bind)))
        (Packed53.rangeSplit 1542
          (Packed53.rangeSplit 1541
            (Packed53.rangeOne case3MRow_1540_bind)
            (Packed53.rangeOne case3MRow_1541_bind))
          (Packed53.rangeSplit 1543
            (Packed53.rangeOne case3MRow_1542_bind)
            (Packed53.rangeOne case3MRow_1543_bind))))
      (Packed53.rangeSplit 1548
        (Packed53.rangeSplit 1546
          (Packed53.rangeSplit 1545
            (Packed53.rangeOne case3MRow_1544_bind)
            (Packed53.rangeOne case3MRow_1545_bind))
          (Packed53.rangeSplit 1547
            (Packed53.rangeOne case3MRow_1546_bind)
            (Packed53.rangeOne case3MRow_1547_bind)))
        (Packed53.rangeSplit 1550
          (Packed53.rangeSplit 1549
            (Packed53.rangeOne case3MRow_1548_bind)
            (Packed53.rangeOne case3MRow_1549_bind))
          (Packed53.rangeSplit 1551
            (Packed53.rangeOne case3MRow_1550_bind)
            (Packed53.rangeOne case3MRow_1551_bind))))))

theorem case3Row_ok_c47 (i : ℕ) (h1 : 1520 ≤ i) (h2 : i < 1552) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_47.getD (i - 1520) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1536
    (Packed53.rangeSplit 1528
      (Packed53.rangeSplit 1524
        (Packed53.rangeSplit 1522
          (Packed53.rangeSplit 1521
            (Packed53.rangeOne case3Row_1520_ok)
            (Packed53.rangeOne case3Row_1521_ok))
          (Packed53.rangeSplit 1523
            (Packed53.rangeOne case3Row_1522_ok)
            (Packed53.rangeOne case3Row_1523_ok)))
        (Packed53.rangeSplit 1526
          (Packed53.rangeSplit 1525
            (Packed53.rangeOne case3Row_1524_ok)
            (Packed53.rangeOne case3Row_1525_ok))
          (Packed53.rangeSplit 1527
            (Packed53.rangeOne case3Row_1526_ok)
            (Packed53.rangeOne case3Row_1527_ok))))
      (Packed53.rangeSplit 1532
        (Packed53.rangeSplit 1530
          (Packed53.rangeSplit 1529
            (Packed53.rangeOne case3Row_1528_ok)
            (Packed53.rangeOne case3Row_1529_ok))
          (Packed53.rangeSplit 1531
            (Packed53.rangeOne case3Row_1530_ok)
            (Packed53.rangeOne case3Row_1531_ok)))
        (Packed53.rangeSplit 1534
          (Packed53.rangeSplit 1533
            (Packed53.rangeOne case3Row_1532_ok)
            (Packed53.rangeOne case3Row_1533_ok))
          (Packed53.rangeSplit 1535
            (Packed53.rangeOne case3Row_1534_ok)
            (Packed53.rangeOne case3Row_1535_ok)))))
    (Packed53.rangeSplit 1544
      (Packed53.rangeSplit 1540
        (Packed53.rangeSplit 1538
          (Packed53.rangeSplit 1537
            (Packed53.rangeOne case3Row_1536_ok)
            (Packed53.rangeOne case3Row_1537_ok))
          (Packed53.rangeSplit 1539
            (Packed53.rangeOne case3Row_1538_ok)
            (Packed53.rangeOne case3Row_1539_ok)))
        (Packed53.rangeSplit 1542
          (Packed53.rangeSplit 1541
            (Packed53.rangeOne case3Row_1540_ok)
            (Packed53.rangeOne case3Row_1541_ok))
          (Packed53.rangeSplit 1543
            (Packed53.rangeOne case3Row_1542_ok)
            (Packed53.rangeOne case3Row_1543_ok))))
      (Packed53.rangeSplit 1548
        (Packed53.rangeSplit 1546
          (Packed53.rangeSplit 1545
            (Packed53.rangeOne case3Row_1544_ok)
            (Packed53.rangeOne case3Row_1545_ok))
          (Packed53.rangeSplit 1547
            (Packed53.rangeOne case3Row_1546_ok)
            (Packed53.rangeOne case3Row_1547_ok)))
        (Packed53.rangeSplit 1550
          (Packed53.rangeSplit 1549
            (Packed53.rangeOne case3Row_1548_ok)
            (Packed53.rangeOne case3Row_1549_ok))
          (Packed53.rangeSplit 1551
            (Packed53.rangeOne case3Row_1550_ok)
            (Packed53.rangeOne case3Row_1551_ok))))))

end Conjectures.Erdos.P931
