module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_1529 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1529 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1529_bind : case4MRow_1529 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1529 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1529_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1529 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1529_ok : checkLimbsB 32 4294967296 1009 1664 1529 0 (spComb 0 case4MRow_1529 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1530 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1530 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1530_bind : case4MRow_1530 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1530 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1530_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1530 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1530_ok : checkLimbsB 32 4294967296 1009 1664 1530 0 (spComb 0 case4MRow_1530 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1531 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1531 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1531_bind : case4MRow_1531 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1531 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1531_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1531 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1531_ok : checkLimbsB 32 4294967296 1009 1664 1531 0 (spComb 0 case4MRow_1531 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1532 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1532 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1532_bind : case4MRow_1532 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1532 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1532_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1532 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1532_ok : checkLimbsB 32 4294967296 1009 1664 1532 0 (spComb 0 case4MRow_1532 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1533 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1533 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1533_bind : case4MRow_1533 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1533 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1533_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1533 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1533_ok : checkLimbsB 32 4294967296 1009 1664 1533 0 (spComb 0 case4MRow_1533 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1534 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1534 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1534_bind : case4MRow_1534 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1534 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1534_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1534 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1534_ok : checkLimbsB 32 4294967296 1009 1664 1534 0 (spComb 0 case4MRow_1534 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1535 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1535 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1535_bind : case4MRow_1535 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1535 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1535_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1535 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1535_ok : checkLimbsB 32 4294967296 1009 1664 1535 0 (spComb 0 case4MRow_1535 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1536 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1536 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1536_bind : case4MRow_1536 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1536 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1536_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1536 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1536_ok : checkLimbsB 32 4294967296 1009 1664 1536 0 (spComb 0 case4MRow_1536 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1537 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1537 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1537_bind : case4MRow_1537 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1537 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1537_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1537 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1537_ok : checkLimbsB 32 4294967296 1009 1664 1537 0 (spComb 0 case4MRow_1537 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1538 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1538 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1538_bind : case4MRow_1538 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1538 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1538_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1538 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1538_ok : checkLimbsB 32 4294967296 1009 1664 1538 0 (spComb 0 case4MRow_1538 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1539 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1539 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1539_bind : case4MRow_1539 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1539 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1539_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1539 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1539_ok : checkLimbsB 32 4294967296 1009 1664 1539 0 (spComb 0 case4MRow_1539 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1540 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1540 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1540_bind : case4MRow_1540 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1540 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1540_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1540 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1540_ok : checkLimbsB 32 4294967296 1009 1664 1540 0 (spComb 0 case4MRow_1540 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1541 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1541 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1541_bind : case4MRow_1541 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1541 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1541_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1541 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1541_ok : checkLimbsB 32 4294967296 1009 1664 1541 0 (spComb 0 case4MRow_1541 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1542 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1542 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1542_bind : case4MRow_1542 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1542 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1542_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1542 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1542_ok : checkLimbsB 32 4294967296 1009 1664 1542 0 (spComb 0 case4MRow_1542 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1543 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1543 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1543_bind : case4MRow_1543 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1543 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1543_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1543 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1543_ok : checkLimbsB 32 4294967296 1009 1664 1543 0 (spComb 0 case4MRow_1543 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1544 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1544 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1544_bind : case4MRow_1544 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1544 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1544_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1544 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1544_ok : checkLimbsB 32 4294967296 1009 1664 1544 0 (spComb 0 case4MRow_1544 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1545 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1545 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1545_bind : case4MRow_1545 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1545 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1545_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1545 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1545_ok : checkLimbsB 32 4294967296 1009 1664 1545 0 (spComb 0 case4MRow_1545 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1546 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1546 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1546_bind : case4MRow_1546 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1546 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1546_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1546 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1546_ok : checkLimbsB 32 4294967296 1009 1664 1546 0 (spComb 0 case4MRow_1546 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1547 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1547 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1547_bind : case4MRow_1547 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1547 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1547_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1547 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1547_ok : checkLimbsB 32 4294967296 1009 1664 1547 0 (spComb 0 case4MRow_1547 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1548 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1548 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1548_bind : case4MRow_1548 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1548 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1548_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1548 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1548_ok : checkLimbsB 32 4294967296 1009 1664 1548 0 (spComb 0 case4MRow_1548 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1549 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1549 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1549_bind : case4MRow_1549 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1549 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1549_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1549 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1549_ok : checkLimbsB 32 4294967296 1009 1664 1549 0 (spComb 0 case4MRow_1549 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1550 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1550 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1550_bind : case4MRow_1550 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1550 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1550_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1550 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1550_ok : checkLimbsB 32 4294967296 1009 1664 1550 0 (spComb 0 case4MRow_1550 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1551 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1551 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1551_bind : case4MRow_1551 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1551 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1551_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1551 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1551_ok : checkLimbsB 32 4294967296 1009 1664 1551 0 (spComb 0 case4MRow_1551 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1552 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1552 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1552_bind : case4MRow_1552 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1552 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1552_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1552 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1552_ok : checkLimbsB 32 4294967296 1009 1664 1552 0 (spComb 0 case4MRow_1552 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1553 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1553 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1553_bind : case4MRow_1553 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1553 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1553_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1553 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1553_ok : checkLimbsB 32 4294967296 1009 1664 1553 0 (spComb 0 case4MRow_1553 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1554 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1554 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1554_bind : case4MRow_1554 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1554 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1554_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1554 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1554_ok : checkLimbsB 32 4294967296 1009 1664 1554 0 (spComb 0 case4MRow_1554 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1555 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1555 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1555_bind : case4MRow_1555 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1555 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1555_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1555 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1555_ok : checkLimbsB 32 4294967296 1009 1664 1555 0 (spComb 0 case4MRow_1555 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1556 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1556 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1556_bind : case4MRow_1556 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1556 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1556_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1556 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1556_ok : checkLimbsB 32 4294967296 1009 1664 1556 0 (spComb 0 case4MRow_1556 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1557 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1557 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1557_bind : case4MRow_1557 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1557 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1557_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1557 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1557_ok : checkLimbsB 32 4294967296 1009 1664 1557 0 (spComb 0 case4MRow_1557 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1558 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1558 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1558_bind : case4MRow_1558 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1558 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1558_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1558 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1558_ok : checkLimbsB 32 4294967296 1009 1664 1558 0 (spComb 0 case4MRow_1558 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1559 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1559 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1559_bind : case4MRow_1559 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1559 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1559_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1559 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1559_ok : checkLimbsB 32 4294967296 1009 1664 1559 0 (spComb 0 case4MRow_1559 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1560 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1560 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1560_bind : case4MRow_1560 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1560 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1560_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1560 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1560_ok : checkLimbsB 32 4294967296 1009 1664 1560 0 (spComb 0 case4MRow_1560 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1561 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1561 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1561_bind : case4MRow_1561 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1561 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1561_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1561 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1561_ok : checkLimbsB 32 4294967296 1009 1664 1561 0 (spComb 0 case4MRow_1561 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_44 : List (List ℕ) := [
  case4MRow_1529, case4MRow_1530, case4MRow_1531, case4MRow_1532, case4MRow_1533, case4MRow_1534, case4MRow_1535, case4MRow_1536,
  case4MRow_1537, case4MRow_1538, case4MRow_1539, case4MRow_1540, case4MRow_1541, case4MRow_1542, case4MRow_1543, case4MRow_1544,
  case4MRow_1545, case4MRow_1546, case4MRow_1547, case4MRow_1548, case4MRow_1549, case4MRow_1550, case4MRow_1551, case4MRow_1552,
  case4MRow_1553, case4MRow_1554, case4MRow_1555, case4MRow_1556, case4MRow_1557, case4MRow_1558, case4MRow_1559, case4MRow_1560,
  case4MRow_1561
]
theorem case4MRows_44_len : case4MRows_44.length = 33 := by simp only [case4MRows_44, List.length_cons, List.length_nil]

theorem case4NBound_c44 (i : ℕ) (h1 : 1529 ≤ i) (h2 : i < 1562) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1545
    (Packed53.rangeSplit 1537
      (Packed53.rangeSplit 1533
        (Packed53.rangeSplit 1531
          (Packed53.rangeSplit 1530
            (Packed53.rangeOne case4NBound_1529_ok)
            (Packed53.rangeOne case4NBound_1530_ok))
          (Packed53.rangeSplit 1532
            (Packed53.rangeOne case4NBound_1531_ok)
            (Packed53.rangeOne case4NBound_1532_ok)))
        (Packed53.rangeSplit 1535
          (Packed53.rangeSplit 1534
            (Packed53.rangeOne case4NBound_1533_ok)
            (Packed53.rangeOne case4NBound_1534_ok))
          (Packed53.rangeSplit 1536
            (Packed53.rangeOne case4NBound_1535_ok)
            (Packed53.rangeOne case4NBound_1536_ok))))
      (Packed53.rangeSplit 1541
        (Packed53.rangeSplit 1539
          (Packed53.rangeSplit 1538
            (Packed53.rangeOne case4NBound_1537_ok)
            (Packed53.rangeOne case4NBound_1538_ok))
          (Packed53.rangeSplit 1540
            (Packed53.rangeOne case4NBound_1539_ok)
            (Packed53.rangeOne case4NBound_1540_ok)))
        (Packed53.rangeSplit 1543
          (Packed53.rangeSplit 1542
            (Packed53.rangeOne case4NBound_1541_ok)
            (Packed53.rangeOne case4NBound_1542_ok))
          (Packed53.rangeSplit 1544
            (Packed53.rangeOne case4NBound_1543_ok)
            (Packed53.rangeOne case4NBound_1544_ok)))))
    (Packed53.rangeSplit 1553
      (Packed53.rangeSplit 1549
        (Packed53.rangeSplit 1547
          (Packed53.rangeSplit 1546
            (Packed53.rangeOne case4NBound_1545_ok)
            (Packed53.rangeOne case4NBound_1546_ok))
          (Packed53.rangeSplit 1548
            (Packed53.rangeOne case4NBound_1547_ok)
            (Packed53.rangeOne case4NBound_1548_ok)))
        (Packed53.rangeSplit 1551
          (Packed53.rangeSplit 1550
            (Packed53.rangeOne case4NBound_1549_ok)
            (Packed53.rangeOne case4NBound_1550_ok))
          (Packed53.rangeSplit 1552
            (Packed53.rangeOne case4NBound_1551_ok)
            (Packed53.rangeOne case4NBound_1552_ok))))
      (Packed53.rangeSplit 1557
        (Packed53.rangeSplit 1555
          (Packed53.rangeSplit 1554
            (Packed53.rangeOne case4NBound_1553_ok)
            (Packed53.rangeOne case4NBound_1554_ok))
          (Packed53.rangeSplit 1556
            (Packed53.rangeOne case4NBound_1555_ok)
            (Packed53.rangeOne case4NBound_1556_ok)))
        (Packed53.rangeSplit 1559
          (Packed53.rangeSplit 1558
            (Packed53.rangeOne case4NBound_1557_ok)
            (Packed53.rangeOne case4NBound_1558_ok))
          (Packed53.rangeSplit 1560
            (Packed53.rangeOne case4NBound_1559_ok)
            (Packed53.rangeSplit 1561
              (Packed53.rangeOne case4NBound_1560_ok)
              (Packed53.rangeOne case4NBound_1561_ok)))))))

theorem case4MRow_bind_c44 (i : ℕ) (h1 : 1529 ≤ i) (h2 : i < 1562) :
    case4MRows_44.getD (i - 1529) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1545
    (Packed53.rangeSplit 1537
      (Packed53.rangeSplit 1533
        (Packed53.rangeSplit 1531
          (Packed53.rangeSplit 1530
            (Packed53.rangeOne case4MRow_1529_bind)
            (Packed53.rangeOne case4MRow_1530_bind))
          (Packed53.rangeSplit 1532
            (Packed53.rangeOne case4MRow_1531_bind)
            (Packed53.rangeOne case4MRow_1532_bind)))
        (Packed53.rangeSplit 1535
          (Packed53.rangeSplit 1534
            (Packed53.rangeOne case4MRow_1533_bind)
            (Packed53.rangeOne case4MRow_1534_bind))
          (Packed53.rangeSplit 1536
            (Packed53.rangeOne case4MRow_1535_bind)
            (Packed53.rangeOne case4MRow_1536_bind))))
      (Packed53.rangeSplit 1541
        (Packed53.rangeSplit 1539
          (Packed53.rangeSplit 1538
            (Packed53.rangeOne case4MRow_1537_bind)
            (Packed53.rangeOne case4MRow_1538_bind))
          (Packed53.rangeSplit 1540
            (Packed53.rangeOne case4MRow_1539_bind)
            (Packed53.rangeOne case4MRow_1540_bind)))
        (Packed53.rangeSplit 1543
          (Packed53.rangeSplit 1542
            (Packed53.rangeOne case4MRow_1541_bind)
            (Packed53.rangeOne case4MRow_1542_bind))
          (Packed53.rangeSplit 1544
            (Packed53.rangeOne case4MRow_1543_bind)
            (Packed53.rangeOne case4MRow_1544_bind)))))
    (Packed53.rangeSplit 1553
      (Packed53.rangeSplit 1549
        (Packed53.rangeSplit 1547
          (Packed53.rangeSplit 1546
            (Packed53.rangeOne case4MRow_1545_bind)
            (Packed53.rangeOne case4MRow_1546_bind))
          (Packed53.rangeSplit 1548
            (Packed53.rangeOne case4MRow_1547_bind)
            (Packed53.rangeOne case4MRow_1548_bind)))
        (Packed53.rangeSplit 1551
          (Packed53.rangeSplit 1550
            (Packed53.rangeOne case4MRow_1549_bind)
            (Packed53.rangeOne case4MRow_1550_bind))
          (Packed53.rangeSplit 1552
            (Packed53.rangeOne case4MRow_1551_bind)
            (Packed53.rangeOne case4MRow_1552_bind))))
      (Packed53.rangeSplit 1557
        (Packed53.rangeSplit 1555
          (Packed53.rangeSplit 1554
            (Packed53.rangeOne case4MRow_1553_bind)
            (Packed53.rangeOne case4MRow_1554_bind))
          (Packed53.rangeSplit 1556
            (Packed53.rangeOne case4MRow_1555_bind)
            (Packed53.rangeOne case4MRow_1556_bind)))
        (Packed53.rangeSplit 1559
          (Packed53.rangeSplit 1558
            (Packed53.rangeOne case4MRow_1557_bind)
            (Packed53.rangeOne case4MRow_1558_bind))
          (Packed53.rangeSplit 1560
            (Packed53.rangeOne case4MRow_1559_bind)
            (Packed53.rangeSplit 1561
              (Packed53.rangeOne case4MRow_1560_bind)
              (Packed53.rangeOne case4MRow_1561_bind)))))))

theorem case4Row_ok_c44 (i : ℕ) (h1 : 1529 ≤ i) (h2 : i < 1562) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_44.getD (i - 1529) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1545
    (Packed53.rangeSplit 1537
      (Packed53.rangeSplit 1533
        (Packed53.rangeSplit 1531
          (Packed53.rangeSplit 1530
            (Packed53.rangeOne case4Row_1529_ok)
            (Packed53.rangeOne case4Row_1530_ok))
          (Packed53.rangeSplit 1532
            (Packed53.rangeOne case4Row_1531_ok)
            (Packed53.rangeOne case4Row_1532_ok)))
        (Packed53.rangeSplit 1535
          (Packed53.rangeSplit 1534
            (Packed53.rangeOne case4Row_1533_ok)
            (Packed53.rangeOne case4Row_1534_ok))
          (Packed53.rangeSplit 1536
            (Packed53.rangeOne case4Row_1535_ok)
            (Packed53.rangeOne case4Row_1536_ok))))
      (Packed53.rangeSplit 1541
        (Packed53.rangeSplit 1539
          (Packed53.rangeSplit 1538
            (Packed53.rangeOne case4Row_1537_ok)
            (Packed53.rangeOne case4Row_1538_ok))
          (Packed53.rangeSplit 1540
            (Packed53.rangeOne case4Row_1539_ok)
            (Packed53.rangeOne case4Row_1540_ok)))
        (Packed53.rangeSplit 1543
          (Packed53.rangeSplit 1542
            (Packed53.rangeOne case4Row_1541_ok)
            (Packed53.rangeOne case4Row_1542_ok))
          (Packed53.rangeSplit 1544
            (Packed53.rangeOne case4Row_1543_ok)
            (Packed53.rangeOne case4Row_1544_ok)))))
    (Packed53.rangeSplit 1553
      (Packed53.rangeSplit 1549
        (Packed53.rangeSplit 1547
          (Packed53.rangeSplit 1546
            (Packed53.rangeOne case4Row_1545_ok)
            (Packed53.rangeOne case4Row_1546_ok))
          (Packed53.rangeSplit 1548
            (Packed53.rangeOne case4Row_1547_ok)
            (Packed53.rangeOne case4Row_1548_ok)))
        (Packed53.rangeSplit 1551
          (Packed53.rangeSplit 1550
            (Packed53.rangeOne case4Row_1549_ok)
            (Packed53.rangeOne case4Row_1550_ok))
          (Packed53.rangeSplit 1552
            (Packed53.rangeOne case4Row_1551_ok)
            (Packed53.rangeOne case4Row_1552_ok))))
      (Packed53.rangeSplit 1557
        (Packed53.rangeSplit 1555
          (Packed53.rangeSplit 1554
            (Packed53.rangeOne case4Row_1553_ok)
            (Packed53.rangeOne case4Row_1554_ok))
          (Packed53.rangeSplit 1556
            (Packed53.rangeOne case4Row_1555_ok)
            (Packed53.rangeOne case4Row_1556_ok)))
        (Packed53.rangeSplit 1559
          (Packed53.rangeSplit 1558
            (Packed53.rangeOne case4Row_1557_ok)
            (Packed53.rangeOne case4Row_1558_ok))
          (Packed53.rangeSplit 1560
            (Packed53.rangeOne case4Row_1559_ok)
            (Packed53.rangeSplit 1561
              (Packed53.rangeOne case4Row_1560_ok)
              (Packed53.rangeOne case4Row_1561_ok)))))))

end Conjectures.Erdos.P931
