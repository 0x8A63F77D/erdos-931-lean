module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1526 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1526 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1526_bind : case9MRow_1526 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1526 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1526_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1526 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1526_ok : checkLimbsB 32 4294967296 1009 1919 1526 0 (spComb 0 case9MRow_1526 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1527 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1527 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1527_bind : case9MRow_1527 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1527 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1527_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1527 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1527_ok : checkLimbsB 32 4294967296 1009 1919 1527 0 (spComb 0 case9MRow_1527 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1528 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1528 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1528_bind : case9MRow_1528 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1528 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1528_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1528 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1528_ok : checkLimbsB 32 4294967296 1009 1919 1528 0 (spComb 0 case9MRow_1528 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1529 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1529 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1529_bind : case9MRow_1529 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1529 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1529_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1529 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1529_ok : checkLimbsB 32 4294967296 1009 1919 1529 0 (spComb 0 case9MRow_1529 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1530 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1530 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1530_bind : case9MRow_1530 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1530 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1530_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1530 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1530_ok : checkLimbsB 32 4294967296 1009 1919 1530 0 (spComb 0 case9MRow_1530 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1531 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1531 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1531_bind : case9MRow_1531 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1531 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1531_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1531 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1531_ok : checkLimbsB 32 4294967296 1009 1919 1531 0 (spComb 0 case9MRow_1531 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1532 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1532 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1532_bind : case9MRow_1532 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1532 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1532_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1532 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1532_ok : checkLimbsB 32 4294967296 1009 1919 1532 0 (spComb 0 case9MRow_1532 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1533 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1533 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1533_bind : case9MRow_1533 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1533 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1533_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1533 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1533_ok : checkLimbsB 32 4294967296 1009 1919 1533 0 (spComb 0 case9MRow_1533 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1534 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1534 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1534_bind : case9MRow_1534 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1534 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1534_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1534 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1534_ok : checkLimbsB 32 4294967296 1009 1919 1534 0 (spComb 0 case9MRow_1534 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1535 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1535 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1535_bind : case9MRow_1535 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1535 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1535_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1535 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1535_ok : checkLimbsB 32 4294967296 1009 1919 1535 0 (spComb 0 case9MRow_1535 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1536 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1536 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1536_bind : case9MRow_1536 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1536 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1536_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1536 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1536_ok : checkLimbsB 32 4294967296 1009 1919 1536 0 (spComb 0 case9MRow_1536 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1537 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1537 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1537_bind : case9MRow_1537 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1537 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1537_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1537 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1537_ok : checkLimbsB 32 4294967296 1009 1919 1537 0 (spComb 0 case9MRow_1537 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1538 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1538 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1538_bind : case9MRow_1538 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1538 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1538_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1538 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1538_ok : checkLimbsB 32 4294967296 1009 1919 1538 0 (spComb 0 case9MRow_1538 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1539 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1539 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1539_bind : case9MRow_1539 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1539 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1539_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1539 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1539_ok : checkLimbsB 32 4294967296 1009 1919 1539 0 (spComb 0 case9MRow_1539 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1540 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1540 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1540_bind : case9MRow_1540 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1540 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1540_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1540 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1540_ok : checkLimbsB 32 4294967296 1009 1919 1540 0 (spComb 0 case9MRow_1540 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1541 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1541 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1541_bind : case9MRow_1541 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1541 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1541_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1541 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1541_ok : checkLimbsB 32 4294967296 1009 1919 1541 0 (spComb 0 case9MRow_1541 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1542 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1542 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1542_bind : case9MRow_1542 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1542 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1542_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1542 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1542_ok : checkLimbsB 32 4294967296 1009 1919 1542 0 (spComb 0 case9MRow_1542 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1543 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1543 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1543_bind : case9MRow_1543 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1543 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1543_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1543 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1543_ok : checkLimbsB 32 4294967296 1009 1919 1543 0 (spComb 0 case9MRow_1543 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1544 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1544 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1544_bind : case9MRow_1544 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1544 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1544_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1544 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1544_ok : checkLimbsB 32 4294967296 1009 1919 1544 0 (spComb 0 case9MRow_1544 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1545 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1545 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1545_bind : case9MRow_1545 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1545 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1545_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1545 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1545_ok : checkLimbsB 32 4294967296 1009 1919 1545 0 (spComb 0 case9MRow_1545 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1546 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1546 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1546_bind : case9MRow_1546 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1546 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1546_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1546 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1546_ok : checkLimbsB 32 4294967296 1009 1919 1546 0 (spComb 0 case9MRow_1546 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
