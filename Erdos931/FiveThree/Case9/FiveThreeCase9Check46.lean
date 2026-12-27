module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1547 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1547 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1547_bind : case9MRow_1547 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1547 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1547_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1547 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1547_ok : checkLimbsB 32 4294967296 1009 1919 1547 0 (spComb 0 case9MRow_1547 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1548 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1548 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1548_bind : case9MRow_1548 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1548 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1548_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1548 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1548_ok : checkLimbsB 32 4294967296 1009 1919 1548 0 (spComb 0 case9MRow_1548 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1549 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1549 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1549_bind : case9MRow_1549 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1549 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1549_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1549 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1549_ok : checkLimbsB 32 4294967296 1009 1919 1549 0 (spComb 0 case9MRow_1549 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1550 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1550 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1550_bind : case9MRow_1550 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1550 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1550_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1550 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1550_ok : checkLimbsB 32 4294967296 1009 1919 1550 0 (spComb 0 case9MRow_1550 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1551 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1551 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1551_bind : case9MRow_1551 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1551 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1551_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1551 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1551_ok : checkLimbsB 32 4294967296 1009 1919 1551 0 (spComb 0 case9MRow_1551 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1552 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1552 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1552_bind : case9MRow_1552 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1552 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1552_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1552 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1552_ok : checkLimbsB 32 4294967296 1009 1919 1552 0 (spComb 0 case9MRow_1552 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1553 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1553 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1553_bind : case9MRow_1553 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1553 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1553_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1553 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1553_ok : checkLimbsB 32 4294967296 1009 1919 1553 0 (spComb 0 case9MRow_1553 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1554 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1554 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1554_bind : case9MRow_1554 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1554 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1554_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1554 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1554_ok : checkLimbsB 32 4294967296 1009 1919 1554 0 (spComb 0 case9MRow_1554 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1555 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1555 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1555_bind : case9MRow_1555 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1555 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1555_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1555 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1555_ok : checkLimbsB 32 4294967296 1009 1919 1555 0 (spComb 0 case9MRow_1555 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1556 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1556 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1556_bind : case9MRow_1556 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1556 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1556_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1556 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1556_ok : checkLimbsB 32 4294967296 1009 1919 1556 0 (spComb 0 case9MRow_1556 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1557 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1557 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1557_bind : case9MRow_1557 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1557 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1557_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1557 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1557_ok : checkLimbsB 32 4294967296 1009 1919 1557 0 (spComb 0 case9MRow_1557 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1558 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1558 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1558_bind : case9MRow_1558 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1558 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1558_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1558 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1558_ok : checkLimbsB 32 4294967296 1009 1919 1558 0 (spComb 0 case9MRow_1558 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1559 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1559 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1559_bind : case9MRow_1559 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1559 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1559_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1559 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1559_ok : checkLimbsB 32 4294967296 1009 1919 1559 0 (spComb 0 case9MRow_1559 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1560 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1560 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1560_bind : case9MRow_1560 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1560 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1560_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1560 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1560_ok : checkLimbsB 32 4294967296 1009 1919 1560 0 (spComb 0 case9MRow_1560 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1561 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1561 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1561_bind : case9MRow_1561 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1561 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1561_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1561 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1561_ok : checkLimbsB 32 4294967296 1009 1919 1561 0 (spComb 0 case9MRow_1561 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1562 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1562 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1562_bind : case9MRow_1562 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1562 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1562_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1562 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1562_ok : checkLimbsB 32 4294967296 1009 1919 1562 0 (spComb 0 case9MRow_1562 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1563 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1563 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1563_bind : case9MRow_1563 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1563 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1563_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1563 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1563_ok : checkLimbsB 32 4294967296 1009 1919 1563 0 (spComb 0 case9MRow_1563 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1564 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1564 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1564_bind : case9MRow_1564 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1564 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1564_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1564 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1564_ok : checkLimbsB 32 4294967296 1009 1919 1564 0 (spComb 0 case9MRow_1564 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
