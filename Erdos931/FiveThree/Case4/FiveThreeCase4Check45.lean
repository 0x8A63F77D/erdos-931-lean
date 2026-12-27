module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_1562 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1562 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1562_bind : case4MRow_1562 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1562 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1562_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1562 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1562_ok : checkLimbsB 32 4294967296 1009 1664 1562 0 (spComb 0 case4MRow_1562 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1563 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1563 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1563_bind : case4MRow_1563 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1563 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1563_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1563 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1563_ok : checkLimbsB 32 4294967296 1009 1664 1563 0 (spComb 0 case4MRow_1563 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1564 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1564 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1564_bind : case4MRow_1564 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1564 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1564_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1564 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1564_ok : checkLimbsB 32 4294967296 1009 1664 1564 0 (spComb 0 case4MRow_1564 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1565 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1565 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1565_bind : case4MRow_1565 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1565 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1565_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1565 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1565_ok : checkLimbsB 32 4294967296 1009 1664 1565 0 (spComb 0 case4MRow_1565 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1566 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1566 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1566_bind : case4MRow_1566 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1566 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1566_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1566 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1566_ok : checkLimbsB 32 4294967296 1009 1664 1566 0 (spComb 0 case4MRow_1566 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1567 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1567 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1567_bind : case4MRow_1567 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1567 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1567_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1567 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1567_ok : checkLimbsB 32 4294967296 1009 1664 1567 0 (spComb 0 case4MRow_1567 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1568 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1568 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1568_bind : case4MRow_1568 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1568 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1568_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1568 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1568_ok : checkLimbsB 32 4294967296 1009 1664 1568 0 (spComb 0 case4MRow_1568 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1569 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1569 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1569_bind : case4MRow_1569 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1569 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1569_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1569 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1569_ok : checkLimbsB 32 4294967296 1009 1664 1569 0 (spComb 0 case4MRow_1569 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1570 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1570 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1570_bind : case4MRow_1570 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1570 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1570_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1570 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1570_ok : checkLimbsB 32 4294967296 1009 1664 1570 0 (spComb 0 case4MRow_1570 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1571 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1571 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1571_bind : case4MRow_1571 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1571 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1571_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1571 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1571_ok : checkLimbsB 32 4294967296 1009 1664 1571 0 (spComb 0 case4MRow_1571 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1572 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1572 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1572_bind : case4MRow_1572 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1572 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1572_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1572 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1572_ok : checkLimbsB 32 4294967296 1009 1664 1572 0 (spComb 0 case4MRow_1572 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1573 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1573 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1573_bind : case4MRow_1573 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1573 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1573_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1573 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1573_ok : checkLimbsB 32 4294967296 1009 1664 1573 0 (spComb 0 case4MRow_1573 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1574 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1574 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1574_bind : case4MRow_1574 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1574 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1574_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1574 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1574_ok : checkLimbsB 32 4294967296 1009 1664 1574 0 (spComb 0 case4MRow_1574 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1575 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1575 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1575_bind : case4MRow_1575 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1575 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1575_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1575 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1575_ok : checkLimbsB 32 4294967296 1009 1664 1575 0 (spComb 0 case4MRow_1575 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1576 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1576 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1576_bind : case4MRow_1576 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1576 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1576_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1576 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1576_ok : checkLimbsB 32 4294967296 1009 1664 1576 0 (spComb 0 case4MRow_1576 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1577 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1577 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1577_bind : case4MRow_1577 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1577 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1577_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1577 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1577_ok : checkLimbsB 32 4294967296 1009 1664 1577 0 (spComb 0 case4MRow_1577 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1578 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1578 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1578_bind : case4MRow_1578 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1578 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1578_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1578 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1578_ok : checkLimbsB 32 4294967296 1009 1664 1578 0 (spComb 0 case4MRow_1578 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1579 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1579 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1579_bind : case4MRow_1579 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1579 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1579_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1579 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1579_ok : checkLimbsB 32 4294967296 1009 1664 1579 0 (spComb 0 case4MRow_1579 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1580 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1580 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1580_bind : case4MRow_1580 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1580 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1580_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1580 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1580_ok : checkLimbsB 32 4294967296 1009 1664 1580 0 (spComb 0 case4MRow_1580 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1581 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1581 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1581_bind : case4MRow_1581 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1581 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1581_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1581 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1581_ok : checkLimbsB 32 4294967296 1009 1664 1581 0 (spComb 0 case4MRow_1581 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1582 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1582 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1582_bind : case4MRow_1582 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1582 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1582_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1582 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1582_ok : checkLimbsB 32 4294967296 1009 1664 1582 0 (spComb 0 case4MRow_1582 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1583 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1583 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1583_bind : case4MRow_1583 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1583 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1583_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1583 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1583_ok : checkLimbsB 32 4294967296 1009 1664 1583 0 (spComb 0 case4MRow_1583 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1584 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1584 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1584_bind : case4MRow_1584 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1584 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1584_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1584 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1584_ok : checkLimbsB 32 4294967296 1009 1664 1584 0 (spComb 0 case4MRow_1584 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1585 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1585 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1585_bind : case4MRow_1585 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1585 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1585_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1585 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1585_ok : checkLimbsB 32 4294967296 1009 1664 1585 0 (spComb 0 case4MRow_1585 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1586 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1586 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1586_bind : case4MRow_1586 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1586 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1586_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1586 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1586_ok : checkLimbsB 32 4294967296 1009 1664 1586 0 (spComb 0 case4MRow_1586 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1587 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1587 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1587_bind : case4MRow_1587 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1587 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1587_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1587 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1587_ok : checkLimbsB 32 4294967296 1009 1664 1587 0 (spComb 0 case4MRow_1587 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1588 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1588 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1588_bind : case4MRow_1588 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1588 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1588_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1588 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1588_ok : checkLimbsB 32 4294967296 1009 1664 1588 0 (spComb 0 case4MRow_1588 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1589 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1589 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1589_bind : case4MRow_1589 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1589 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1589_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1589 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1589_ok : checkLimbsB 32 4294967296 1009 1664 1589 0 (spComb 0 case4MRow_1589 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1590 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1590 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1590_bind : case4MRow_1590 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1590 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1590_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1590 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1590_ok : checkLimbsB 32 4294967296 1009 1664 1590 0 (spComb 0 case4MRow_1590 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1591 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1591 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1591_bind : case4MRow_1591 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1591 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1591_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1591 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1591_ok : checkLimbsB 32 4294967296 1009 1664 1591 0 (spComb 0 case4MRow_1591 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1592 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1592 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1592_bind : case4MRow_1592 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1592 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1592_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1592 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1592_ok : checkLimbsB 32 4294967296 1009 1664 1592 0 (spComb 0 case4MRow_1592 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1593 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1593 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1593_bind : case4MRow_1593 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1593 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1593_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1593 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1593_ok : checkLimbsB 32 4294967296 1009 1664 1593 0 (spComb 0 case4MRow_1593 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1594 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1594 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1594_bind : case4MRow_1594 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1594 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1594_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1594 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1594_ok : checkLimbsB 32 4294967296 1009 1664 1594 0 (spComb 0 case4MRow_1594 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_45 : List (List ℕ) := [
  case4MRow_1562, case4MRow_1563, case4MRow_1564, case4MRow_1565, case4MRow_1566, case4MRow_1567, case4MRow_1568, case4MRow_1569,
  case4MRow_1570, case4MRow_1571, case4MRow_1572, case4MRow_1573, case4MRow_1574, case4MRow_1575, case4MRow_1576, case4MRow_1577,
  case4MRow_1578, case4MRow_1579, case4MRow_1580, case4MRow_1581, case4MRow_1582, case4MRow_1583, case4MRow_1584, case4MRow_1585,
  case4MRow_1586, case4MRow_1587, case4MRow_1588, case4MRow_1589, case4MRow_1590, case4MRow_1591, case4MRow_1592, case4MRow_1593,
  case4MRow_1594
]
theorem case4MRows_45_len : case4MRows_45.length = 33 := by simp only [case4MRows_45, List.length_cons, List.length_nil]

theorem case4NBound_c45 (i : ℕ) (h1 : 1562 ≤ i) (h2 : i < 1595) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1578
    (Packed53.rangeSplit 1570
      (Packed53.rangeSplit 1566
        (Packed53.rangeSplit 1564
          (Packed53.rangeSplit 1563
            (Packed53.rangeOne case4NBound_1562_ok)
            (Packed53.rangeOne case4NBound_1563_ok))
          (Packed53.rangeSplit 1565
            (Packed53.rangeOne case4NBound_1564_ok)
            (Packed53.rangeOne case4NBound_1565_ok)))
        (Packed53.rangeSplit 1568
          (Packed53.rangeSplit 1567
            (Packed53.rangeOne case4NBound_1566_ok)
            (Packed53.rangeOne case4NBound_1567_ok))
          (Packed53.rangeSplit 1569
            (Packed53.rangeOne case4NBound_1568_ok)
            (Packed53.rangeOne case4NBound_1569_ok))))
      (Packed53.rangeSplit 1574
        (Packed53.rangeSplit 1572
          (Packed53.rangeSplit 1571
            (Packed53.rangeOne case4NBound_1570_ok)
            (Packed53.rangeOne case4NBound_1571_ok))
          (Packed53.rangeSplit 1573
            (Packed53.rangeOne case4NBound_1572_ok)
            (Packed53.rangeOne case4NBound_1573_ok)))
        (Packed53.rangeSplit 1576
          (Packed53.rangeSplit 1575
            (Packed53.rangeOne case4NBound_1574_ok)
            (Packed53.rangeOne case4NBound_1575_ok))
          (Packed53.rangeSplit 1577
            (Packed53.rangeOne case4NBound_1576_ok)
            (Packed53.rangeOne case4NBound_1577_ok)))))
    (Packed53.rangeSplit 1586
      (Packed53.rangeSplit 1582
        (Packed53.rangeSplit 1580
          (Packed53.rangeSplit 1579
            (Packed53.rangeOne case4NBound_1578_ok)
            (Packed53.rangeOne case4NBound_1579_ok))
          (Packed53.rangeSplit 1581
            (Packed53.rangeOne case4NBound_1580_ok)
            (Packed53.rangeOne case4NBound_1581_ok)))
        (Packed53.rangeSplit 1584
          (Packed53.rangeSplit 1583
            (Packed53.rangeOne case4NBound_1582_ok)
            (Packed53.rangeOne case4NBound_1583_ok))
          (Packed53.rangeSplit 1585
            (Packed53.rangeOne case4NBound_1584_ok)
            (Packed53.rangeOne case4NBound_1585_ok))))
      (Packed53.rangeSplit 1590
        (Packed53.rangeSplit 1588
          (Packed53.rangeSplit 1587
            (Packed53.rangeOne case4NBound_1586_ok)
            (Packed53.rangeOne case4NBound_1587_ok))
          (Packed53.rangeSplit 1589
            (Packed53.rangeOne case4NBound_1588_ok)
            (Packed53.rangeOne case4NBound_1589_ok)))
        (Packed53.rangeSplit 1592
          (Packed53.rangeSplit 1591
            (Packed53.rangeOne case4NBound_1590_ok)
            (Packed53.rangeOne case4NBound_1591_ok))
          (Packed53.rangeSplit 1593
            (Packed53.rangeOne case4NBound_1592_ok)
            (Packed53.rangeSplit 1594
              (Packed53.rangeOne case4NBound_1593_ok)
              (Packed53.rangeOne case4NBound_1594_ok)))))))

theorem case4MRow_bind_c45 (i : ℕ) (h1 : 1562 ≤ i) (h2 : i < 1595) :
    case4MRows_45.getD (i - 1562) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1578
    (Packed53.rangeSplit 1570
      (Packed53.rangeSplit 1566
        (Packed53.rangeSplit 1564
          (Packed53.rangeSplit 1563
            (Packed53.rangeOne case4MRow_1562_bind)
            (Packed53.rangeOne case4MRow_1563_bind))
          (Packed53.rangeSplit 1565
            (Packed53.rangeOne case4MRow_1564_bind)
            (Packed53.rangeOne case4MRow_1565_bind)))
        (Packed53.rangeSplit 1568
          (Packed53.rangeSplit 1567
            (Packed53.rangeOne case4MRow_1566_bind)
            (Packed53.rangeOne case4MRow_1567_bind))
          (Packed53.rangeSplit 1569
            (Packed53.rangeOne case4MRow_1568_bind)
            (Packed53.rangeOne case4MRow_1569_bind))))
      (Packed53.rangeSplit 1574
        (Packed53.rangeSplit 1572
          (Packed53.rangeSplit 1571
            (Packed53.rangeOne case4MRow_1570_bind)
            (Packed53.rangeOne case4MRow_1571_bind))
          (Packed53.rangeSplit 1573
            (Packed53.rangeOne case4MRow_1572_bind)
            (Packed53.rangeOne case4MRow_1573_bind)))
        (Packed53.rangeSplit 1576
          (Packed53.rangeSplit 1575
            (Packed53.rangeOne case4MRow_1574_bind)
            (Packed53.rangeOne case4MRow_1575_bind))
          (Packed53.rangeSplit 1577
            (Packed53.rangeOne case4MRow_1576_bind)
            (Packed53.rangeOne case4MRow_1577_bind)))))
    (Packed53.rangeSplit 1586
      (Packed53.rangeSplit 1582
        (Packed53.rangeSplit 1580
          (Packed53.rangeSplit 1579
            (Packed53.rangeOne case4MRow_1578_bind)
            (Packed53.rangeOne case4MRow_1579_bind))
          (Packed53.rangeSplit 1581
            (Packed53.rangeOne case4MRow_1580_bind)
            (Packed53.rangeOne case4MRow_1581_bind)))
        (Packed53.rangeSplit 1584
          (Packed53.rangeSplit 1583
            (Packed53.rangeOne case4MRow_1582_bind)
            (Packed53.rangeOne case4MRow_1583_bind))
          (Packed53.rangeSplit 1585
            (Packed53.rangeOne case4MRow_1584_bind)
            (Packed53.rangeOne case4MRow_1585_bind))))
      (Packed53.rangeSplit 1590
        (Packed53.rangeSplit 1588
          (Packed53.rangeSplit 1587
            (Packed53.rangeOne case4MRow_1586_bind)
            (Packed53.rangeOne case4MRow_1587_bind))
          (Packed53.rangeSplit 1589
            (Packed53.rangeOne case4MRow_1588_bind)
            (Packed53.rangeOne case4MRow_1589_bind)))
        (Packed53.rangeSplit 1592
          (Packed53.rangeSplit 1591
            (Packed53.rangeOne case4MRow_1590_bind)
            (Packed53.rangeOne case4MRow_1591_bind))
          (Packed53.rangeSplit 1593
            (Packed53.rangeOne case4MRow_1592_bind)
            (Packed53.rangeSplit 1594
              (Packed53.rangeOne case4MRow_1593_bind)
              (Packed53.rangeOne case4MRow_1594_bind)))))))

theorem case4Row_ok_c45 (i : ℕ) (h1 : 1562 ≤ i) (h2 : i < 1595) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_45.getD (i - 1562) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1578
    (Packed53.rangeSplit 1570
      (Packed53.rangeSplit 1566
        (Packed53.rangeSplit 1564
          (Packed53.rangeSplit 1563
            (Packed53.rangeOne case4Row_1562_ok)
            (Packed53.rangeOne case4Row_1563_ok))
          (Packed53.rangeSplit 1565
            (Packed53.rangeOne case4Row_1564_ok)
            (Packed53.rangeOne case4Row_1565_ok)))
        (Packed53.rangeSplit 1568
          (Packed53.rangeSplit 1567
            (Packed53.rangeOne case4Row_1566_ok)
            (Packed53.rangeOne case4Row_1567_ok))
          (Packed53.rangeSplit 1569
            (Packed53.rangeOne case4Row_1568_ok)
            (Packed53.rangeOne case4Row_1569_ok))))
      (Packed53.rangeSplit 1574
        (Packed53.rangeSplit 1572
          (Packed53.rangeSplit 1571
            (Packed53.rangeOne case4Row_1570_ok)
            (Packed53.rangeOne case4Row_1571_ok))
          (Packed53.rangeSplit 1573
            (Packed53.rangeOne case4Row_1572_ok)
            (Packed53.rangeOne case4Row_1573_ok)))
        (Packed53.rangeSplit 1576
          (Packed53.rangeSplit 1575
            (Packed53.rangeOne case4Row_1574_ok)
            (Packed53.rangeOne case4Row_1575_ok))
          (Packed53.rangeSplit 1577
            (Packed53.rangeOne case4Row_1576_ok)
            (Packed53.rangeOne case4Row_1577_ok)))))
    (Packed53.rangeSplit 1586
      (Packed53.rangeSplit 1582
        (Packed53.rangeSplit 1580
          (Packed53.rangeSplit 1579
            (Packed53.rangeOne case4Row_1578_ok)
            (Packed53.rangeOne case4Row_1579_ok))
          (Packed53.rangeSplit 1581
            (Packed53.rangeOne case4Row_1580_ok)
            (Packed53.rangeOne case4Row_1581_ok)))
        (Packed53.rangeSplit 1584
          (Packed53.rangeSplit 1583
            (Packed53.rangeOne case4Row_1582_ok)
            (Packed53.rangeOne case4Row_1583_ok))
          (Packed53.rangeSplit 1585
            (Packed53.rangeOne case4Row_1584_ok)
            (Packed53.rangeOne case4Row_1585_ok))))
      (Packed53.rangeSplit 1590
        (Packed53.rangeSplit 1588
          (Packed53.rangeSplit 1587
            (Packed53.rangeOne case4Row_1586_ok)
            (Packed53.rangeOne case4Row_1587_ok))
          (Packed53.rangeSplit 1589
            (Packed53.rangeOne case4Row_1588_ok)
            (Packed53.rangeOne case4Row_1589_ok)))
        (Packed53.rangeSplit 1592
          (Packed53.rangeSplit 1591
            (Packed53.rangeOne case4Row_1590_ok)
            (Packed53.rangeOne case4Row_1591_ok))
          (Packed53.rangeSplit 1593
            (Packed53.rangeOne case4Row_1592_ok)
            (Packed53.rangeSplit 1594
              (Packed53.rangeOne case4Row_1593_ok)
              (Packed53.rangeOne case4Row_1594_ok)))))))

end Conjectures.Erdos.P931
