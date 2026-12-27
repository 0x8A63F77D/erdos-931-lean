module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1565 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1565 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1565_bind : case9MRow_1565 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1565 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1565_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1565 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1565_ok : checkLimbsB 32 4294967296 1009 1919 1565 0 (spComb 0 case9MRow_1565 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1566 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1566 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1566_bind : case9MRow_1566 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1566 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1566_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1566 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1566_ok : checkLimbsB 32 4294967296 1009 1919 1566 0 (spComb 0 case9MRow_1566 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1567 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1567 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1567_bind : case9MRow_1567 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1567 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1567_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1567 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1567_ok : checkLimbsB 32 4294967296 1009 1919 1567 0 (spComb 0 case9MRow_1567 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1568 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1568 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1568_bind : case9MRow_1568 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1568 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1568_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1568 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1568_ok : checkLimbsB 32 4294967296 1009 1919 1568 0 (spComb 0 case9MRow_1568 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1569 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1569 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1569_bind : case9MRow_1569 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1569 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1569_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1569 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1569_ok : checkLimbsB 32 4294967296 1009 1919 1569 0 (spComb 0 case9MRow_1569 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1570 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1570 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1570_bind : case9MRow_1570 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1570 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1570_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1570 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1570_ok : checkLimbsB 32 4294967296 1009 1919 1570 0 (spComb 0 case9MRow_1570 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1571 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1571 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1571_bind : case9MRow_1571 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1571 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1571_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1571 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1571_ok : checkLimbsB 32 4294967296 1009 1919 1571 0 (spComb 0 case9MRow_1571 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1572 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1572 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1572_bind : case9MRow_1572 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1572 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1572_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1572 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1572_ok : checkLimbsB 32 4294967296 1009 1919 1572 0 (spComb 0 case9MRow_1572 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1573 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1573 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1573_bind : case9MRow_1573 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1573 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1573_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1573 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1573_ok : checkLimbsB 32 4294967296 1009 1919 1573 0 (spComb 0 case9MRow_1573 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1574 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1574 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1574_bind : case9MRow_1574 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1574 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1574_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1574 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1574_ok : checkLimbsB 32 4294967296 1009 1919 1574 0 (spComb 0 case9MRow_1574 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1575 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1575 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1575_bind : case9MRow_1575 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1575 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1575_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1575 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1575_ok : checkLimbsB 32 4294967296 1009 1919 1575 0 (spComb 0 case9MRow_1575 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1576 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1576 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1576_bind : case9MRow_1576 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1576 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1576_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1576 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1576_ok : checkLimbsB 32 4294967296 1009 1919 1576 0 (spComb 0 case9MRow_1576 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1577 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1577 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1577_bind : case9MRow_1577 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1577 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1577_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1577 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1577_ok : checkLimbsB 32 4294967296 1009 1919 1577 0 (spComb 0 case9MRow_1577 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1578 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1578 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1578_bind : case9MRow_1578 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1578 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1578_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1578 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1578_ok : checkLimbsB 32 4294967296 1009 1919 1578 0 (spComb 0 case9MRow_1578 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1579 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1579 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1579_bind : case9MRow_1579 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1579 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1579_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1579 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1579_ok : checkLimbsB 32 4294967296 1009 1919 1579 0 (spComb 0 case9MRow_1579 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1580 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1580 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1580_bind : case9MRow_1580 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1580 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1580_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1580 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1580_ok : checkLimbsB 32 4294967296 1009 1919 1580 0 (spComb 0 case9MRow_1580 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1581 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1581 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1581_bind : case9MRow_1581 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1581 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1581_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1581 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1581_ok : checkLimbsB 32 4294967296 1009 1919 1581 0 (spComb 0 case9MRow_1581 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1582 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1582 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1582_bind : case9MRow_1582 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1582 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1582_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1582 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1582_ok : checkLimbsB 32 4294967296 1009 1919 1582 0 (spComb 0 case9MRow_1582 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1583 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1583 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1583_bind : case9MRow_1583 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1583 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1583_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1583 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1583_ok : checkLimbsB 32 4294967296 1009 1919 1583 0 (spComb 0 case9MRow_1583 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1584 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1584 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1584_bind : case9MRow_1584 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1584 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1584_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1584 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1584_ok : checkLimbsB 32 4294967296 1009 1919 1584 0 (spComb 0 case9MRow_1584 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1585 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1585 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1585_bind : case9MRow_1585 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1585 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1585_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1585 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1585_ok : checkLimbsB 32 4294967296 1009 1919 1585 0 (spComb 0 case9MRow_1585 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1586 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1586 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1586_bind : case9MRow_1586 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1586 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1586_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1586 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1586_ok : checkLimbsB 32 4294967296 1009 1919 1586 0 (spComb 0 case9MRow_1586 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1587 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1587 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1587_bind : case9MRow_1587 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1587 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1587_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1587 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1587_ok : checkLimbsB 32 4294967296 1009 1919 1587 0 (spComb 0 case9MRow_1587 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1588 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1588 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1588_bind : case9MRow_1588 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1588 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1588_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1588 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1588_ok : checkLimbsB 32 4294967296 1009 1919 1588 0 (spComb 0 case9MRow_1588 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1589 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1589 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1589_bind : case9MRow_1589 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1589 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1589_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1589 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1589_ok : checkLimbsB 32 4294967296 1009 1919 1589 0 (spComb 0 case9MRow_1589 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1590 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1590 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1590_bind : case9MRow_1590 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1590 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1590_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1590 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1590_ok : checkLimbsB 32 4294967296 1009 1919 1590 0 (spComb 0 case9MRow_1590 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1591 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1591 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1591_bind : case9MRow_1591 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1591 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1591_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1591 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1591_ok : checkLimbsB 32 4294967296 1009 1919 1591 0 (spComb 0 case9MRow_1591 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1592 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1592 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1592_bind : case9MRow_1592 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1592 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1592_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1592 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1592_ok : checkLimbsB 32 4294967296 1009 1919 1592 0 (spComb 0 case9MRow_1592 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1593 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1593 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1593_bind : case9MRow_1593 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1593 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1593_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1593 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1593_ok : checkLimbsB 32 4294967296 1009 1919 1593 0 (spComb 0 case9MRow_1593 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1594 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1594 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1594_bind : case9MRow_1594 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1594 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1594_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1594 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1594_ok : checkLimbsB 32 4294967296 1009 1919 1594 0 (spComb 0 case9MRow_1594 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1595 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1595 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1595_bind : case9MRow_1595 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1595 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1595_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1595 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1595_ok : checkLimbsB 32 4294967296 1009 1919 1595 0 (spComb 0 case9MRow_1595 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1596 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1596 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1596_bind : case9MRow_1596 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1596 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1596_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1596 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1596_ok : checkLimbsB 32 4294967296 1009 1919 1596 0 (spComb 0 case9MRow_1596 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1597 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1597 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1597_bind : case9MRow_1597 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1597 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1597_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1597 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1597_ok : checkLimbsB 32 4294967296 1009 1919 1597 0 (spComb 0 case9MRow_1597 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1598 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1598 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1598_bind : case9MRow_1598 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1598 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1598_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1598 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1598_ok : checkLimbsB 32 4294967296 1009 1919 1598 0 (spComb 0 case9MRow_1598 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1599 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1599 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1599_bind : case9MRow_1599 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1599 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1599_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1599 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1599_ok : checkLimbsB 32 4294967296 1009 1919 1599 0 (spComb 0 case9MRow_1599 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1600 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1600 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1600_bind : case9MRow_1600 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1600 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1600_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1600 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1600_ok : checkLimbsB 32 4294967296 1009 1919 1600 0 (spComb 0 case9MRow_1600 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1601 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1601 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1601_bind : case9MRow_1601 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1601 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1601_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1601 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1601_ok : checkLimbsB 32 4294967296 1009 1919 1601 0 (spComb 0 case9MRow_1601 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1602 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1602 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1602_bind : case9MRow_1602 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1602 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1602_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1602 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1602_ok : checkLimbsB 32 4294967296 1009 1919 1602 0 (spComb 0 case9MRow_1602 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1603 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1603 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1603_bind : case9MRow_1603 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1603 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1603_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1603 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1603_ok : checkLimbsB 32 4294967296 1009 1919 1603 0 (spComb 0 case9MRow_1603 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1604 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1604 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1604_bind : case9MRow_1604 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1604 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1604_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1604 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1604_ok : checkLimbsB 32 4294967296 1009 1919 1604 0 (spComb 0 case9MRow_1604 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1605 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1605 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1605_bind : case9MRow_1605 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1605 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1605_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1605 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1605_ok : checkLimbsB 32 4294967296 1009 1919 1605 0 (spComb 0 case9MRow_1605 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1606 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1606 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1606_bind : case9MRow_1606 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1606 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1606_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1606 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1606_ok : checkLimbsB 32 4294967296 1009 1919 1606 0 (spComb 0 case9MRow_1606 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1607 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1607 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1607_bind : case9MRow_1607 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1607 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1607_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1607 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1607_ok : checkLimbsB 32 4294967296 1009 1919 1607 0 (spComb 0 case9MRow_1607 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1608 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1608 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1608_bind : case9MRow_1608 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1608 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1608_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1608 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1608_ok : checkLimbsB 32 4294967296 1009 1919 1608 0 (spComb 0 case9MRow_1608 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1609 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1609 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1609_bind : case9MRow_1609 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1609 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1609_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1609 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1609_ok : checkLimbsB 32 4294967296 1009 1919 1609 0 (spComb 0 case9MRow_1609 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
