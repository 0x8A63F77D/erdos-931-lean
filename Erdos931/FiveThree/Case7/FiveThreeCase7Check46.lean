module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_1567 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1567 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1567_bind : case7MRow_1567 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1567 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1567_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1567 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1567_ok : checkLimbsB 32 4294967296 1009 1601 1567 0 (spComb 0 case7MRow_1567 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1568 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1568 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1568_bind : case7MRow_1568 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1568 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1568_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1568 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1568_ok : checkLimbsB 32 4294967296 1009 1601 1568 0 (spComb 0 case7MRow_1568 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1569 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1569 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1569_bind : case7MRow_1569 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1569 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1569_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1569 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1569_ok : checkLimbsB 32 4294967296 1009 1601 1569 0 (spComb 0 case7MRow_1569 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1570 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1570 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1570_bind : case7MRow_1570 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1570 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1570_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1570 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1570_ok : checkLimbsB 32 4294967296 1009 1601 1570 0 (spComb 0 case7MRow_1570 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1571 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1571 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1571_bind : case7MRow_1571 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1571 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1571_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1571 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1571_ok : checkLimbsB 32 4294967296 1009 1601 1571 0 (spComb 0 case7MRow_1571 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1572 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1572 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1572_bind : case7MRow_1572 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1572 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1572_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1572 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1572_ok : checkLimbsB 32 4294967296 1009 1601 1572 0 (spComb 0 case7MRow_1572 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1573 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1573 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1573_bind : case7MRow_1573 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1573 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1573_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1573 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1573_ok : checkLimbsB 32 4294967296 1009 1601 1573 0 (spComb 0 case7MRow_1573 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1574 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1574 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1574_bind : case7MRow_1574 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1574 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1574_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1574 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1574_ok : checkLimbsB 32 4294967296 1009 1601 1574 0 (spComb 0 case7MRow_1574 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1575 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1575 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1575_bind : case7MRow_1575 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1575 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1575_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1575 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1575_ok : checkLimbsB 32 4294967296 1009 1601 1575 0 (spComb 0 case7MRow_1575 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1576 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1576 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1576_bind : case7MRow_1576 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1576 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1576_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1576 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1576_ok : checkLimbsB 32 4294967296 1009 1601 1576 0 (spComb 0 case7MRow_1576 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1577 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1577 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1577_bind : case7MRow_1577 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1577 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1577_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1577 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1577_ok : checkLimbsB 32 4294967296 1009 1601 1577 0 (spComb 0 case7MRow_1577 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1578 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1578 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1578_bind : case7MRow_1578 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1578 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1578_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1578 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1578_ok : checkLimbsB 32 4294967296 1009 1601 1578 0 (spComb 0 case7MRow_1578 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1579 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1579 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1579_bind : case7MRow_1579 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1579 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1579_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1579 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1579_ok : checkLimbsB 32 4294967296 1009 1601 1579 0 (spComb 0 case7MRow_1579 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1580 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1580 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1580_bind : case7MRow_1580 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1580 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1580_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1580 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1580_ok : checkLimbsB 32 4294967296 1009 1601 1580 0 (spComb 0 case7MRow_1580 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1581 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1581 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1581_bind : case7MRow_1581 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1581 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1581_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1581 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1581_ok : checkLimbsB 32 4294967296 1009 1601 1581 0 (spComb 0 case7MRow_1581 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1582 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1582 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1582_bind : case7MRow_1582 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1582 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1582_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1582 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1582_ok : checkLimbsB 32 4294967296 1009 1601 1582 0 (spComb 0 case7MRow_1582 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1583 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1583 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1583_bind : case7MRow_1583 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1583 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1583_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1583 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1583_ok : checkLimbsB 32 4294967296 1009 1601 1583 0 (spComb 0 case7MRow_1583 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1584 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1584 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1584_bind : case7MRow_1584 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1584 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1584_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1584 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1584_ok : checkLimbsB 32 4294967296 1009 1601 1584 0 (spComb 0 case7MRow_1584 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1585 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1585 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1585_bind : case7MRow_1585 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1585 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1585_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1585 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1585_ok : checkLimbsB 32 4294967296 1009 1601 1585 0 (spComb 0 case7MRow_1585 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1586 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1586 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1586_bind : case7MRow_1586 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1586 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1586_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1586 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1586_ok : checkLimbsB 32 4294967296 1009 1601 1586 0 (spComb 0 case7MRow_1586 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1587 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1587 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1587_bind : case7MRow_1587 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1587 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1587_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1587 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1587_ok : checkLimbsB 32 4294967296 1009 1601 1587 0 (spComb 0 case7MRow_1587 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1588 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1588 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1588_bind : case7MRow_1588 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1588 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1588_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1588 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1588_ok : checkLimbsB 32 4294967296 1009 1601 1588 0 (spComb 0 case7MRow_1588 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1589 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1589 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1589_bind : case7MRow_1589 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1589 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1589_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1589 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1589_ok : checkLimbsB 32 4294967296 1009 1601 1589 0 (spComb 0 case7MRow_1589 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1590 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1590 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1590_bind : case7MRow_1590 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1590 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1590_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1590 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1590_ok : checkLimbsB 32 4294967296 1009 1601 1590 0 (spComb 0 case7MRow_1590 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1591 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1591 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1591_bind : case7MRow_1591 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1591 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1591_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1591 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1591_ok : checkLimbsB 32 4294967296 1009 1601 1591 0 (spComb 0 case7MRow_1591 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1592 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1592 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1592_bind : case7MRow_1592 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1592 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1592_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1592 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1592_ok : checkLimbsB 32 4294967296 1009 1601 1592 0 (spComb 0 case7MRow_1592 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1593 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1593 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1593_bind : case7MRow_1593 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1593 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1593_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1593 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1593_ok : checkLimbsB 32 4294967296 1009 1601 1593 0 (spComb 0 case7MRow_1593 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1594 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1594 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1594_bind : case7MRow_1594 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1594 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1594_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1594 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1594_ok : checkLimbsB 32 4294967296 1009 1601 1594 0 (spComb 0 case7MRow_1594 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1595 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1595 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1595_bind : case7MRow_1595 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1595 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1595_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1595 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1595_ok : checkLimbsB 32 4294967296 1009 1601 1595 0 (spComb 0 case7MRow_1595 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1596 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1596 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1596_bind : case7MRow_1596 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1596 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1596_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1596 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1596_ok : checkLimbsB 32 4294967296 1009 1601 1596 0 (spComb 0 case7MRow_1596 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1597 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1597 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1597_bind : case7MRow_1597 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1597 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1597_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1597 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1597_ok : checkLimbsB 32 4294967296 1009 1601 1597 0 (spComb 0 case7MRow_1597 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1598 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1598 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1598_bind : case7MRow_1598 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1598 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1598_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1598 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1598_ok : checkLimbsB 32 4294967296 1009 1601 1598 0 (spComb 0 case7MRow_1598 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1599 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1599 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1599_bind : case7MRow_1599 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1599 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1599_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1599 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1599_ok : checkLimbsB 32 4294967296 1009 1601 1599 0 (spComb 0 case7MRow_1599 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1600 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1600 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1600_bind : case7MRow_1600 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1600 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1600_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1600 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1600_ok : checkLimbsB 32 4294967296 1009 1601 1600 0 (spComb 0 case7MRow_1600 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_46 : List (List ℕ) := [
  case7MRow_1567, case7MRow_1568, case7MRow_1569, case7MRow_1570, case7MRow_1571, case7MRow_1572, case7MRow_1573, case7MRow_1574,
  case7MRow_1575, case7MRow_1576, case7MRow_1577, case7MRow_1578, case7MRow_1579, case7MRow_1580, case7MRow_1581, case7MRow_1582,
  case7MRow_1583, case7MRow_1584, case7MRow_1585, case7MRow_1586, case7MRow_1587, case7MRow_1588, case7MRow_1589, case7MRow_1590,
  case7MRow_1591, case7MRow_1592, case7MRow_1593, case7MRow_1594, case7MRow_1595, case7MRow_1596, case7MRow_1597, case7MRow_1598,
  case7MRow_1599, case7MRow_1600
]
theorem case7MRows_46_len : case7MRows_46.length = 34 := by simp only [case7MRows_46, List.length_cons, List.length_nil]

theorem case7NBound_c46 (i : ℕ) (h1 : 1567 ≤ i) (h2 : i < 1601) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1584
    (Packed53.rangeSplit 1575
      (Packed53.rangeSplit 1571
        (Packed53.rangeSplit 1569
          (Packed53.rangeSplit 1568
            (Packed53.rangeOne case7NBound_1567_ok)
            (Packed53.rangeOne case7NBound_1568_ok))
          (Packed53.rangeSplit 1570
            (Packed53.rangeOne case7NBound_1569_ok)
            (Packed53.rangeOne case7NBound_1570_ok)))
        (Packed53.rangeSplit 1573
          (Packed53.rangeSplit 1572
            (Packed53.rangeOne case7NBound_1571_ok)
            (Packed53.rangeOne case7NBound_1572_ok))
          (Packed53.rangeSplit 1574
            (Packed53.rangeOne case7NBound_1573_ok)
            (Packed53.rangeOne case7NBound_1574_ok))))
      (Packed53.rangeSplit 1579
        (Packed53.rangeSplit 1577
          (Packed53.rangeSplit 1576
            (Packed53.rangeOne case7NBound_1575_ok)
            (Packed53.rangeOne case7NBound_1576_ok))
          (Packed53.rangeSplit 1578
            (Packed53.rangeOne case7NBound_1577_ok)
            (Packed53.rangeOne case7NBound_1578_ok)))
        (Packed53.rangeSplit 1581
          (Packed53.rangeSplit 1580
            (Packed53.rangeOne case7NBound_1579_ok)
            (Packed53.rangeOne case7NBound_1580_ok))
          (Packed53.rangeSplit 1582
            (Packed53.rangeOne case7NBound_1581_ok)
            (Packed53.rangeSplit 1583
              (Packed53.rangeOne case7NBound_1582_ok)
              (Packed53.rangeOne case7NBound_1583_ok))))))
    (Packed53.rangeSplit 1592
      (Packed53.rangeSplit 1588
        (Packed53.rangeSplit 1586
          (Packed53.rangeSplit 1585
            (Packed53.rangeOne case7NBound_1584_ok)
            (Packed53.rangeOne case7NBound_1585_ok))
          (Packed53.rangeSplit 1587
            (Packed53.rangeOne case7NBound_1586_ok)
            (Packed53.rangeOne case7NBound_1587_ok)))
        (Packed53.rangeSplit 1590
          (Packed53.rangeSplit 1589
            (Packed53.rangeOne case7NBound_1588_ok)
            (Packed53.rangeOne case7NBound_1589_ok))
          (Packed53.rangeSplit 1591
            (Packed53.rangeOne case7NBound_1590_ok)
            (Packed53.rangeOne case7NBound_1591_ok))))
      (Packed53.rangeSplit 1596
        (Packed53.rangeSplit 1594
          (Packed53.rangeSplit 1593
            (Packed53.rangeOne case7NBound_1592_ok)
            (Packed53.rangeOne case7NBound_1593_ok))
          (Packed53.rangeSplit 1595
            (Packed53.rangeOne case7NBound_1594_ok)
            (Packed53.rangeOne case7NBound_1595_ok)))
        (Packed53.rangeSplit 1598
          (Packed53.rangeSplit 1597
            (Packed53.rangeOne case7NBound_1596_ok)
            (Packed53.rangeOne case7NBound_1597_ok))
          (Packed53.rangeSplit 1599
            (Packed53.rangeOne case7NBound_1598_ok)
            (Packed53.rangeSplit 1600
              (Packed53.rangeOne case7NBound_1599_ok)
              (Packed53.rangeOne case7NBound_1600_ok)))))))

theorem case7MRow_bind_c46 (i : ℕ) (h1 : 1567 ≤ i) (h2 : i < 1601) :
    case7MRows_46.getD (i - 1567) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1584
    (Packed53.rangeSplit 1575
      (Packed53.rangeSplit 1571
        (Packed53.rangeSplit 1569
          (Packed53.rangeSplit 1568
            (Packed53.rangeOne case7MRow_1567_bind)
            (Packed53.rangeOne case7MRow_1568_bind))
          (Packed53.rangeSplit 1570
            (Packed53.rangeOne case7MRow_1569_bind)
            (Packed53.rangeOne case7MRow_1570_bind)))
        (Packed53.rangeSplit 1573
          (Packed53.rangeSplit 1572
            (Packed53.rangeOne case7MRow_1571_bind)
            (Packed53.rangeOne case7MRow_1572_bind))
          (Packed53.rangeSplit 1574
            (Packed53.rangeOne case7MRow_1573_bind)
            (Packed53.rangeOne case7MRow_1574_bind))))
      (Packed53.rangeSplit 1579
        (Packed53.rangeSplit 1577
          (Packed53.rangeSplit 1576
            (Packed53.rangeOne case7MRow_1575_bind)
            (Packed53.rangeOne case7MRow_1576_bind))
          (Packed53.rangeSplit 1578
            (Packed53.rangeOne case7MRow_1577_bind)
            (Packed53.rangeOne case7MRow_1578_bind)))
        (Packed53.rangeSplit 1581
          (Packed53.rangeSplit 1580
            (Packed53.rangeOne case7MRow_1579_bind)
            (Packed53.rangeOne case7MRow_1580_bind))
          (Packed53.rangeSplit 1582
            (Packed53.rangeOne case7MRow_1581_bind)
            (Packed53.rangeSplit 1583
              (Packed53.rangeOne case7MRow_1582_bind)
              (Packed53.rangeOne case7MRow_1583_bind))))))
    (Packed53.rangeSplit 1592
      (Packed53.rangeSplit 1588
        (Packed53.rangeSplit 1586
          (Packed53.rangeSplit 1585
            (Packed53.rangeOne case7MRow_1584_bind)
            (Packed53.rangeOne case7MRow_1585_bind))
          (Packed53.rangeSplit 1587
            (Packed53.rangeOne case7MRow_1586_bind)
            (Packed53.rangeOne case7MRow_1587_bind)))
        (Packed53.rangeSplit 1590
          (Packed53.rangeSplit 1589
            (Packed53.rangeOne case7MRow_1588_bind)
            (Packed53.rangeOne case7MRow_1589_bind))
          (Packed53.rangeSplit 1591
            (Packed53.rangeOne case7MRow_1590_bind)
            (Packed53.rangeOne case7MRow_1591_bind))))
      (Packed53.rangeSplit 1596
        (Packed53.rangeSplit 1594
          (Packed53.rangeSplit 1593
            (Packed53.rangeOne case7MRow_1592_bind)
            (Packed53.rangeOne case7MRow_1593_bind))
          (Packed53.rangeSplit 1595
            (Packed53.rangeOne case7MRow_1594_bind)
            (Packed53.rangeOne case7MRow_1595_bind)))
        (Packed53.rangeSplit 1598
          (Packed53.rangeSplit 1597
            (Packed53.rangeOne case7MRow_1596_bind)
            (Packed53.rangeOne case7MRow_1597_bind))
          (Packed53.rangeSplit 1599
            (Packed53.rangeOne case7MRow_1598_bind)
            (Packed53.rangeSplit 1600
              (Packed53.rangeOne case7MRow_1599_bind)
              (Packed53.rangeOne case7MRow_1600_bind)))))))

theorem case7Row_ok_c46 (i : ℕ) (h1 : 1567 ≤ i) (h2 : i < 1601) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_46.getD (i - 1567) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1584
    (Packed53.rangeSplit 1575
      (Packed53.rangeSplit 1571
        (Packed53.rangeSplit 1569
          (Packed53.rangeSplit 1568
            (Packed53.rangeOne case7Row_1567_ok)
            (Packed53.rangeOne case7Row_1568_ok))
          (Packed53.rangeSplit 1570
            (Packed53.rangeOne case7Row_1569_ok)
            (Packed53.rangeOne case7Row_1570_ok)))
        (Packed53.rangeSplit 1573
          (Packed53.rangeSplit 1572
            (Packed53.rangeOne case7Row_1571_ok)
            (Packed53.rangeOne case7Row_1572_ok))
          (Packed53.rangeSplit 1574
            (Packed53.rangeOne case7Row_1573_ok)
            (Packed53.rangeOne case7Row_1574_ok))))
      (Packed53.rangeSplit 1579
        (Packed53.rangeSplit 1577
          (Packed53.rangeSplit 1576
            (Packed53.rangeOne case7Row_1575_ok)
            (Packed53.rangeOne case7Row_1576_ok))
          (Packed53.rangeSplit 1578
            (Packed53.rangeOne case7Row_1577_ok)
            (Packed53.rangeOne case7Row_1578_ok)))
        (Packed53.rangeSplit 1581
          (Packed53.rangeSplit 1580
            (Packed53.rangeOne case7Row_1579_ok)
            (Packed53.rangeOne case7Row_1580_ok))
          (Packed53.rangeSplit 1582
            (Packed53.rangeOne case7Row_1581_ok)
            (Packed53.rangeSplit 1583
              (Packed53.rangeOne case7Row_1582_ok)
              (Packed53.rangeOne case7Row_1583_ok))))))
    (Packed53.rangeSplit 1592
      (Packed53.rangeSplit 1588
        (Packed53.rangeSplit 1586
          (Packed53.rangeSplit 1585
            (Packed53.rangeOne case7Row_1584_ok)
            (Packed53.rangeOne case7Row_1585_ok))
          (Packed53.rangeSplit 1587
            (Packed53.rangeOne case7Row_1586_ok)
            (Packed53.rangeOne case7Row_1587_ok)))
        (Packed53.rangeSplit 1590
          (Packed53.rangeSplit 1589
            (Packed53.rangeOne case7Row_1588_ok)
            (Packed53.rangeOne case7Row_1589_ok))
          (Packed53.rangeSplit 1591
            (Packed53.rangeOne case7Row_1590_ok)
            (Packed53.rangeOne case7Row_1591_ok))))
      (Packed53.rangeSplit 1596
        (Packed53.rangeSplit 1594
          (Packed53.rangeSplit 1593
            (Packed53.rangeOne case7Row_1592_ok)
            (Packed53.rangeOne case7Row_1593_ok))
          (Packed53.rangeSplit 1595
            (Packed53.rangeOne case7Row_1594_ok)
            (Packed53.rangeOne case7Row_1595_ok)))
        (Packed53.rangeSplit 1598
          (Packed53.rangeSplit 1597
            (Packed53.rangeOne case7Row_1596_ok)
            (Packed53.rangeOne case7Row_1597_ok))
          (Packed53.rangeSplit 1599
            (Packed53.rangeOne case7Row_1598_ok)
            (Packed53.rangeSplit 1600
              (Packed53.rangeOne case7Row_1599_ok)
              (Packed53.rangeOne case7Row_1600_ok)))))))

end Conjectures.Erdos.P931
