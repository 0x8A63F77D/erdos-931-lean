module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1641 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1641 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1641_bind : case9MRow_1641 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1641 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1641_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1641 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1641_ok : checkLimbsB 32 4294967296 1009 1919 1641 0 (spComb 0 case9MRow_1641 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1642 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1642 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1642_bind : case9MRow_1642 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1642 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1642_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1642 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1642_ok : checkLimbsB 32 4294967296 1009 1919 1642 0 (spComb 0 case9MRow_1642 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1643 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1643 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1643_bind : case9MRow_1643 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1643 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1643_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1643 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1643_ok : checkLimbsB 32 4294967296 1009 1919 1643 0 (spComb 0 case9MRow_1643 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1644 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1644 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1644_bind : case9MRow_1644 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1644 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1644_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1644 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1644_ok : checkLimbsB 32 4294967296 1009 1919 1644 0 (spComb 0 case9MRow_1644 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1645 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1645 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1645_bind : case9MRow_1645 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1645 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1645_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1645 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1645_ok : checkLimbsB 32 4294967296 1009 1919 1645 0 (spComb 0 case9MRow_1645 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1646 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1646 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1646_bind : case9MRow_1646 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1646 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1646_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1646 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1646_ok : checkLimbsB 32 4294967296 1009 1919 1646 0 (spComb 0 case9MRow_1646 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1647 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1647 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1647_bind : case9MRow_1647 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1647 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1647_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1647 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1647_ok : checkLimbsB 32 4294967296 1009 1919 1647 0 (spComb 0 case9MRow_1647 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1648 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1648 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1648_bind : case9MRow_1648 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1648 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1648_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1648 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1648_ok : checkLimbsB 32 4294967296 1009 1919 1648 0 (spComb 0 case9MRow_1648 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1649 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1649 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1649_bind : case9MRow_1649 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1649 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1649_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1649 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1649_ok : checkLimbsB 32 4294967296 1009 1919 1649 0 (spComb 0 case9MRow_1649 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1650 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1650 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1650_bind : case9MRow_1650 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1650 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1650_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1650 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1650_ok : checkLimbsB 32 4294967296 1009 1919 1650 0 (spComb 0 case9MRow_1650 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1651 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1651 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1651_bind : case9MRow_1651 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1651 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1651_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1651 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1651_ok : checkLimbsB 32 4294967296 1009 1919 1651 0 (spComb 0 case9MRow_1651 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1652 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1652 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1652_bind : case9MRow_1652 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1652 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1652_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1652 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1652_ok : checkLimbsB 32 4294967296 1009 1919 1652 0 (spComb 0 case9MRow_1652 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1653 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1653 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1653_bind : case9MRow_1653 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1653 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1653_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1653 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1653_ok : checkLimbsB 32 4294967296 1009 1919 1653 0 (spComb 0 case9MRow_1653 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1654 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1654 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1654_bind : case9MRow_1654 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1654 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1654_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1654 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1654_ok : checkLimbsB 32 4294967296 1009 1919 1654 0 (spComb 0 case9MRow_1654 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1655 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1655 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1655_bind : case9MRow_1655 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1655 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1655_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1655 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1655_ok : checkLimbsB 32 4294967296 1009 1919 1655 0 (spComb 0 case9MRow_1655 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1656 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1656 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1656_bind : case9MRow_1656 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1656 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1656_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1656 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1656_ok : checkLimbsB 32 4294967296 1009 1919 1656 0 (spComb 0 case9MRow_1656 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1657 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1657 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1657_bind : case9MRow_1657 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1657 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1657_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1657 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1657_ok : checkLimbsB 32 4294967296 1009 1919 1657 0 (spComb 0 case9MRow_1657 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1658 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1658 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1658_bind : case9MRow_1658 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1658 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1658_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1658 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1658_ok : checkLimbsB 32 4294967296 1009 1919 1658 0 (spComb 0 case9MRow_1658 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1659 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1659 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1659_bind : case9MRow_1659 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1659 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1659_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1659 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1659_ok : checkLimbsB 32 4294967296 1009 1919 1659 0 (spComb 0 case9MRow_1659 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1660 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1660 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1660_bind : case9MRow_1660 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1660 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1660_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1660 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1660_ok : checkLimbsB 32 4294967296 1009 1919 1660 0 (spComb 0 case9MRow_1660 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1661 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1661 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1661_bind : case9MRow_1661 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1661 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1661_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1661 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1661_ok : checkLimbsB 32 4294967296 1009 1919 1661 0 (spComb 0 case9MRow_1661 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
