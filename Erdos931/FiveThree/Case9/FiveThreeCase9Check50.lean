module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1662 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1662 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1662_bind : case9MRow_1662 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1662 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1662_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1662 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1662_ok : checkLimbsB 32 4294967296 1009 1919 1662 0 (spComb 0 case9MRow_1662 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1663 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1663 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1663_bind : case9MRow_1663 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1663 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1663_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1663 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1663_ok : checkLimbsB 32 4294967296 1009 1919 1663 0 (spComb 0 case9MRow_1663 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1664 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1664 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1664_bind : case9MRow_1664 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1664 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1664_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1664 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1664_ok : checkLimbsB 32 4294967296 1009 1919 1664 0 (spComb 0 case9MRow_1664 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1665 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1665 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1665_bind : case9MRow_1665 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1665 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1665_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1665 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1665_ok : checkLimbsB 32 4294967296 1009 1919 1665 0 (spComb 0 case9MRow_1665 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1666 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1666 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1666_bind : case9MRow_1666 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1666 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1666_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1666 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1666_ok : checkLimbsB 32 4294967296 1009 1919 1666 0 (spComb 0 case9MRow_1666 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1667 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1667 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1667_bind : case9MRow_1667 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1667 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1667_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1667 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1667_ok : checkLimbsB 32 4294967296 1009 1919 1667 0 (spComb 0 case9MRow_1667 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1668 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1668 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1668_bind : case9MRow_1668 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1668 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1668_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1668 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1668_ok : checkLimbsB 32 4294967296 1009 1919 1668 0 (spComb 0 case9MRow_1668 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1669 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1669 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1669_bind : case9MRow_1669 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1669 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1669_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1669 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1669_ok : checkLimbsB 32 4294967296 1009 1919 1669 0 (spComb 0 case9MRow_1669 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1670 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1670 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1670_bind : case9MRow_1670 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1670 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1670_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1670 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1670_ok : checkLimbsB 32 4294967296 1009 1919 1670 0 (spComb 0 case9MRow_1670 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1671 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1671 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1671_bind : case9MRow_1671 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1671 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1671_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1671 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1671_ok : checkLimbsB 32 4294967296 1009 1919 1671 0 (spComb 0 case9MRow_1671 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1672 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1672 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1672_bind : case9MRow_1672 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1672 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1672_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1672 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1672_ok : checkLimbsB 32 4294967296 1009 1919 1672 0 (spComb 0 case9MRow_1672 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1673 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1673 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1673_bind : case9MRow_1673 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1673 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1673_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1673 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1673_ok : checkLimbsB 32 4294967296 1009 1919 1673 0 (spComb 0 case9MRow_1673 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1674 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1674 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1674_bind : case9MRow_1674 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1674 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1674_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1674 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1674_ok : checkLimbsB 32 4294967296 1009 1919 1674 0 (spComb 0 case9MRow_1674 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1675 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1675 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1675_bind : case9MRow_1675 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1675 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1675_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1675 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1675_ok : checkLimbsB 32 4294967296 1009 1919 1675 0 (spComb 0 case9MRow_1675 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1676 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1676 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1676_bind : case9MRow_1676 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1676 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1676_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1676 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1676_ok : checkLimbsB 32 4294967296 1009 1919 1676 0 (spComb 0 case9MRow_1676 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1677 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1677 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1677_bind : case9MRow_1677 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1677 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1677_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1677 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1677_ok : checkLimbsB 32 4294967296 1009 1919 1677 0 (spComb 0 case9MRow_1677 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1678 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1678 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1678_bind : case9MRow_1678 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1678 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1678_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1678 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1678_ok : checkLimbsB 32 4294967296 1009 1919 1678 0 (spComb 0 case9MRow_1678 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1679 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1679 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1679_bind : case9MRow_1679 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1679 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1679_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1679 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1679_ok : checkLimbsB 32 4294967296 1009 1919 1679 0 (spComb 0 case9MRow_1679 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1680 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1680 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1680_bind : case9MRow_1680 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1680 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1680_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1680 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1680_ok : checkLimbsB 32 4294967296 1009 1919 1680 0 (spComb 0 case9MRow_1680 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
