module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1721 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1721 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1721_bind : case9MRow_1721 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1721 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1721_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1721 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1721_ok : checkLimbsB 32 4294967296 1009 1919 1721 0 (spComb 0 case9MRow_1721 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1722 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1722 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1722_bind : case9MRow_1722 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1722 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1722_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1722 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1722_ok : checkLimbsB 32 4294967296 1009 1919 1722 0 (spComb 0 case9MRow_1722 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1723 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1723 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1723_bind : case9MRow_1723 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1723 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1723_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1723 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1723_ok : checkLimbsB 32 4294967296 1009 1919 1723 0 (spComb 0 case9MRow_1723 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1724 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1724 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1724_bind : case9MRow_1724 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1724 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1724_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1724 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1724_ok : checkLimbsB 32 4294967296 1009 1919 1724 0 (spComb 0 case9MRow_1724 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1725 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1725 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1725_bind : case9MRow_1725 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1725 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1725_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1725 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1725_ok : checkLimbsB 32 4294967296 1009 1919 1725 0 (spComb 0 case9MRow_1725 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1726 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1726 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1726_bind : case9MRow_1726 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1726 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1726_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1726 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1726_ok : checkLimbsB 32 4294967296 1009 1919 1726 0 (spComb 0 case9MRow_1726 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1727 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1727 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1727_bind : case9MRow_1727 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1727 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1727_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1727 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1727_ok : checkLimbsB 32 4294967296 1009 1919 1727 0 (spComb 0 case9MRow_1727 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1728 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1728 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1728_bind : case9MRow_1728 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1728 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1728_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1728 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1728_ok : checkLimbsB 32 4294967296 1009 1919 1728 0 (spComb 0 case9MRow_1728 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1729 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1729 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1729_bind : case9MRow_1729 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1729 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1729_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1729 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1729_ok : checkLimbsB 32 4294967296 1009 1919 1729 0 (spComb 0 case9MRow_1729 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1730 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1730 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1730_bind : case9MRow_1730 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1730 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1730_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1730 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1730_ok : checkLimbsB 32 4294967296 1009 1919 1730 0 (spComb 0 case9MRow_1730 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1731 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1731 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1731_bind : case9MRow_1731 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1731 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1731_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1731 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1731_ok : checkLimbsB 32 4294967296 1009 1919 1731 0 (spComb 0 case9MRow_1731 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1732 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1732 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1732_bind : case9MRow_1732 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1732 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1732_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1732 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1732_ok : checkLimbsB 32 4294967296 1009 1919 1732 0 (spComb 0 case9MRow_1732 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1733 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1733 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1733_bind : case9MRow_1733 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1733 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1733_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1733 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1733_ok : checkLimbsB 32 4294967296 1009 1919 1733 0 (spComb 0 case9MRow_1733 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1734 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1734 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1734_bind : case9MRow_1734 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1734 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1734_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1734 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1734_ok : checkLimbsB 32 4294967296 1009 1919 1734 0 (spComb 0 case9MRow_1734 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1735 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1735 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1735_bind : case9MRow_1735 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1735 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1735_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1735 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1735_ok : checkLimbsB 32 4294967296 1009 1919 1735 0 (spComb 0 case9MRow_1735 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1736 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1736 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1736_bind : case9MRow_1736 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1736 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1736_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1736 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1736_ok : checkLimbsB 32 4294967296 1009 1919 1736 0 (spComb 0 case9MRow_1736 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1737 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1737 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1737_bind : case9MRow_1737 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1737 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1737_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1737 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1737_ok : checkLimbsB 32 4294967296 1009 1919 1737 0 (spComb 0 case9MRow_1737 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1738 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1738 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1738_bind : case9MRow_1738 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1738 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1738_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1738 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1738_ok : checkLimbsB 32 4294967296 1009 1919 1738 0 (spComb 0 case9MRow_1738 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1739 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1739 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1739_bind : case9MRow_1739 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1739 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1739_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1739 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1739_ok : checkLimbsB 32 4294967296 1009 1919 1739 0 (spComb 0 case9MRow_1739 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1740 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1740 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1740_bind : case9MRow_1740 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1740 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1740_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1740 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1740_ok : checkLimbsB 32 4294967296 1009 1919 1740 0 (spComb 0 case9MRow_1740 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1741 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1741 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1741_bind : case9MRow_1741 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1741 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1741_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1741 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1741_ok : checkLimbsB 32 4294967296 1009 1919 1741 0 (spComb 0 case9MRow_1741 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
