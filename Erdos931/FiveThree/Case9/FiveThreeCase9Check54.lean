module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1764 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1764 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1764_bind : case9MRow_1764 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1764 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1764_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1764 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1764_ok : checkLimbsB 32 4294967296 1009 1919 1764 0 (spComb 0 case9MRow_1764 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1765 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1765 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1765_bind : case9MRow_1765 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1765 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1765_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1765 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1765_ok : checkLimbsB 32 4294967296 1009 1919 1765 0 (spComb 0 case9MRow_1765 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1766 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1766 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1766_bind : case9MRow_1766 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1766 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1766_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1766 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1766_ok : checkLimbsB 32 4294967296 1009 1919 1766 0 (spComb 0 case9MRow_1766 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1767 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1767 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1767_bind : case9MRow_1767 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1767 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1767_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1767 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1767_ok : checkLimbsB 32 4294967296 1009 1919 1767 0 (spComb 0 case9MRow_1767 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1768 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1768 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1768_bind : case9MRow_1768 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1768 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1768_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1768 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1768_ok : checkLimbsB 32 4294967296 1009 1919 1768 0 (spComb 0 case9MRow_1768 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1769 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1769 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1769_bind : case9MRow_1769 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1769 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1769_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1769 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1769_ok : checkLimbsB 32 4294967296 1009 1919 1769 0 (spComb 0 case9MRow_1769 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1770 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1770 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1770_bind : case9MRow_1770 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1770 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1770_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1770 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1770_ok : checkLimbsB 32 4294967296 1009 1919 1770 0 (spComb 0 case9MRow_1770 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1771 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1771 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1771_bind : case9MRow_1771 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1771 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1771_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1771 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1771_ok : checkLimbsB 32 4294967296 1009 1919 1771 0 (spComb 0 case9MRow_1771 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1772 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1772 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1772_bind : case9MRow_1772 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1772 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1772_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1772 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1772_ok : checkLimbsB 32 4294967296 1009 1919 1772 0 (spComb 0 case9MRow_1772 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1773 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1773 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1773_bind : case9MRow_1773 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1773 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1773_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1773 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1773_ok : checkLimbsB 32 4294967296 1009 1919 1773 0 (spComb 0 case9MRow_1773 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1774 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1774 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1774_bind : case9MRow_1774 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1774 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1774_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1774 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1774_ok : checkLimbsB 32 4294967296 1009 1919 1774 0 (spComb 0 case9MRow_1774 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1775 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1775 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1775_bind : case9MRow_1775 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1775 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1775_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1775 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1775_ok : checkLimbsB 32 4294967296 1009 1919 1775 0 (spComb 0 case9MRow_1775 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1776 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1776 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1776_bind : case9MRow_1776 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1776 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1776_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1776 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1776_ok : checkLimbsB 32 4294967296 1009 1919 1776 0 (spComb 0 case9MRow_1776 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1777 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1777 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1777_bind : case9MRow_1777 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1777 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1777_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1777 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1777_ok : checkLimbsB 32 4294967296 1009 1919 1777 0 (spComb 0 case9MRow_1777 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1778 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1778 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1778_bind : case9MRow_1778 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1778 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1778_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1778 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1778_ok : checkLimbsB 32 4294967296 1009 1919 1778 0 (spComb 0 case9MRow_1778 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1779 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1779 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1779_bind : case9MRow_1779 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1779 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1779_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1779 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1779_ok : checkLimbsB 32 4294967296 1009 1919 1779 0 (spComb 0 case9MRow_1779 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1780 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1780 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1780_bind : case9MRow_1780 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1780 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1780_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1780 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1780_ok : checkLimbsB 32 4294967296 1009 1919 1780 0 (spComb 0 case9MRow_1780 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1781 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1781 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1781_bind : case9MRow_1781 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1781 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1781_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1781 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1781_ok : checkLimbsB 32 4294967296 1009 1919 1781 0 (spComb 0 case9MRow_1781 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1782 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1782 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1782_bind : case9MRow_1782 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1782 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1782_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1782 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1782_ok : checkLimbsB 32 4294967296 1009 1919 1782 0 (spComb 0 case9MRow_1782 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1783 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1783 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1783_bind : case9MRow_1783 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1783 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1783_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1783 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1783_ok : checkLimbsB 32 4294967296 1009 1919 1783 0 (spComb 0 case9MRow_1783 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1784 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1784 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1784_bind : case9MRow_1784 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1784 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1784_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1784 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1784_ok : checkLimbsB 32 4294967296 1009 1919 1784 0 (spComb 0 case9MRow_1784 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1785 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1785 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1785_bind : case9MRow_1785 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1785 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1785_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1785 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1785_ok : checkLimbsB 32 4294967296 1009 1919 1785 0 (spComb 0 case9MRow_1785 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1786 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1786 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1786_bind : case9MRow_1786 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1786 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1786_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1786 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1786_ok : checkLimbsB 32 4294967296 1009 1919 1786 0 (spComb 0 case9MRow_1786 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1787 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1787 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1787_bind : case9MRow_1787 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1787 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1787_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1787 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1787_ok : checkLimbsB 32 4294967296 1009 1919 1787 0 (spComb 0 case9MRow_1787 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1788 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1788 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1788_bind : case9MRow_1788 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1788 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1788_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1788 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1788_ok : checkLimbsB 32 4294967296 1009 1919 1788 0 (spComb 0 case9MRow_1788 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1789 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1789 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1789_bind : case9MRow_1789 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1789 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1789_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1789 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1789_ok : checkLimbsB 32 4294967296 1009 1919 1789 0 (spComb 0 case9MRow_1789 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1790 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1790 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1790_bind : case9MRow_1790 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1790 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1790_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1790 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1790_ok : checkLimbsB 32 4294967296 1009 1919 1790 0 (spComb 0 case9MRow_1790 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1791 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1791 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1791_bind : case9MRow_1791 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1791 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1791_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1791 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1791_ok : checkLimbsB 32 4294967296 1009 1919 1791 0 (spComb 0 case9MRow_1791 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1792 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1792 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1792_bind : case9MRow_1792 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1792 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1792_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1792 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1792_ok : checkLimbsB 32 4294967296 1009 1919 1792 0 (spComb 0 case9MRow_1792 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1793 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1793 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1793_bind : case9MRow_1793 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1793 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1793_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1793 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1793_ok : checkLimbsB 32 4294967296 1009 1919 1793 0 (spComb 0 case9MRow_1793 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1794 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1794 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1794_bind : case9MRow_1794 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1794 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1794_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1794 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1794_ok : checkLimbsB 32 4294967296 1009 1919 1794 0 (spComb 0 case9MRow_1794 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1795 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1795 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1795_bind : case9MRow_1795 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1795 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1795_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1795 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1795_ok : checkLimbsB 32 4294967296 1009 1919 1795 0 (spComb 0 case9MRow_1795 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1796 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1796 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1796_bind : case9MRow_1796 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1796 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1796_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1796 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1796_ok : checkLimbsB 32 4294967296 1009 1919 1796 0 (spComb 0 case9MRow_1796 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
