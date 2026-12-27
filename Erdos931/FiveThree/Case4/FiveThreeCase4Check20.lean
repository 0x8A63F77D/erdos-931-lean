module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_756 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 756 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_756_bind : case4MRow_756 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 756 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_756_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 756 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_756_ok : checkLimbsB 32 4294967296 1009 1664 756 0 (spComb 0 case4MRow_756 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_757 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 757 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_757_bind : case4MRow_757 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 757 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_757_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 757 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_757_ok : checkLimbsB 32 4294967296 1009 1664 757 0 (spComb 0 case4MRow_757 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_758 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 758 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_758_bind : case4MRow_758 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 758 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_758_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 758 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_758_ok : checkLimbsB 32 4294967296 1009 1664 758 0 (spComb 0 case4MRow_758 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_759 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 759 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_759_bind : case4MRow_759 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 759 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_759_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 759 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_759_ok : checkLimbsB 32 4294967296 1009 1664 759 0 (spComb 0 case4MRow_759 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_760 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 760 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_760_bind : case4MRow_760 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 760 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_760_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 760 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_760_ok : checkLimbsB 32 4294967296 1009 1664 760 0 (spComb 0 case4MRow_760 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_761 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 761 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_761_bind : case4MRow_761 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 761 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_761_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 761 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_761_ok : checkLimbsB 32 4294967296 1009 1664 761 0 (spComb 0 case4MRow_761 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_762 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 762 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_762_bind : case4MRow_762 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 762 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_762_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 762 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_762_ok : checkLimbsB 32 4294967296 1009 1664 762 0 (spComb 0 case4MRow_762 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_763 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 763 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_763_bind : case4MRow_763 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 763 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_763_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 763 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_763_ok : checkLimbsB 32 4294967296 1009 1664 763 0 (spComb 0 case4MRow_763 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_764 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 764 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_764_bind : case4MRow_764 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 764 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_764_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 764 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_764_ok : checkLimbsB 32 4294967296 1009 1664 764 0 (spComb 0 case4MRow_764 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_765 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 765 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_765_bind : case4MRow_765 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 765 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_765_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 765 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_765_ok : checkLimbsB 32 4294967296 1009 1664 765 0 (spComb 0 case4MRow_765 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_766 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 766 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_766_bind : case4MRow_766 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 766 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_766_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 766 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_766_ok : checkLimbsB 32 4294967296 1009 1664 766 0 (spComb 0 case4MRow_766 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_767 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 767 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_767_bind : case4MRow_767 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 767 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_767_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 767 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_767_ok : checkLimbsB 32 4294967296 1009 1664 767 0 (spComb 0 case4MRow_767 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_768 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 768 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_768_bind : case4MRow_768 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 768 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_768_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 768 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_768_ok : checkLimbsB 32 4294967296 1009 1664 768 0 (spComb 0 case4MRow_768 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_769 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 769 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_769_bind : case4MRow_769 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 769 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_769_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 769 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_769_ok : checkLimbsB 32 4294967296 1009 1664 769 0 (spComb 0 case4MRow_769 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_770 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 770 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_770_bind : case4MRow_770 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 770 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_770_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 770 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_770_ok : checkLimbsB 32 4294967296 1009 1664 770 0 (spComb 0 case4MRow_770 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_771 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 771 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_771_bind : case4MRow_771 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 771 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_771_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 771 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_771_ok : checkLimbsB 32 4294967296 1009 1664 771 0 (spComb 0 case4MRow_771 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_772 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 772 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_772_bind : case4MRow_772 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 772 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_772_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 772 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_772_ok : checkLimbsB 32 4294967296 1009 1664 772 0 (spComb 0 case4MRow_772 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_773 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 773 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_773_bind : case4MRow_773 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 773 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_773_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 773 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_773_ok : checkLimbsB 32 4294967296 1009 1664 773 0 (spComb 0 case4MRow_773 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_774 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 774 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_774_bind : case4MRow_774 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 774 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_774_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 774 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_774_ok : checkLimbsB 32 4294967296 1009 1664 774 0 (spComb 0 case4MRow_774 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_775 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 775 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_775_bind : case4MRow_775 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 775 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_775_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 775 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_775_ok : checkLimbsB 32 4294967296 1009 1664 775 0 (spComb 0 case4MRow_775 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_776 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 776 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_776_bind : case4MRow_776 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 776 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_776_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 776 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_776_ok : checkLimbsB 32 4294967296 1009 1664 776 0 (spComb 0 case4MRow_776 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_777 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 777 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_777_bind : case4MRow_777 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 777 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_777_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 777 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_777_ok : checkLimbsB 32 4294967296 1009 1664 777 0 (spComb 0 case4MRow_777 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_778 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 778 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_778_bind : case4MRow_778 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 778 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_778_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 778 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_778_ok : checkLimbsB 32 4294967296 1009 1664 778 0 (spComb 0 case4MRow_778 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_779 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 779 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_779_bind : case4MRow_779 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 779 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_779_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 779 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_779_ok : checkLimbsB 32 4294967296 1009 1664 779 0 (spComb 0 case4MRow_779 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_780 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 780 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_780_bind : case4MRow_780 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 780 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_780_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 780 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_780_ok : checkLimbsB 32 4294967296 1009 1664 780 0 (spComb 0 case4MRow_780 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_781 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 781 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_781_bind : case4MRow_781 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 781 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_781_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 781 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_781_ok : checkLimbsB 32 4294967296 1009 1664 781 0 (spComb 0 case4MRow_781 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_782 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 782 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_782_bind : case4MRow_782 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 782 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_782_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 782 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_782_ok : checkLimbsB 32 4294967296 1009 1664 782 0 (spComb 0 case4MRow_782 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_783 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 783 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_783_bind : case4MRow_783 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 783 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_783_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 783 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_783_ok : checkLimbsB 32 4294967296 1009 1664 783 0 (spComb 0 case4MRow_783 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_784 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 784 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_784_bind : case4MRow_784 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 784 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_784_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 784 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_784_ok : checkLimbsB 32 4294967296 1009 1664 784 0 (spComb 0 case4MRow_784 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_785 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 785 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_785_bind : case4MRow_785 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 785 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_785_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 785 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_785_ok : checkLimbsB 32 4294967296 1009 1664 785 0 (spComb 0 case4MRow_785 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_786 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 786 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_786_bind : case4MRow_786 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 786 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_786_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 786 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_786_ok : checkLimbsB 32 4294967296 1009 1664 786 0 (spComb 0 case4MRow_786 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_787 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 787 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_787_bind : case4MRow_787 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 787 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_787_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 787 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_787_ok : checkLimbsB 32 4294967296 1009 1664 787 0 (spComb 0 case4MRow_787 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_788 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 788 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_788_bind : case4MRow_788 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 788 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_788_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 788 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_788_ok : checkLimbsB 32 4294967296 1009 1664 788 0 (spComb 0 case4MRow_788 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_789 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 789 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_789_bind : case4MRow_789 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 789 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_789_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 789 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_789_ok : checkLimbsB 32 4294967296 1009 1664 789 0 (spComb 0 case4MRow_789 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_790 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 790 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_790_bind : case4MRow_790 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 790 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_790_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 790 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_790_ok : checkLimbsB 32 4294967296 1009 1664 790 0 (spComb 0 case4MRow_790 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_791 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 791 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_791_bind : case4MRow_791 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 791 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_791_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 791 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_791_ok : checkLimbsB 32 4294967296 1009 1664 791 0 (spComb 0 case4MRow_791 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_792 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 792 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_792_bind : case4MRow_792 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 792 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_792_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 792 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_792_ok : checkLimbsB 32 4294967296 1009 1664 792 0 (spComb 0 case4MRow_792 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_793 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 793 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_793_bind : case4MRow_793 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 793 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_793_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 793 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_793_ok : checkLimbsB 32 4294967296 1009 1664 793 0 (spComb 0 case4MRow_793 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_20 : List (List ℕ) := [
  case4MRow_756, case4MRow_757, case4MRow_758, case4MRow_759, case4MRow_760, case4MRow_761, case4MRow_762, case4MRow_763,
  case4MRow_764, case4MRow_765, case4MRow_766, case4MRow_767, case4MRow_768, case4MRow_769, case4MRow_770, case4MRow_771,
  case4MRow_772, case4MRow_773, case4MRow_774, case4MRow_775, case4MRow_776, case4MRow_777, case4MRow_778, case4MRow_779,
  case4MRow_780, case4MRow_781, case4MRow_782, case4MRow_783, case4MRow_784, case4MRow_785, case4MRow_786, case4MRow_787,
  case4MRow_788, case4MRow_789, case4MRow_790, case4MRow_791, case4MRow_792, case4MRow_793
]
theorem case4MRows_20_len : case4MRows_20.length = 38 := by simp only [case4MRows_20, List.length_cons, List.length_nil]

theorem case4NBound_c20 (i : ℕ) (h1 : 756 ≤ i) (h2 : i < 794) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 775
    (Packed53.rangeSplit 765
      (Packed53.rangeSplit 760
        (Packed53.rangeSplit 758
          (Packed53.rangeSplit 757
            (Packed53.rangeOne case4NBound_756_ok)
            (Packed53.rangeOne case4NBound_757_ok))
          (Packed53.rangeSplit 759
            (Packed53.rangeOne case4NBound_758_ok)
            (Packed53.rangeOne case4NBound_759_ok)))
        (Packed53.rangeSplit 762
          (Packed53.rangeSplit 761
            (Packed53.rangeOne case4NBound_760_ok)
            (Packed53.rangeOne case4NBound_761_ok))
          (Packed53.rangeSplit 763
            (Packed53.rangeOne case4NBound_762_ok)
            (Packed53.rangeSplit 764
              (Packed53.rangeOne case4NBound_763_ok)
              (Packed53.rangeOne case4NBound_764_ok)))))
      (Packed53.rangeSplit 770
        (Packed53.rangeSplit 767
          (Packed53.rangeSplit 766
            (Packed53.rangeOne case4NBound_765_ok)
            (Packed53.rangeOne case4NBound_766_ok))
          (Packed53.rangeSplit 768
            (Packed53.rangeOne case4NBound_767_ok)
            (Packed53.rangeSplit 769
              (Packed53.rangeOne case4NBound_768_ok)
              (Packed53.rangeOne case4NBound_769_ok))))
        (Packed53.rangeSplit 772
          (Packed53.rangeSplit 771
            (Packed53.rangeOne case4NBound_770_ok)
            (Packed53.rangeOne case4NBound_771_ok))
          (Packed53.rangeSplit 773
            (Packed53.rangeOne case4NBound_772_ok)
            (Packed53.rangeSplit 774
              (Packed53.rangeOne case4NBound_773_ok)
              (Packed53.rangeOne case4NBound_774_ok))))))
    (Packed53.rangeSplit 784
      (Packed53.rangeSplit 779
        (Packed53.rangeSplit 777
          (Packed53.rangeSplit 776
            (Packed53.rangeOne case4NBound_775_ok)
            (Packed53.rangeOne case4NBound_776_ok))
          (Packed53.rangeSplit 778
            (Packed53.rangeOne case4NBound_777_ok)
            (Packed53.rangeOne case4NBound_778_ok)))
        (Packed53.rangeSplit 781
          (Packed53.rangeSplit 780
            (Packed53.rangeOne case4NBound_779_ok)
            (Packed53.rangeOne case4NBound_780_ok))
          (Packed53.rangeSplit 782
            (Packed53.rangeOne case4NBound_781_ok)
            (Packed53.rangeSplit 783
              (Packed53.rangeOne case4NBound_782_ok)
              (Packed53.rangeOne case4NBound_783_ok)))))
      (Packed53.rangeSplit 789
        (Packed53.rangeSplit 786
          (Packed53.rangeSplit 785
            (Packed53.rangeOne case4NBound_784_ok)
            (Packed53.rangeOne case4NBound_785_ok))
          (Packed53.rangeSplit 787
            (Packed53.rangeOne case4NBound_786_ok)
            (Packed53.rangeSplit 788
              (Packed53.rangeOne case4NBound_787_ok)
              (Packed53.rangeOne case4NBound_788_ok))))
        (Packed53.rangeSplit 791
          (Packed53.rangeSplit 790
            (Packed53.rangeOne case4NBound_789_ok)
            (Packed53.rangeOne case4NBound_790_ok))
          (Packed53.rangeSplit 792
            (Packed53.rangeOne case4NBound_791_ok)
            (Packed53.rangeSplit 793
              (Packed53.rangeOne case4NBound_792_ok)
              (Packed53.rangeOne case4NBound_793_ok)))))))

theorem case4MRow_bind_c20 (i : ℕ) (h1 : 756 ≤ i) (h2 : i < 794) :
    case4MRows_20.getD (i - 756) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 775
    (Packed53.rangeSplit 765
      (Packed53.rangeSplit 760
        (Packed53.rangeSplit 758
          (Packed53.rangeSplit 757
            (Packed53.rangeOne case4MRow_756_bind)
            (Packed53.rangeOne case4MRow_757_bind))
          (Packed53.rangeSplit 759
            (Packed53.rangeOne case4MRow_758_bind)
            (Packed53.rangeOne case4MRow_759_bind)))
        (Packed53.rangeSplit 762
          (Packed53.rangeSplit 761
            (Packed53.rangeOne case4MRow_760_bind)
            (Packed53.rangeOne case4MRow_761_bind))
          (Packed53.rangeSplit 763
            (Packed53.rangeOne case4MRow_762_bind)
            (Packed53.rangeSplit 764
              (Packed53.rangeOne case4MRow_763_bind)
              (Packed53.rangeOne case4MRow_764_bind)))))
      (Packed53.rangeSplit 770
        (Packed53.rangeSplit 767
          (Packed53.rangeSplit 766
            (Packed53.rangeOne case4MRow_765_bind)
            (Packed53.rangeOne case4MRow_766_bind))
          (Packed53.rangeSplit 768
            (Packed53.rangeOne case4MRow_767_bind)
            (Packed53.rangeSplit 769
              (Packed53.rangeOne case4MRow_768_bind)
              (Packed53.rangeOne case4MRow_769_bind))))
        (Packed53.rangeSplit 772
          (Packed53.rangeSplit 771
            (Packed53.rangeOne case4MRow_770_bind)
            (Packed53.rangeOne case4MRow_771_bind))
          (Packed53.rangeSplit 773
            (Packed53.rangeOne case4MRow_772_bind)
            (Packed53.rangeSplit 774
              (Packed53.rangeOne case4MRow_773_bind)
              (Packed53.rangeOne case4MRow_774_bind))))))
    (Packed53.rangeSplit 784
      (Packed53.rangeSplit 779
        (Packed53.rangeSplit 777
          (Packed53.rangeSplit 776
            (Packed53.rangeOne case4MRow_775_bind)
            (Packed53.rangeOne case4MRow_776_bind))
          (Packed53.rangeSplit 778
            (Packed53.rangeOne case4MRow_777_bind)
            (Packed53.rangeOne case4MRow_778_bind)))
        (Packed53.rangeSplit 781
          (Packed53.rangeSplit 780
            (Packed53.rangeOne case4MRow_779_bind)
            (Packed53.rangeOne case4MRow_780_bind))
          (Packed53.rangeSplit 782
            (Packed53.rangeOne case4MRow_781_bind)
            (Packed53.rangeSplit 783
              (Packed53.rangeOne case4MRow_782_bind)
              (Packed53.rangeOne case4MRow_783_bind)))))
      (Packed53.rangeSplit 789
        (Packed53.rangeSplit 786
          (Packed53.rangeSplit 785
            (Packed53.rangeOne case4MRow_784_bind)
            (Packed53.rangeOne case4MRow_785_bind))
          (Packed53.rangeSplit 787
            (Packed53.rangeOne case4MRow_786_bind)
            (Packed53.rangeSplit 788
              (Packed53.rangeOne case4MRow_787_bind)
              (Packed53.rangeOne case4MRow_788_bind))))
        (Packed53.rangeSplit 791
          (Packed53.rangeSplit 790
            (Packed53.rangeOne case4MRow_789_bind)
            (Packed53.rangeOne case4MRow_790_bind))
          (Packed53.rangeSplit 792
            (Packed53.rangeOne case4MRow_791_bind)
            (Packed53.rangeSplit 793
              (Packed53.rangeOne case4MRow_792_bind)
              (Packed53.rangeOne case4MRow_793_bind)))))))

theorem case4Row_ok_c20 (i : ℕ) (h1 : 756 ≤ i) (h2 : i < 794) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_20.getD (i - 756) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 775
    (Packed53.rangeSplit 765
      (Packed53.rangeSplit 760
        (Packed53.rangeSplit 758
          (Packed53.rangeSplit 757
            (Packed53.rangeOne case4Row_756_ok)
            (Packed53.rangeOne case4Row_757_ok))
          (Packed53.rangeSplit 759
            (Packed53.rangeOne case4Row_758_ok)
            (Packed53.rangeOne case4Row_759_ok)))
        (Packed53.rangeSplit 762
          (Packed53.rangeSplit 761
            (Packed53.rangeOne case4Row_760_ok)
            (Packed53.rangeOne case4Row_761_ok))
          (Packed53.rangeSplit 763
            (Packed53.rangeOne case4Row_762_ok)
            (Packed53.rangeSplit 764
              (Packed53.rangeOne case4Row_763_ok)
              (Packed53.rangeOne case4Row_764_ok)))))
      (Packed53.rangeSplit 770
        (Packed53.rangeSplit 767
          (Packed53.rangeSplit 766
            (Packed53.rangeOne case4Row_765_ok)
            (Packed53.rangeOne case4Row_766_ok))
          (Packed53.rangeSplit 768
            (Packed53.rangeOne case4Row_767_ok)
            (Packed53.rangeSplit 769
              (Packed53.rangeOne case4Row_768_ok)
              (Packed53.rangeOne case4Row_769_ok))))
        (Packed53.rangeSplit 772
          (Packed53.rangeSplit 771
            (Packed53.rangeOne case4Row_770_ok)
            (Packed53.rangeOne case4Row_771_ok))
          (Packed53.rangeSplit 773
            (Packed53.rangeOne case4Row_772_ok)
            (Packed53.rangeSplit 774
              (Packed53.rangeOne case4Row_773_ok)
              (Packed53.rangeOne case4Row_774_ok))))))
    (Packed53.rangeSplit 784
      (Packed53.rangeSplit 779
        (Packed53.rangeSplit 777
          (Packed53.rangeSplit 776
            (Packed53.rangeOne case4Row_775_ok)
            (Packed53.rangeOne case4Row_776_ok))
          (Packed53.rangeSplit 778
            (Packed53.rangeOne case4Row_777_ok)
            (Packed53.rangeOne case4Row_778_ok)))
        (Packed53.rangeSplit 781
          (Packed53.rangeSplit 780
            (Packed53.rangeOne case4Row_779_ok)
            (Packed53.rangeOne case4Row_780_ok))
          (Packed53.rangeSplit 782
            (Packed53.rangeOne case4Row_781_ok)
            (Packed53.rangeSplit 783
              (Packed53.rangeOne case4Row_782_ok)
              (Packed53.rangeOne case4Row_783_ok)))))
      (Packed53.rangeSplit 789
        (Packed53.rangeSplit 786
          (Packed53.rangeSplit 785
            (Packed53.rangeOne case4Row_784_ok)
            (Packed53.rangeOne case4Row_785_ok))
          (Packed53.rangeSplit 787
            (Packed53.rangeOne case4Row_786_ok)
            (Packed53.rangeSplit 788
              (Packed53.rangeOne case4Row_787_ok)
              (Packed53.rangeOne case4Row_788_ok))))
        (Packed53.rangeSplit 791
          (Packed53.rangeSplit 790
            (Packed53.rangeOne case4Row_789_ok)
            (Packed53.rangeOne case4Row_790_ok))
          (Packed53.rangeSplit 792
            (Packed53.rangeOne case4Row_791_ok)
            (Packed53.rangeSplit 793
              (Packed53.rangeOne case4Row_792_ok)
              (Packed53.rangeOne case4Row_793_ok)))))))

end Conjectures.Erdos.P931
