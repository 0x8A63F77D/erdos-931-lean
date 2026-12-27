module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_765 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 765 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_765_bind : case6MRow_765 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 765 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_765_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 765 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_765_ok : checkLimbsB 32 4294967296 1009 1601 765 0 (spComb 0 case6MRow_765 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_766 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 766 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_766_bind : case6MRow_766 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 766 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_766_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 766 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_766_ok : checkLimbsB 32 4294967296 1009 1601 766 0 (spComb 0 case6MRow_766 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_767 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 767 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_767_bind : case6MRow_767 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 767 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_767_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 767 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_767_ok : checkLimbsB 32 4294967296 1009 1601 767 0 (spComb 0 case6MRow_767 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_768 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 768 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_768_bind : case6MRow_768 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 768 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_768_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 768 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_768_ok : checkLimbsB 32 4294967296 1009 1601 768 0 (spComb 0 case6MRow_768 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_769 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 769 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_769_bind : case6MRow_769 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 769 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_769_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 769 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_769_ok : checkLimbsB 32 4294967296 1009 1601 769 0 (spComb 0 case6MRow_769 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_770 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 770 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_770_bind : case6MRow_770 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 770 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_770_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 770 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_770_ok : checkLimbsB 32 4294967296 1009 1601 770 0 (spComb 0 case6MRow_770 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_771 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 771 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_771_bind : case6MRow_771 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 771 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_771_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 771 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_771_ok : checkLimbsB 32 4294967296 1009 1601 771 0 (spComb 0 case6MRow_771 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_772 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 772 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_772_bind : case6MRow_772 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 772 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_772_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 772 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_772_ok : checkLimbsB 32 4294967296 1009 1601 772 0 (spComb 0 case6MRow_772 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_773 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 773 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_773_bind : case6MRow_773 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 773 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_773_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 773 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_773_ok : checkLimbsB 32 4294967296 1009 1601 773 0 (spComb 0 case6MRow_773 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_774 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 774 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_774_bind : case6MRow_774 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 774 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_774_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 774 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_774_ok : checkLimbsB 32 4294967296 1009 1601 774 0 (spComb 0 case6MRow_774 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_775 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 775 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_775_bind : case6MRow_775 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 775 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_775_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 775 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_775_ok : checkLimbsB 32 4294967296 1009 1601 775 0 (spComb 0 case6MRow_775 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_776 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 776 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_776_bind : case6MRow_776 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 776 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_776_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 776 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_776_ok : checkLimbsB 32 4294967296 1009 1601 776 0 (spComb 0 case6MRow_776 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_777 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 777 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_777_bind : case6MRow_777 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 777 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_777_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 777 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_777_ok : checkLimbsB 32 4294967296 1009 1601 777 0 (spComb 0 case6MRow_777 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_778 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 778 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_778_bind : case6MRow_778 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 778 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_778_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 778 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_778_ok : checkLimbsB 32 4294967296 1009 1601 778 0 (spComb 0 case6MRow_778 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_779 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 779 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_779_bind : case6MRow_779 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 779 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_779_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 779 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_779_ok : checkLimbsB 32 4294967296 1009 1601 779 0 (spComb 0 case6MRow_779 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_780 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 780 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_780_bind : case6MRow_780 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 780 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_780_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 780 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_780_ok : checkLimbsB 32 4294967296 1009 1601 780 0 (spComb 0 case6MRow_780 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_781 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 781 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_781_bind : case6MRow_781 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 781 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_781_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 781 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_781_ok : checkLimbsB 32 4294967296 1009 1601 781 0 (spComb 0 case6MRow_781 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_782 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 782 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_782_bind : case6MRow_782 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 782 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_782_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 782 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_782_ok : checkLimbsB 32 4294967296 1009 1601 782 0 (spComb 0 case6MRow_782 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_783 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 783 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_783_bind : case6MRow_783 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 783 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_783_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 783 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_783_ok : checkLimbsB 32 4294967296 1009 1601 783 0 (spComb 0 case6MRow_783 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_784 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 784 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_784_bind : case6MRow_784 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 784 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_784_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 784 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_784_ok : checkLimbsB 32 4294967296 1009 1601 784 0 (spComb 0 case6MRow_784 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_785 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 785 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_785_bind : case6MRow_785 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 785 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_785_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 785 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_785_ok : checkLimbsB 32 4294967296 1009 1601 785 0 (spComb 0 case6MRow_785 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_786 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 786 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_786_bind : case6MRow_786 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 786 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_786_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 786 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_786_ok : checkLimbsB 32 4294967296 1009 1601 786 0 (spComb 0 case6MRow_786 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_787 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 787 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_787_bind : case6MRow_787 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 787 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_787_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 787 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_787_ok : checkLimbsB 32 4294967296 1009 1601 787 0 (spComb 0 case6MRow_787 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_788 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 788 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_788_bind : case6MRow_788 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 788 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_788_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 788 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_788_ok : checkLimbsB 32 4294967296 1009 1601 788 0 (spComb 0 case6MRow_788 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_789 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 789 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_789_bind : case6MRow_789 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 789 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_789_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 789 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_789_ok : checkLimbsB 32 4294967296 1009 1601 789 0 (spComb 0 case6MRow_789 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_790 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 790 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_790_bind : case6MRow_790 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 790 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_790_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 790 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_790_ok : checkLimbsB 32 4294967296 1009 1601 790 0 (spComb 0 case6MRow_790 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_791 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 791 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_791_bind : case6MRow_791 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 791 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_791_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 791 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_791_ok : checkLimbsB 32 4294967296 1009 1601 791 0 (spComb 0 case6MRow_791 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_792 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 792 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_792_bind : case6MRow_792 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 792 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_792_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 792 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_792_ok : checkLimbsB 32 4294967296 1009 1601 792 0 (spComb 0 case6MRow_792 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_793 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 793 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_793_bind : case6MRow_793 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 793 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_793_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 793 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_793_ok : checkLimbsB 32 4294967296 1009 1601 793 0 (spComb 0 case6MRow_793 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_794 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 794 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_794_bind : case6MRow_794 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 794 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_794_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 794 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_794_ok : checkLimbsB 32 4294967296 1009 1601 794 0 (spComb 0 case6MRow_794 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_795 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 795 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_795_bind : case6MRow_795 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 795 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_795_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 795 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_795_ok : checkLimbsB 32 4294967296 1009 1601 795 0 (spComb 0 case6MRow_795 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_796 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 796 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_796_bind : case6MRow_796 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 796 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_796_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 796 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_796_ok : checkLimbsB 32 4294967296 1009 1601 796 0 (spComb 0 case6MRow_796 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_797 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 797 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_797_bind : case6MRow_797 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 797 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_797_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 797 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_797_ok : checkLimbsB 32 4294967296 1009 1601 797 0 (spComb 0 case6MRow_797 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_21 : List (List ℕ) := [
  case6MRow_765, case6MRow_766, case6MRow_767, case6MRow_768, case6MRow_769, case6MRow_770, case6MRow_771, case6MRow_772,
  case6MRow_773, case6MRow_774, case6MRow_775, case6MRow_776, case6MRow_777, case6MRow_778, case6MRow_779, case6MRow_780,
  case6MRow_781, case6MRow_782, case6MRow_783, case6MRow_784, case6MRow_785, case6MRow_786, case6MRow_787, case6MRow_788,
  case6MRow_789, case6MRow_790, case6MRow_791, case6MRow_792, case6MRow_793, case6MRow_794, case6MRow_795, case6MRow_796,
  case6MRow_797
]
theorem case6MRows_21_len : case6MRows_21.length = 33 := by simp only [case6MRows_21, List.length_cons, List.length_nil]

theorem case6NBound_c21 (i : ℕ) (h1 : 765 ≤ i) (h2 : i < 798) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 781
    (Packed53.rangeSplit 773
      (Packed53.rangeSplit 769
        (Packed53.rangeSplit 767
          (Packed53.rangeSplit 766
            (Packed53.rangeOne case6NBound_765_ok)
            (Packed53.rangeOne case6NBound_766_ok))
          (Packed53.rangeSplit 768
            (Packed53.rangeOne case6NBound_767_ok)
            (Packed53.rangeOne case6NBound_768_ok)))
        (Packed53.rangeSplit 771
          (Packed53.rangeSplit 770
            (Packed53.rangeOne case6NBound_769_ok)
            (Packed53.rangeOne case6NBound_770_ok))
          (Packed53.rangeSplit 772
            (Packed53.rangeOne case6NBound_771_ok)
            (Packed53.rangeOne case6NBound_772_ok))))
      (Packed53.rangeSplit 777
        (Packed53.rangeSplit 775
          (Packed53.rangeSplit 774
            (Packed53.rangeOne case6NBound_773_ok)
            (Packed53.rangeOne case6NBound_774_ok))
          (Packed53.rangeSplit 776
            (Packed53.rangeOne case6NBound_775_ok)
            (Packed53.rangeOne case6NBound_776_ok)))
        (Packed53.rangeSplit 779
          (Packed53.rangeSplit 778
            (Packed53.rangeOne case6NBound_777_ok)
            (Packed53.rangeOne case6NBound_778_ok))
          (Packed53.rangeSplit 780
            (Packed53.rangeOne case6NBound_779_ok)
            (Packed53.rangeOne case6NBound_780_ok)))))
    (Packed53.rangeSplit 789
      (Packed53.rangeSplit 785
        (Packed53.rangeSplit 783
          (Packed53.rangeSplit 782
            (Packed53.rangeOne case6NBound_781_ok)
            (Packed53.rangeOne case6NBound_782_ok))
          (Packed53.rangeSplit 784
            (Packed53.rangeOne case6NBound_783_ok)
            (Packed53.rangeOne case6NBound_784_ok)))
        (Packed53.rangeSplit 787
          (Packed53.rangeSplit 786
            (Packed53.rangeOne case6NBound_785_ok)
            (Packed53.rangeOne case6NBound_786_ok))
          (Packed53.rangeSplit 788
            (Packed53.rangeOne case6NBound_787_ok)
            (Packed53.rangeOne case6NBound_788_ok))))
      (Packed53.rangeSplit 793
        (Packed53.rangeSplit 791
          (Packed53.rangeSplit 790
            (Packed53.rangeOne case6NBound_789_ok)
            (Packed53.rangeOne case6NBound_790_ok))
          (Packed53.rangeSplit 792
            (Packed53.rangeOne case6NBound_791_ok)
            (Packed53.rangeOne case6NBound_792_ok)))
        (Packed53.rangeSplit 795
          (Packed53.rangeSplit 794
            (Packed53.rangeOne case6NBound_793_ok)
            (Packed53.rangeOne case6NBound_794_ok))
          (Packed53.rangeSplit 796
            (Packed53.rangeOne case6NBound_795_ok)
            (Packed53.rangeSplit 797
              (Packed53.rangeOne case6NBound_796_ok)
              (Packed53.rangeOne case6NBound_797_ok)))))))

theorem case6MRow_bind_c21 (i : ℕ) (h1 : 765 ≤ i) (h2 : i < 798) :
    case6MRows_21.getD (i - 765) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 781
    (Packed53.rangeSplit 773
      (Packed53.rangeSplit 769
        (Packed53.rangeSplit 767
          (Packed53.rangeSplit 766
            (Packed53.rangeOne case6MRow_765_bind)
            (Packed53.rangeOne case6MRow_766_bind))
          (Packed53.rangeSplit 768
            (Packed53.rangeOne case6MRow_767_bind)
            (Packed53.rangeOne case6MRow_768_bind)))
        (Packed53.rangeSplit 771
          (Packed53.rangeSplit 770
            (Packed53.rangeOne case6MRow_769_bind)
            (Packed53.rangeOne case6MRow_770_bind))
          (Packed53.rangeSplit 772
            (Packed53.rangeOne case6MRow_771_bind)
            (Packed53.rangeOne case6MRow_772_bind))))
      (Packed53.rangeSplit 777
        (Packed53.rangeSplit 775
          (Packed53.rangeSplit 774
            (Packed53.rangeOne case6MRow_773_bind)
            (Packed53.rangeOne case6MRow_774_bind))
          (Packed53.rangeSplit 776
            (Packed53.rangeOne case6MRow_775_bind)
            (Packed53.rangeOne case6MRow_776_bind)))
        (Packed53.rangeSplit 779
          (Packed53.rangeSplit 778
            (Packed53.rangeOne case6MRow_777_bind)
            (Packed53.rangeOne case6MRow_778_bind))
          (Packed53.rangeSplit 780
            (Packed53.rangeOne case6MRow_779_bind)
            (Packed53.rangeOne case6MRow_780_bind)))))
    (Packed53.rangeSplit 789
      (Packed53.rangeSplit 785
        (Packed53.rangeSplit 783
          (Packed53.rangeSplit 782
            (Packed53.rangeOne case6MRow_781_bind)
            (Packed53.rangeOne case6MRow_782_bind))
          (Packed53.rangeSplit 784
            (Packed53.rangeOne case6MRow_783_bind)
            (Packed53.rangeOne case6MRow_784_bind)))
        (Packed53.rangeSplit 787
          (Packed53.rangeSplit 786
            (Packed53.rangeOne case6MRow_785_bind)
            (Packed53.rangeOne case6MRow_786_bind))
          (Packed53.rangeSplit 788
            (Packed53.rangeOne case6MRow_787_bind)
            (Packed53.rangeOne case6MRow_788_bind))))
      (Packed53.rangeSplit 793
        (Packed53.rangeSplit 791
          (Packed53.rangeSplit 790
            (Packed53.rangeOne case6MRow_789_bind)
            (Packed53.rangeOne case6MRow_790_bind))
          (Packed53.rangeSplit 792
            (Packed53.rangeOne case6MRow_791_bind)
            (Packed53.rangeOne case6MRow_792_bind)))
        (Packed53.rangeSplit 795
          (Packed53.rangeSplit 794
            (Packed53.rangeOne case6MRow_793_bind)
            (Packed53.rangeOne case6MRow_794_bind))
          (Packed53.rangeSplit 796
            (Packed53.rangeOne case6MRow_795_bind)
            (Packed53.rangeSplit 797
              (Packed53.rangeOne case6MRow_796_bind)
              (Packed53.rangeOne case6MRow_797_bind)))))))

theorem case6Row_ok_c21 (i : ℕ) (h1 : 765 ≤ i) (h2 : i < 798) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_21.getD (i - 765) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 781
    (Packed53.rangeSplit 773
      (Packed53.rangeSplit 769
        (Packed53.rangeSplit 767
          (Packed53.rangeSplit 766
            (Packed53.rangeOne case6Row_765_ok)
            (Packed53.rangeOne case6Row_766_ok))
          (Packed53.rangeSplit 768
            (Packed53.rangeOne case6Row_767_ok)
            (Packed53.rangeOne case6Row_768_ok)))
        (Packed53.rangeSplit 771
          (Packed53.rangeSplit 770
            (Packed53.rangeOne case6Row_769_ok)
            (Packed53.rangeOne case6Row_770_ok))
          (Packed53.rangeSplit 772
            (Packed53.rangeOne case6Row_771_ok)
            (Packed53.rangeOne case6Row_772_ok))))
      (Packed53.rangeSplit 777
        (Packed53.rangeSplit 775
          (Packed53.rangeSplit 774
            (Packed53.rangeOne case6Row_773_ok)
            (Packed53.rangeOne case6Row_774_ok))
          (Packed53.rangeSplit 776
            (Packed53.rangeOne case6Row_775_ok)
            (Packed53.rangeOne case6Row_776_ok)))
        (Packed53.rangeSplit 779
          (Packed53.rangeSplit 778
            (Packed53.rangeOne case6Row_777_ok)
            (Packed53.rangeOne case6Row_778_ok))
          (Packed53.rangeSplit 780
            (Packed53.rangeOne case6Row_779_ok)
            (Packed53.rangeOne case6Row_780_ok)))))
    (Packed53.rangeSplit 789
      (Packed53.rangeSplit 785
        (Packed53.rangeSplit 783
          (Packed53.rangeSplit 782
            (Packed53.rangeOne case6Row_781_ok)
            (Packed53.rangeOne case6Row_782_ok))
          (Packed53.rangeSplit 784
            (Packed53.rangeOne case6Row_783_ok)
            (Packed53.rangeOne case6Row_784_ok)))
        (Packed53.rangeSplit 787
          (Packed53.rangeSplit 786
            (Packed53.rangeOne case6Row_785_ok)
            (Packed53.rangeOne case6Row_786_ok))
          (Packed53.rangeSplit 788
            (Packed53.rangeOne case6Row_787_ok)
            (Packed53.rangeOne case6Row_788_ok))))
      (Packed53.rangeSplit 793
        (Packed53.rangeSplit 791
          (Packed53.rangeSplit 790
            (Packed53.rangeOne case6Row_789_ok)
            (Packed53.rangeOne case6Row_790_ok))
          (Packed53.rangeSplit 792
            (Packed53.rangeOne case6Row_791_ok)
            (Packed53.rangeOne case6Row_792_ok)))
        (Packed53.rangeSplit 795
          (Packed53.rangeSplit 794
            (Packed53.rangeOne case6Row_793_ok)
            (Packed53.rangeOne case6Row_794_ok))
          (Packed53.rangeSplit 796
            (Packed53.rangeOne case6Row_795_ok)
            (Packed53.rangeSplit 797
              (Packed53.rangeOne case6Row_796_ok)
              (Packed53.rangeOne case6Row_797_ok)))))))

end Conjectures.Erdos.P931
