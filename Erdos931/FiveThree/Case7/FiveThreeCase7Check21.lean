module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_757 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 757 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_757_bind : case7MRow_757 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 757 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_757_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 757 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_757_ok : checkLimbsB 32 4294967296 1009 1601 757 0 (spComb 0 case7MRow_757 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_758 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 758 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_758_bind : case7MRow_758 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 758 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_758_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 758 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_758_ok : checkLimbsB 32 4294967296 1009 1601 758 0 (spComb 0 case7MRow_758 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_759 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 759 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_759_bind : case7MRow_759 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 759 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_759_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 759 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_759_ok : checkLimbsB 32 4294967296 1009 1601 759 0 (spComb 0 case7MRow_759 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_760 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 760 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_760_bind : case7MRow_760 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 760 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_760_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 760 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_760_ok : checkLimbsB 32 4294967296 1009 1601 760 0 (spComb 0 case7MRow_760 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_761 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 761 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_761_bind : case7MRow_761 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 761 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_761_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 761 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_761_ok : checkLimbsB 32 4294967296 1009 1601 761 0 (spComb 0 case7MRow_761 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_762 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 762 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_762_bind : case7MRow_762 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 762 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_762_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 762 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_762_ok : checkLimbsB 32 4294967296 1009 1601 762 0 (spComb 0 case7MRow_762 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_763 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 763 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_763_bind : case7MRow_763 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 763 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_763_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 763 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_763_ok : checkLimbsB 32 4294967296 1009 1601 763 0 (spComb 0 case7MRow_763 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_764 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 764 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_764_bind : case7MRow_764 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 764 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_764_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 764 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_764_ok : checkLimbsB 32 4294967296 1009 1601 764 0 (spComb 0 case7MRow_764 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_765 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 765 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_765_bind : case7MRow_765 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 765 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_765_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 765 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_765_ok : checkLimbsB 32 4294967296 1009 1601 765 0 (spComb 0 case7MRow_765 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_766 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 766 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_766_bind : case7MRow_766 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 766 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_766_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 766 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_766_ok : checkLimbsB 32 4294967296 1009 1601 766 0 (spComb 0 case7MRow_766 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_767 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 767 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_767_bind : case7MRow_767 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 767 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_767_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 767 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_767_ok : checkLimbsB 32 4294967296 1009 1601 767 0 (spComb 0 case7MRow_767 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_768 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 768 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_768_bind : case7MRow_768 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 768 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_768_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 768 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_768_ok : checkLimbsB 32 4294967296 1009 1601 768 0 (spComb 0 case7MRow_768 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_769 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 769 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_769_bind : case7MRow_769 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 769 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_769_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 769 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_769_ok : checkLimbsB 32 4294967296 1009 1601 769 0 (spComb 0 case7MRow_769 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_770 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 770 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_770_bind : case7MRow_770 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 770 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_770_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 770 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_770_ok : checkLimbsB 32 4294967296 1009 1601 770 0 (spComb 0 case7MRow_770 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_771 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 771 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_771_bind : case7MRow_771 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 771 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_771_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 771 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_771_ok : checkLimbsB 32 4294967296 1009 1601 771 0 (spComb 0 case7MRow_771 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_772 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 772 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_772_bind : case7MRow_772 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 772 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_772_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 772 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_772_ok : checkLimbsB 32 4294967296 1009 1601 772 0 (spComb 0 case7MRow_772 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_773 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 773 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_773_bind : case7MRow_773 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 773 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_773_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 773 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_773_ok : checkLimbsB 32 4294967296 1009 1601 773 0 (spComb 0 case7MRow_773 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_774 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 774 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_774_bind : case7MRow_774 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 774 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_774_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 774 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_774_ok : checkLimbsB 32 4294967296 1009 1601 774 0 (spComb 0 case7MRow_774 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_775 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 775 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_775_bind : case7MRow_775 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 775 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_775_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 775 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_775_ok : checkLimbsB 32 4294967296 1009 1601 775 0 (spComb 0 case7MRow_775 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_776 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 776 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_776_bind : case7MRow_776 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 776 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_776_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 776 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_776_ok : checkLimbsB 32 4294967296 1009 1601 776 0 (spComb 0 case7MRow_776 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_777 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 777 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_777_bind : case7MRow_777 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 777 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_777_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 777 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_777_ok : checkLimbsB 32 4294967296 1009 1601 777 0 (spComb 0 case7MRow_777 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_778 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 778 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_778_bind : case7MRow_778 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 778 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_778_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 778 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_778_ok : checkLimbsB 32 4294967296 1009 1601 778 0 (spComb 0 case7MRow_778 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_779 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 779 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_779_bind : case7MRow_779 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 779 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_779_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 779 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_779_ok : checkLimbsB 32 4294967296 1009 1601 779 0 (spComb 0 case7MRow_779 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_780 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 780 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_780_bind : case7MRow_780 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 780 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_780_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 780 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_780_ok : checkLimbsB 32 4294967296 1009 1601 780 0 (spComb 0 case7MRow_780 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_781 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 781 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_781_bind : case7MRow_781 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 781 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_781_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 781 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_781_ok : checkLimbsB 32 4294967296 1009 1601 781 0 (spComb 0 case7MRow_781 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_782 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 782 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_782_bind : case7MRow_782 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 782 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_782_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 782 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_782_ok : checkLimbsB 32 4294967296 1009 1601 782 0 (spComb 0 case7MRow_782 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_783 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 783 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_783_bind : case7MRow_783 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 783 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_783_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 783 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_783_ok : checkLimbsB 32 4294967296 1009 1601 783 0 (spComb 0 case7MRow_783 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_784 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 784 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_784_bind : case7MRow_784 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 784 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_784_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 784 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_784_ok : checkLimbsB 32 4294967296 1009 1601 784 0 (spComb 0 case7MRow_784 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_785 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 785 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_785_bind : case7MRow_785 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 785 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_785_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 785 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_785_ok : checkLimbsB 32 4294967296 1009 1601 785 0 (spComb 0 case7MRow_785 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_786 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 786 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_786_bind : case7MRow_786 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 786 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_786_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 786 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_786_ok : checkLimbsB 32 4294967296 1009 1601 786 0 (spComb 0 case7MRow_786 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_787 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 787 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_787_bind : case7MRow_787 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 787 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_787_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 787 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_787_ok : checkLimbsB 32 4294967296 1009 1601 787 0 (spComb 0 case7MRow_787 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_788 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 788 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_788_bind : case7MRow_788 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 788 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_788_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 788 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_788_ok : checkLimbsB 32 4294967296 1009 1601 788 0 (spComb 0 case7MRow_788 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_789 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 789 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_789_bind : case7MRow_789 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 789 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_789_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 789 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_789_ok : checkLimbsB 32 4294967296 1009 1601 789 0 (spComb 0 case7MRow_789 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_790 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 790 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_790_bind : case7MRow_790 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 790 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_790_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 790 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_790_ok : checkLimbsB 32 4294967296 1009 1601 790 0 (spComb 0 case7MRow_790 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_791 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 791 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_791_bind : case7MRow_791 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 791 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_791_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 791 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_791_ok : checkLimbsB 32 4294967296 1009 1601 791 0 (spComb 0 case7MRow_791 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_792 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 792 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_792_bind : case7MRow_792 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 792 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_792_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 792 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_792_ok : checkLimbsB 32 4294967296 1009 1601 792 0 (spComb 0 case7MRow_792 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_793 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 793 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_793_bind : case7MRow_793 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 793 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_793_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 793 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_793_ok : checkLimbsB 32 4294967296 1009 1601 793 0 (spComb 0 case7MRow_793 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_794 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 794 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_794_bind : case7MRow_794 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 794 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_794_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 794 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_794_ok : checkLimbsB 32 4294967296 1009 1601 794 0 (spComb 0 case7MRow_794 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_795 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 795 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_795_bind : case7MRow_795 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 795 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_795_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 795 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_795_ok : checkLimbsB 32 4294967296 1009 1601 795 0 (spComb 0 case7MRow_795 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_21 : List (List ℕ) := [
  case7MRow_757, case7MRow_758, case7MRow_759, case7MRow_760, case7MRow_761, case7MRow_762, case7MRow_763, case7MRow_764,
  case7MRow_765, case7MRow_766, case7MRow_767, case7MRow_768, case7MRow_769, case7MRow_770, case7MRow_771, case7MRow_772,
  case7MRow_773, case7MRow_774, case7MRow_775, case7MRow_776, case7MRow_777, case7MRow_778, case7MRow_779, case7MRow_780,
  case7MRow_781, case7MRow_782, case7MRow_783, case7MRow_784, case7MRow_785, case7MRow_786, case7MRow_787, case7MRow_788,
  case7MRow_789, case7MRow_790, case7MRow_791, case7MRow_792, case7MRow_793, case7MRow_794, case7MRow_795
]
theorem case7MRows_21_len : case7MRows_21.length = 39 := by simp only [case7MRows_21, List.length_cons, List.length_nil]

theorem case7NBound_c21 (i : ℕ) (h1 : 757 ≤ i) (h2 : i < 796) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 776
    (Packed53.rangeSplit 766
      (Packed53.rangeSplit 761
        (Packed53.rangeSplit 759
          (Packed53.rangeSplit 758
            (Packed53.rangeOne case7NBound_757_ok)
            (Packed53.rangeOne case7NBound_758_ok))
          (Packed53.rangeSplit 760
            (Packed53.rangeOne case7NBound_759_ok)
            (Packed53.rangeOne case7NBound_760_ok)))
        (Packed53.rangeSplit 763
          (Packed53.rangeSplit 762
            (Packed53.rangeOne case7NBound_761_ok)
            (Packed53.rangeOne case7NBound_762_ok))
          (Packed53.rangeSplit 764
            (Packed53.rangeOne case7NBound_763_ok)
            (Packed53.rangeSplit 765
              (Packed53.rangeOne case7NBound_764_ok)
              (Packed53.rangeOne case7NBound_765_ok)))))
      (Packed53.rangeSplit 771
        (Packed53.rangeSplit 768
          (Packed53.rangeSplit 767
            (Packed53.rangeOne case7NBound_766_ok)
            (Packed53.rangeOne case7NBound_767_ok))
          (Packed53.rangeSplit 769
            (Packed53.rangeOne case7NBound_768_ok)
            (Packed53.rangeSplit 770
              (Packed53.rangeOne case7NBound_769_ok)
              (Packed53.rangeOne case7NBound_770_ok))))
        (Packed53.rangeSplit 773
          (Packed53.rangeSplit 772
            (Packed53.rangeOne case7NBound_771_ok)
            (Packed53.rangeOne case7NBound_772_ok))
          (Packed53.rangeSplit 774
            (Packed53.rangeOne case7NBound_773_ok)
            (Packed53.rangeSplit 775
              (Packed53.rangeOne case7NBound_774_ok)
              (Packed53.rangeOne case7NBound_775_ok))))))
    (Packed53.rangeSplit 786
      (Packed53.rangeSplit 781
        (Packed53.rangeSplit 778
          (Packed53.rangeSplit 777
            (Packed53.rangeOne case7NBound_776_ok)
            (Packed53.rangeOne case7NBound_777_ok))
          (Packed53.rangeSplit 779
            (Packed53.rangeOne case7NBound_778_ok)
            (Packed53.rangeSplit 780
              (Packed53.rangeOne case7NBound_779_ok)
              (Packed53.rangeOne case7NBound_780_ok))))
        (Packed53.rangeSplit 783
          (Packed53.rangeSplit 782
            (Packed53.rangeOne case7NBound_781_ok)
            (Packed53.rangeOne case7NBound_782_ok))
          (Packed53.rangeSplit 784
            (Packed53.rangeOne case7NBound_783_ok)
            (Packed53.rangeSplit 785
              (Packed53.rangeOne case7NBound_784_ok)
              (Packed53.rangeOne case7NBound_785_ok)))))
      (Packed53.rangeSplit 791
        (Packed53.rangeSplit 788
          (Packed53.rangeSplit 787
            (Packed53.rangeOne case7NBound_786_ok)
            (Packed53.rangeOne case7NBound_787_ok))
          (Packed53.rangeSplit 789
            (Packed53.rangeOne case7NBound_788_ok)
            (Packed53.rangeSplit 790
              (Packed53.rangeOne case7NBound_789_ok)
              (Packed53.rangeOne case7NBound_790_ok))))
        (Packed53.rangeSplit 793
          (Packed53.rangeSplit 792
            (Packed53.rangeOne case7NBound_791_ok)
            (Packed53.rangeOne case7NBound_792_ok))
          (Packed53.rangeSplit 794
            (Packed53.rangeOne case7NBound_793_ok)
            (Packed53.rangeSplit 795
              (Packed53.rangeOne case7NBound_794_ok)
              (Packed53.rangeOne case7NBound_795_ok)))))))

theorem case7MRow_bind_c21 (i : ℕ) (h1 : 757 ≤ i) (h2 : i < 796) :
    case7MRows_21.getD (i - 757) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 776
    (Packed53.rangeSplit 766
      (Packed53.rangeSplit 761
        (Packed53.rangeSplit 759
          (Packed53.rangeSplit 758
            (Packed53.rangeOne case7MRow_757_bind)
            (Packed53.rangeOne case7MRow_758_bind))
          (Packed53.rangeSplit 760
            (Packed53.rangeOne case7MRow_759_bind)
            (Packed53.rangeOne case7MRow_760_bind)))
        (Packed53.rangeSplit 763
          (Packed53.rangeSplit 762
            (Packed53.rangeOne case7MRow_761_bind)
            (Packed53.rangeOne case7MRow_762_bind))
          (Packed53.rangeSplit 764
            (Packed53.rangeOne case7MRow_763_bind)
            (Packed53.rangeSplit 765
              (Packed53.rangeOne case7MRow_764_bind)
              (Packed53.rangeOne case7MRow_765_bind)))))
      (Packed53.rangeSplit 771
        (Packed53.rangeSplit 768
          (Packed53.rangeSplit 767
            (Packed53.rangeOne case7MRow_766_bind)
            (Packed53.rangeOne case7MRow_767_bind))
          (Packed53.rangeSplit 769
            (Packed53.rangeOne case7MRow_768_bind)
            (Packed53.rangeSplit 770
              (Packed53.rangeOne case7MRow_769_bind)
              (Packed53.rangeOne case7MRow_770_bind))))
        (Packed53.rangeSplit 773
          (Packed53.rangeSplit 772
            (Packed53.rangeOne case7MRow_771_bind)
            (Packed53.rangeOne case7MRow_772_bind))
          (Packed53.rangeSplit 774
            (Packed53.rangeOne case7MRow_773_bind)
            (Packed53.rangeSplit 775
              (Packed53.rangeOne case7MRow_774_bind)
              (Packed53.rangeOne case7MRow_775_bind))))))
    (Packed53.rangeSplit 786
      (Packed53.rangeSplit 781
        (Packed53.rangeSplit 778
          (Packed53.rangeSplit 777
            (Packed53.rangeOne case7MRow_776_bind)
            (Packed53.rangeOne case7MRow_777_bind))
          (Packed53.rangeSplit 779
            (Packed53.rangeOne case7MRow_778_bind)
            (Packed53.rangeSplit 780
              (Packed53.rangeOne case7MRow_779_bind)
              (Packed53.rangeOne case7MRow_780_bind))))
        (Packed53.rangeSplit 783
          (Packed53.rangeSplit 782
            (Packed53.rangeOne case7MRow_781_bind)
            (Packed53.rangeOne case7MRow_782_bind))
          (Packed53.rangeSplit 784
            (Packed53.rangeOne case7MRow_783_bind)
            (Packed53.rangeSplit 785
              (Packed53.rangeOne case7MRow_784_bind)
              (Packed53.rangeOne case7MRow_785_bind)))))
      (Packed53.rangeSplit 791
        (Packed53.rangeSplit 788
          (Packed53.rangeSplit 787
            (Packed53.rangeOne case7MRow_786_bind)
            (Packed53.rangeOne case7MRow_787_bind))
          (Packed53.rangeSplit 789
            (Packed53.rangeOne case7MRow_788_bind)
            (Packed53.rangeSplit 790
              (Packed53.rangeOne case7MRow_789_bind)
              (Packed53.rangeOne case7MRow_790_bind))))
        (Packed53.rangeSplit 793
          (Packed53.rangeSplit 792
            (Packed53.rangeOne case7MRow_791_bind)
            (Packed53.rangeOne case7MRow_792_bind))
          (Packed53.rangeSplit 794
            (Packed53.rangeOne case7MRow_793_bind)
            (Packed53.rangeSplit 795
              (Packed53.rangeOne case7MRow_794_bind)
              (Packed53.rangeOne case7MRow_795_bind)))))))

theorem case7Row_ok_c21 (i : ℕ) (h1 : 757 ≤ i) (h2 : i < 796) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_21.getD (i - 757) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 776
    (Packed53.rangeSplit 766
      (Packed53.rangeSplit 761
        (Packed53.rangeSplit 759
          (Packed53.rangeSplit 758
            (Packed53.rangeOne case7Row_757_ok)
            (Packed53.rangeOne case7Row_758_ok))
          (Packed53.rangeSplit 760
            (Packed53.rangeOne case7Row_759_ok)
            (Packed53.rangeOne case7Row_760_ok)))
        (Packed53.rangeSplit 763
          (Packed53.rangeSplit 762
            (Packed53.rangeOne case7Row_761_ok)
            (Packed53.rangeOne case7Row_762_ok))
          (Packed53.rangeSplit 764
            (Packed53.rangeOne case7Row_763_ok)
            (Packed53.rangeSplit 765
              (Packed53.rangeOne case7Row_764_ok)
              (Packed53.rangeOne case7Row_765_ok)))))
      (Packed53.rangeSplit 771
        (Packed53.rangeSplit 768
          (Packed53.rangeSplit 767
            (Packed53.rangeOne case7Row_766_ok)
            (Packed53.rangeOne case7Row_767_ok))
          (Packed53.rangeSplit 769
            (Packed53.rangeOne case7Row_768_ok)
            (Packed53.rangeSplit 770
              (Packed53.rangeOne case7Row_769_ok)
              (Packed53.rangeOne case7Row_770_ok))))
        (Packed53.rangeSplit 773
          (Packed53.rangeSplit 772
            (Packed53.rangeOne case7Row_771_ok)
            (Packed53.rangeOne case7Row_772_ok))
          (Packed53.rangeSplit 774
            (Packed53.rangeOne case7Row_773_ok)
            (Packed53.rangeSplit 775
              (Packed53.rangeOne case7Row_774_ok)
              (Packed53.rangeOne case7Row_775_ok))))))
    (Packed53.rangeSplit 786
      (Packed53.rangeSplit 781
        (Packed53.rangeSplit 778
          (Packed53.rangeSplit 777
            (Packed53.rangeOne case7Row_776_ok)
            (Packed53.rangeOne case7Row_777_ok))
          (Packed53.rangeSplit 779
            (Packed53.rangeOne case7Row_778_ok)
            (Packed53.rangeSplit 780
              (Packed53.rangeOne case7Row_779_ok)
              (Packed53.rangeOne case7Row_780_ok))))
        (Packed53.rangeSplit 783
          (Packed53.rangeSplit 782
            (Packed53.rangeOne case7Row_781_ok)
            (Packed53.rangeOne case7Row_782_ok))
          (Packed53.rangeSplit 784
            (Packed53.rangeOne case7Row_783_ok)
            (Packed53.rangeSplit 785
              (Packed53.rangeOne case7Row_784_ok)
              (Packed53.rangeOne case7Row_785_ok)))))
      (Packed53.rangeSplit 791
        (Packed53.rangeSplit 788
          (Packed53.rangeSplit 787
            (Packed53.rangeOne case7Row_786_ok)
            (Packed53.rangeOne case7Row_787_ok))
          (Packed53.rangeSplit 789
            (Packed53.rangeOne case7Row_788_ok)
            (Packed53.rangeSplit 790
              (Packed53.rangeOne case7Row_789_ok)
              (Packed53.rangeOne case7Row_790_ok))))
        (Packed53.rangeSplit 793
          (Packed53.rangeSplit 792
            (Packed53.rangeOne case7Row_791_ok)
            (Packed53.rangeOne case7Row_792_ok))
          (Packed53.rangeSplit 794
            (Packed53.rangeOne case7Row_793_ok)
            (Packed53.rangeSplit 795
              (Packed53.rangeOne case7Row_794_ok)
              (Packed53.rangeOne case7Row_795_ok)))))))

end Conjectures.Erdos.P931
