module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case2.FiveThreeCase2NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case2MRow_760 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 760 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_760_bind : case2MRow_760 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 760 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_760_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 760 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_760_ok : checkLimbsB 32 4294967296 1009 1050 760 0 (spComb 0 case2MRow_760 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_761 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 761 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_761_bind : case2MRow_761 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 761 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_761_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 761 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_761_ok : checkLimbsB 32 4294967296 1009 1050 761 0 (spComb 0 case2MRow_761 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_762 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 762 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_762_bind : case2MRow_762 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 762 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_762_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 762 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_762_ok : checkLimbsB 32 4294967296 1009 1050 762 0 (spComb 0 case2MRow_762 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_763 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 763 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_763_bind : case2MRow_763 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 763 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_763_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 763 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_763_ok : checkLimbsB 32 4294967296 1009 1050 763 0 (spComb 0 case2MRow_763 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_764 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 764 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_764_bind : case2MRow_764 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 764 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_764_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 764 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_764_ok : checkLimbsB 32 4294967296 1009 1050 764 0 (spComb 0 case2MRow_764 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_765 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 765 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_765_bind : case2MRow_765 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 765 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_765_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 765 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_765_ok : checkLimbsB 32 4294967296 1009 1050 765 0 (spComb 0 case2MRow_765 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_766 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 766 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_766_bind : case2MRow_766 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 766 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_766_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 766 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_766_ok : checkLimbsB 32 4294967296 1009 1050 766 0 (spComb 0 case2MRow_766 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_767 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 767 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_767_bind : case2MRow_767 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 767 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_767_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 767 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_767_ok : checkLimbsB 32 4294967296 1009 1050 767 0 (spComb 0 case2MRow_767 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_768 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 768 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_768_bind : case2MRow_768 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 768 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_768_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 768 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_768_ok : checkLimbsB 32 4294967296 1009 1050 768 0 (spComb 0 case2MRow_768 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_769 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 769 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_769_bind : case2MRow_769 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 769 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_769_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 769 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_769_ok : checkLimbsB 32 4294967296 1009 1050 769 0 (spComb 0 case2MRow_769 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_770 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 770 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_770_bind : case2MRow_770 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 770 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_770_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 770 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_770_ok : checkLimbsB 32 4294967296 1009 1050 770 0 (spComb 0 case2MRow_770 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_771 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 771 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_771_bind : case2MRow_771 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 771 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_771_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 771 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_771_ok : checkLimbsB 32 4294967296 1009 1050 771 0 (spComb 0 case2MRow_771 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_772 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 772 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_772_bind : case2MRow_772 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 772 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_772_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 772 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_772_ok : checkLimbsB 32 4294967296 1009 1050 772 0 (spComb 0 case2MRow_772 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_773 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 773 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_773_bind : case2MRow_773 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 773 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_773_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 773 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_773_ok : checkLimbsB 32 4294967296 1009 1050 773 0 (spComb 0 case2MRow_773 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_774 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 774 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_774_bind : case2MRow_774 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 774 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_774_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 774 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_774_ok : checkLimbsB 32 4294967296 1009 1050 774 0 (spComb 0 case2MRow_774 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_775 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 775 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_775_bind : case2MRow_775 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 775 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_775_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 775 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_775_ok : checkLimbsB 32 4294967296 1009 1050 775 0 (spComb 0 case2MRow_775 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_776 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 776 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_776_bind : case2MRow_776 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 776 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_776_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 776 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_776_ok : checkLimbsB 32 4294967296 1009 1050 776 0 (spComb 0 case2MRow_776 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_777 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 777 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_777_bind : case2MRow_777 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 777 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_777_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 777 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_777_ok : checkLimbsB 32 4294967296 1009 1050 777 0 (spComb 0 case2MRow_777 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_778 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 778 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_778_bind : case2MRow_778 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 778 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_778_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 778 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_778_ok : checkLimbsB 32 4294967296 1009 1050 778 0 (spComb 0 case2MRow_778 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_779 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 779 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_779_bind : case2MRow_779 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 779 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_779_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 779 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_779_ok : checkLimbsB 32 4294967296 1009 1050 779 0 (spComb 0 case2MRow_779 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_780 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 780 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_780_bind : case2MRow_780 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 780 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_780_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 780 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_780_ok : checkLimbsB 32 4294967296 1009 1050 780 0 (spComb 0 case2MRow_780 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_781 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 781 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_781_bind : case2MRow_781 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 781 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_781_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 781 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_781_ok : checkLimbsB 32 4294967296 1009 1050 781 0 (spComb 0 case2MRow_781 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_782 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 782 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_782_bind : case2MRow_782 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 782 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_782_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 782 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_782_ok : checkLimbsB 32 4294967296 1009 1050 782 0 (spComb 0 case2MRow_782 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_783 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 783 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_783_bind : case2MRow_783 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 783 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_783_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 783 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_783_ok : checkLimbsB 32 4294967296 1009 1050 783 0 (spComb 0 case2MRow_783 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_784 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 784 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_784_bind : case2MRow_784 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 784 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_784_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 784 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_784_ok : checkLimbsB 32 4294967296 1009 1050 784 0 (spComb 0 case2MRow_784 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_785 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 785 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_785_bind : case2MRow_785 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 785 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_785_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 785 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_785_ok : checkLimbsB 32 4294967296 1009 1050 785 0 (spComb 0 case2MRow_785 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_786 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 786 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_786_bind : case2MRow_786 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 786 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_786_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 786 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_786_ok : checkLimbsB 32 4294967296 1009 1050 786 0 (spComb 0 case2MRow_786 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_787 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 787 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_787_bind : case2MRow_787 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 787 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_787_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 787 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_787_ok : checkLimbsB 32 4294967296 1009 1050 787 0 (spComb 0 case2MRow_787 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_788 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 788 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_788_bind : case2MRow_788 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 788 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_788_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 788 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_788_ok : checkLimbsB 32 4294967296 1009 1050 788 0 (spComb 0 case2MRow_788 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_789 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 789 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_789_bind : case2MRow_789 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 789 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_789_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 789 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_789_ok : checkLimbsB 32 4294967296 1009 1050 789 0 (spComb 0 case2MRow_789 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_790 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 790 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_790_bind : case2MRow_790 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 790 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_790_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 790 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_790_ok : checkLimbsB 32 4294967296 1009 1050 790 0 (spComb 0 case2MRow_790 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_791 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 791 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_791_bind : case2MRow_791 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 791 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_791_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 791 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_791_ok : checkLimbsB 32 4294967296 1009 1050 791 0 (spComb 0 case2MRow_791 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_792 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 792 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_792_bind : case2MRow_792 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 792 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_792_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 792 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_792_ok : checkLimbsB 32 4294967296 1009 1050 792 0 (spComb 0 case2MRow_792 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_793 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 793 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_793_bind : case2MRow_793 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 793 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_793_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 793 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_793_ok : checkLimbsB 32 4294967296 1009 1050 793 0 (spComb 0 case2MRow_793 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_794 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 794 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_794_bind : case2MRow_794 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 794 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_794_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 794 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_794_ok : checkLimbsB 32 4294967296 1009 1050 794 0 (spComb 0 case2MRow_794 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_795 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 795 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_795_bind : case2MRow_795 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 795 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_795_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 795 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_795_ok : checkLimbsB 32 4294967296 1009 1050 795 0 (spComb 0 case2MRow_795 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_796 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 796 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_796_bind : case2MRow_796 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 796 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_796_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 796 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_796_ok : checkLimbsB 32 4294967296 1009 1050 796 0 (spComb 0 case2MRow_796 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_797 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 797 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_797_bind : case2MRow_797 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 797 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_797_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 797 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_797_ok : checkLimbsB 32 4294967296 1009 1050 797 0 (spComb 0 case2MRow_797 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_798 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 798 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_798_bind : case2MRow_798 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 798 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_798_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 798 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_798_ok : checkLimbsB 32 4294967296 1009 1050 798 0 (spComb 0 case2MRow_798 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_799 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 799 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_799_bind : case2MRow_799 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 799 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_799_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 799 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_799_ok : checkLimbsB 32 4294967296 1009 1050 799 0 (spComb 0 case2MRow_799 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_800 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 800 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_800_bind : case2MRow_800 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 800 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_800_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 800 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_800_ok : checkLimbsB 32 4294967296 1009 1050 800 0 (spComb 0 case2MRow_800 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_801 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 801 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_801_bind : case2MRow_801 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 801 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_801_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 801 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_801_ok : checkLimbsB 32 4294967296 1009 1050 801 0 (spComb 0 case2MRow_801 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_802 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 802 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_802_bind : case2MRow_802 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 802 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_802_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 802 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_802_ok : checkLimbsB 32 4294967296 1009 1050 802 0 (spComb 0 case2MRow_802 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_803 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 803 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_803_bind : case2MRow_803 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 803 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_803_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 803 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_803_ok : checkLimbsB 32 4294967296 1009 1050 803 0 (spComb 0 case2MRow_803 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_804 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 804 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_804_bind : case2MRow_804 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 804 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_804_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 804 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_804_ok : checkLimbsB 32 4294967296 1009 1050 804 0 (spComb 0 case2MRow_804 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_805 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 805 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_805_bind : case2MRow_805 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 805 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_805_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 805 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_805_ok : checkLimbsB 32 4294967296 1009 1050 805 0 (spComb 0 case2MRow_805 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_806 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 806 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_806_bind : case2MRow_806 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 806 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_806_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 806 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_806_ok : checkLimbsB 32 4294967296 1009 1050 806 0 (spComb 0 case2MRow_806 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_807 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 807 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_807_bind : case2MRow_807 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 807 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_807_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 807 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_807_ok : checkLimbsB 32 4294967296 1009 1050 807 0 (spComb 0 case2MRow_807 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_808 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 808 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_808_bind : case2MRow_808 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 808 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_808_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 808 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_808_ok : checkLimbsB 32 4294967296 1009 1050 808 0 (spComb 0 case2MRow_808 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_809 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 809 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_809_bind : case2MRow_809 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 809 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_809_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 809 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_809_ok : checkLimbsB 32 4294967296 1009 1050 809 0 (spComb 0 case2MRow_809 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_810 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 810 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_810_bind : case2MRow_810 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 810 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_810_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 810 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_810_ok : checkLimbsB 32 4294967296 1009 1050 810 0 (spComb 0 case2MRow_810 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_811 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 811 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_811_bind : case2MRow_811 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 811 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_811_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 811 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_811_ok : checkLimbsB 32 4294967296 1009 1050 811 0 (spComb 0 case2MRow_811 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_812 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 812 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_812_bind : case2MRow_812 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 812 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_812_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 812 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_812_ok : checkLimbsB 32 4294967296 1009 1050 812 0 (spComb 0 case2MRow_812 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_813 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 813 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_813_bind : case2MRow_813 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 813 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_813_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 813 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_813_ok : checkLimbsB 32 4294967296 1009 1050 813 0 (spComb 0 case2MRow_813 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_814 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 814 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_814_bind : case2MRow_814 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 814 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_814_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 814 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_814_ok : checkLimbsB 32 4294967296 1009 1050 814 0 (spComb 0 case2MRow_814 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_815 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 815 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_815_bind : case2MRow_815 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 815 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_815_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 815 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_815_ok : checkLimbsB 32 4294967296 1009 1050 815 0 (spComb 0 case2MRow_815 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_816 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 816 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_816_bind : case2MRow_816 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 816 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_816_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 816 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_816_ok : checkLimbsB 32 4294967296 1009 1050 816 0 (spComb 0 case2MRow_816 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_817 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 817 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_817_bind : case2MRow_817 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 817 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_817_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 817 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_817_ok : checkLimbsB 32 4294967296 1009 1050 817 0 (spComb 0 case2MRow_817 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_818 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 818 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_818_bind : case2MRow_818 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 818 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_818_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 818 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_818_ok : checkLimbsB 32 4294967296 1009 1050 818 0 (spComb 0 case2MRow_818 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_819 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 819 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_819_bind : case2MRow_819 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 819 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_819_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 819 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_819_ok : checkLimbsB 32 4294967296 1009 1050 819 0 (spComb 0 case2MRow_819 case2NPacked) = true := case2Product (by decide +kernel)

end Conjectures.Erdos.P931
