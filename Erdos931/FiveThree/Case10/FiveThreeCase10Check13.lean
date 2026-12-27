module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case10.FiveThreeCase10NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case10MRow_780 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 780 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_780_bind : case10MRow_780 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 780 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_780_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 780 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_780_ok : checkLimbsB 32 4294967296 1009 1017 780 0 (spComb 0 case10MRow_780 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_781 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 781 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_781_bind : case10MRow_781 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 781 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_781_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 781 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_781_ok : checkLimbsB 32 4294967296 1009 1017 781 0 (spComb 0 case10MRow_781 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_782 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 782 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_782_bind : case10MRow_782 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 782 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_782_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 782 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_782_ok : checkLimbsB 32 4294967296 1009 1017 782 0 (spComb 0 case10MRow_782 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_783 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 783 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_783_bind : case10MRow_783 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 783 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_783_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 783 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_783_ok : checkLimbsB 32 4294967296 1009 1017 783 0 (spComb 0 case10MRow_783 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_784 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 784 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_784_bind : case10MRow_784 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 784 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_784_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 784 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_784_ok : checkLimbsB 32 4294967296 1009 1017 784 0 (spComb 0 case10MRow_784 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_785 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 785 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_785_bind : case10MRow_785 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 785 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_785_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 785 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_785_ok : checkLimbsB 32 4294967296 1009 1017 785 0 (spComb 0 case10MRow_785 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_786 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 786 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_786_bind : case10MRow_786 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 786 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_786_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 786 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_786_ok : checkLimbsB 32 4294967296 1009 1017 786 0 (spComb 0 case10MRow_786 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_787 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 787 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_787_bind : case10MRow_787 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 787 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_787_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 787 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_787_ok : checkLimbsB 32 4294967296 1009 1017 787 0 (spComb 0 case10MRow_787 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_788 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 788 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_788_bind : case10MRow_788 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 788 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_788_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 788 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_788_ok : checkLimbsB 32 4294967296 1009 1017 788 0 (spComb 0 case10MRow_788 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_789 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 789 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_789_bind : case10MRow_789 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 789 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_789_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 789 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_789_ok : checkLimbsB 32 4294967296 1009 1017 789 0 (spComb 0 case10MRow_789 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_790 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 790 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_790_bind : case10MRow_790 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 790 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_790_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 790 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_790_ok : checkLimbsB 32 4294967296 1009 1017 790 0 (spComb 0 case10MRow_790 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_791 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 791 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_791_bind : case10MRow_791 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 791 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_791_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 791 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_791_ok : checkLimbsB 32 4294967296 1009 1017 791 0 (spComb 0 case10MRow_791 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_792 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 792 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_792_bind : case10MRow_792 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 792 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_792_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 792 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_792_ok : checkLimbsB 32 4294967296 1009 1017 792 0 (spComb 0 case10MRow_792 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_793 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 793 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_793_bind : case10MRow_793 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 793 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_793_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 793 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_793_ok : checkLimbsB 32 4294967296 1009 1017 793 0 (spComb 0 case10MRow_793 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_794 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 794 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_794_bind : case10MRow_794 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 794 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_794_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 794 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_794_ok : checkLimbsB 32 4294967296 1009 1017 794 0 (spComb 0 case10MRow_794 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_795 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 795 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_795_bind : case10MRow_795 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 795 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_795_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 795 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_795_ok : checkLimbsB 32 4294967296 1009 1017 795 0 (spComb 0 case10MRow_795 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_796 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 796 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_796_bind : case10MRow_796 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 796 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_796_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 796 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_796_ok : checkLimbsB 32 4294967296 1009 1017 796 0 (spComb 0 case10MRow_796 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_797 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 797 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_797_bind : case10MRow_797 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 797 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_797_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 797 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_797_ok : checkLimbsB 32 4294967296 1009 1017 797 0 (spComb 0 case10MRow_797 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_798 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 798 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_798_bind : case10MRow_798 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 798 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_798_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 798 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_798_ok : checkLimbsB 32 4294967296 1009 1017 798 0 (spComb 0 case10MRow_798 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_799 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 799 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_799_bind : case10MRow_799 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 799 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_799_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 799 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_799_ok : checkLimbsB 32 4294967296 1009 1017 799 0 (spComb 0 case10MRow_799 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_800 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 800 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_800_bind : case10MRow_800 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 800 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_800_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 800 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_800_ok : checkLimbsB 32 4294967296 1009 1017 800 0 (spComb 0 case10MRow_800 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_801 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 801 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_801_bind : case10MRow_801 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 801 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_801_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 801 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_801_ok : checkLimbsB 32 4294967296 1009 1017 801 0 (spComb 0 case10MRow_801 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_802 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 802 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_802_bind : case10MRow_802 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 802 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_802_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 802 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_802_ok : checkLimbsB 32 4294967296 1009 1017 802 0 (spComb 0 case10MRow_802 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_803 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 803 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_803_bind : case10MRow_803 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 803 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_803_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 803 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_803_ok : checkLimbsB 32 4294967296 1009 1017 803 0 (spComb 0 case10MRow_803 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_804 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 804 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_804_bind : case10MRow_804 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 804 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_804_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 804 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_804_ok : checkLimbsB 32 4294967296 1009 1017 804 0 (spComb 0 case10MRow_804 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_805 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 805 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_805_bind : case10MRow_805 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 805 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_805_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 805 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_805_ok : checkLimbsB 32 4294967296 1009 1017 805 0 (spComb 0 case10MRow_805 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_806 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 806 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_806_bind : case10MRow_806 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 806 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_806_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 806 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_806_ok : checkLimbsB 32 4294967296 1009 1017 806 0 (spComb 0 case10MRow_806 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_807 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 807 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_807_bind : case10MRow_807 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 807 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_807_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 807 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_807_ok : checkLimbsB 32 4294967296 1009 1017 807 0 (spComb 0 case10MRow_807 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_808 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 808 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_808_bind : case10MRow_808 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 808 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_808_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 808 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_808_ok : checkLimbsB 32 4294967296 1009 1017 808 0 (spComb 0 case10MRow_808 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_809 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 809 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_809_bind : case10MRow_809 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 809 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_809_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 809 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_809_ok : checkLimbsB 32 4294967296 1009 1017 809 0 (spComb 0 case10MRow_809 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_810 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 810 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_810_bind : case10MRow_810 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 810 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_810_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 810 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_810_ok : checkLimbsB 32 4294967296 1009 1017 810 0 (spComb 0 case10MRow_810 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_811 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 811 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_811_bind : case10MRow_811 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 811 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_811_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 811 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_811_ok : checkLimbsB 32 4294967296 1009 1017 811 0 (spComb 0 case10MRow_811 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_812 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 812 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_812_bind : case10MRow_812 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 812 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_812_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 812 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_812_ok : checkLimbsB 32 4294967296 1009 1017 812 0 (spComb 0 case10MRow_812 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_813 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 813 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_813_bind : case10MRow_813 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 813 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_813_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 813 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_813_ok : checkLimbsB 32 4294967296 1009 1017 813 0 (spComb 0 case10MRow_813 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_814 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 814 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_814_bind : case10MRow_814 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 814 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_814_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 814 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_814_ok : checkLimbsB 32 4294967296 1009 1017 814 0 (spComb 0 case10MRow_814 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_815 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 815 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_815_bind : case10MRow_815 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 815 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_815_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 815 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_815_ok : checkLimbsB 32 4294967296 1009 1017 815 0 (spComb 0 case10MRow_815 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_816 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 816 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_816_bind : case10MRow_816 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 816 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_816_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 816 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_816_ok : checkLimbsB 32 4294967296 1009 1017 816 0 (spComb 0 case10MRow_816 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_817 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 817 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_817_bind : case10MRow_817 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 817 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_817_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 817 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_817_ok : checkLimbsB 32 4294967296 1009 1017 817 0 (spComb 0 case10MRow_817 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_818 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 818 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_818_bind : case10MRow_818 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 818 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_818_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 818 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_818_ok : checkLimbsB 32 4294967296 1009 1017 818 0 (spComb 0 case10MRow_818 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_819 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 819 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_819_bind : case10MRow_819 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 819 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_819_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 819 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_819_ok : checkLimbsB 32 4294967296 1009 1017 819 0 (spComb 0 case10MRow_819 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_820 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 820 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_820_bind : case10MRow_820 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 820 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_820_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 820 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_820_ok : checkLimbsB 32 4294967296 1009 1017 820 0 (spComb 0 case10MRow_820 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_821 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 821 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_821_bind : case10MRow_821 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 821 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_821_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 821 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_821_ok : checkLimbsB 32 4294967296 1009 1017 821 0 (spComb 0 case10MRow_821 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_822 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 822 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_822_bind : case10MRow_822 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 822 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_822_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 822 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_822_ok : checkLimbsB 32 4294967296 1009 1017 822 0 (spComb 0 case10MRow_822 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_823 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 823 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_823_bind : case10MRow_823 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 823 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_823_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 823 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_823_ok : checkLimbsB 32 4294967296 1009 1017 823 0 (spComb 0 case10MRow_823 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_824 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 824 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_824_bind : case10MRow_824 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 824 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_824_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 824 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_824_ok : checkLimbsB 32 4294967296 1009 1017 824 0 (spComb 0 case10MRow_824 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_825 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 825 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_825_bind : case10MRow_825 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 825 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_825_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 825 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_825_ok : checkLimbsB 32 4294967296 1009 1017 825 0 (spComb 0 case10MRow_825 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_826 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 826 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_826_bind : case10MRow_826 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 826 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_826_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 826 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_826_ok : checkLimbsB 32 4294967296 1009 1017 826 0 (spComb 0 case10MRow_826 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_827 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 827 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_827_bind : case10MRow_827 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 827 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_827_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 827 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_827_ok : checkLimbsB 32 4294967296 1009 1017 827 0 (spComb 0 case10MRow_827 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_828 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 828 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_828_bind : case10MRow_828 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 828 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_828_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 828 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_828_ok : checkLimbsB 32 4294967296 1009 1017 828 0 (spComb 0 case10MRow_828 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_829 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 829 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_829_bind : case10MRow_829 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 829 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_829_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 829 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_829_ok : checkLimbsB 32 4294967296 1009 1017 829 0 (spComb 0 case10MRow_829 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_830 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 830 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_830_bind : case10MRow_830 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 830 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_830_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 830 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_830_ok : checkLimbsB 32 4294967296 1009 1017 830 0 (spComb 0 case10MRow_830 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_831 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 831 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_831_bind : case10MRow_831 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 831 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_831_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 831 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_831_ok : checkLimbsB 32 4294967296 1009 1017 831 0 (spComb 0 case10MRow_831 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_832 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 832 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_832_bind : case10MRow_832 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 832 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_832_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 832 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_832_ok : checkLimbsB 32 4294967296 1009 1017 832 0 (spComb 0 case10MRow_832 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_833 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 833 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_833_bind : case10MRow_833 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 833 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_833_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 833 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_833_ok : checkLimbsB 32 4294967296 1009 1017 833 0 (spComb 0 case10MRow_833 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_834 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 834 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_834_bind : case10MRow_834 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 834 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_834_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 834 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_834_ok : checkLimbsB 32 4294967296 1009 1017 834 0 (spComb 0 case10MRow_834 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_835 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 835 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_835_bind : case10MRow_835 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 835 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_835_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 835 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_835_ok : checkLimbsB 32 4294967296 1009 1017 835 0 (spComb 0 case10MRow_835 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_836 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 836 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_836_bind : case10MRow_836 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 836 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_836_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 836 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_836_ok : checkLimbsB 32 4294967296 1009 1017 836 0 (spComb 0 case10MRow_836 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_837 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 837 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_837_bind : case10MRow_837 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 837 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_837_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 837 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_837_ok : checkLimbsB 32 4294967296 1009 1017 837 0 (spComb 0 case10MRow_837 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_838 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 838 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_838_bind : case10MRow_838 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 838 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_838_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 838 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_838_ok : checkLimbsB 32 4294967296 1009 1017 838 0 (spComb 0 case10MRow_838 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_839 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 839 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_839_bind : case10MRow_839 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 839 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_839_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 839 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_839_ok : checkLimbsB 32 4294967296 1009 1017 839 0 (spComb 0 case10MRow_839 case10NPacked) = true := case10Product (by decide +kernel)

end Conjectures.Erdos.P931
