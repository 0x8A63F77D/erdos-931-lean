module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case5.FiveThreeCase5NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case5MRow_777 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 777 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_777_bind : case5MRow_777 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 777 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_777_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 777 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_777_ok : checkLimbsB 32 4294967296 1009 1397 777 0 (spComb 0 case5MRow_777 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_778 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 778 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_778_bind : case5MRow_778 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 778 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_778_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 778 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_778_ok : checkLimbsB 32 4294967296 1009 1397 778 0 (spComb 0 case5MRow_778 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_779 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 779 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_779_bind : case5MRow_779 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 779 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_779_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 779 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_779_ok : checkLimbsB 32 4294967296 1009 1397 779 0 (spComb 0 case5MRow_779 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_780 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 780 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_780_bind : case5MRow_780 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 780 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_780_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 780 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_780_ok : checkLimbsB 32 4294967296 1009 1397 780 0 (spComb 0 case5MRow_780 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_781 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 781 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_781_bind : case5MRow_781 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 781 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_781_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 781 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_781_ok : checkLimbsB 32 4294967296 1009 1397 781 0 (spComb 0 case5MRow_781 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_782 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 782 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_782_bind : case5MRow_782 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 782 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_782_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 782 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_782_ok : checkLimbsB 32 4294967296 1009 1397 782 0 (spComb 0 case5MRow_782 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_783 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 783 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_783_bind : case5MRow_783 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 783 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_783_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 783 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_783_ok : checkLimbsB 32 4294967296 1009 1397 783 0 (spComb 0 case5MRow_783 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_784 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 784 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_784_bind : case5MRow_784 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 784 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_784_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 784 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_784_ok : checkLimbsB 32 4294967296 1009 1397 784 0 (spComb 0 case5MRow_784 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_785 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 785 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_785_bind : case5MRow_785 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 785 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_785_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 785 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_785_ok : checkLimbsB 32 4294967296 1009 1397 785 0 (spComb 0 case5MRow_785 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_786 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 786 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_786_bind : case5MRow_786 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 786 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_786_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 786 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_786_ok : checkLimbsB 32 4294967296 1009 1397 786 0 (spComb 0 case5MRow_786 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_787 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 787 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_787_bind : case5MRow_787 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 787 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_787_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 787 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_787_ok : checkLimbsB 32 4294967296 1009 1397 787 0 (spComb 0 case5MRow_787 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_788 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 788 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_788_bind : case5MRow_788 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 788 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_788_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 788 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_788_ok : checkLimbsB 32 4294967296 1009 1397 788 0 (spComb 0 case5MRow_788 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_789 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 789 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_789_bind : case5MRow_789 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 789 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_789_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 789 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_789_ok : checkLimbsB 32 4294967296 1009 1397 789 0 (spComb 0 case5MRow_789 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_790 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 790 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_790_bind : case5MRow_790 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 790 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_790_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 790 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_790_ok : checkLimbsB 32 4294967296 1009 1397 790 0 (spComb 0 case5MRow_790 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_791 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 791 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_791_bind : case5MRow_791 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 791 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_791_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 791 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_791_ok : checkLimbsB 32 4294967296 1009 1397 791 0 (spComb 0 case5MRow_791 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_792 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 792 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_792_bind : case5MRow_792 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 792 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_792_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 792 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_792_ok : checkLimbsB 32 4294967296 1009 1397 792 0 (spComb 0 case5MRow_792 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_793 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 793 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_793_bind : case5MRow_793 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 793 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_793_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 793 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_793_ok : checkLimbsB 32 4294967296 1009 1397 793 0 (spComb 0 case5MRow_793 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_794 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 794 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_794_bind : case5MRow_794 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 794 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_794_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 794 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_794_ok : checkLimbsB 32 4294967296 1009 1397 794 0 (spComb 0 case5MRow_794 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_795 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 795 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_795_bind : case5MRow_795 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 795 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_795_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 795 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_795_ok : checkLimbsB 32 4294967296 1009 1397 795 0 (spComb 0 case5MRow_795 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_796 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 796 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_796_bind : case5MRow_796 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 796 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_796_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 796 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_796_ok : checkLimbsB 32 4294967296 1009 1397 796 0 (spComb 0 case5MRow_796 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_797 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 797 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_797_bind : case5MRow_797 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 797 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_797_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 797 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_797_ok : checkLimbsB 32 4294967296 1009 1397 797 0 (spComb 0 case5MRow_797 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_798 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 798 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_798_bind : case5MRow_798 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 798 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_798_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 798 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_798_ok : checkLimbsB 32 4294967296 1009 1397 798 0 (spComb 0 case5MRow_798 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_799 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 799 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_799_bind : case5MRow_799 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 799 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_799_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 799 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_799_ok : checkLimbsB 32 4294967296 1009 1397 799 0 (spComb 0 case5MRow_799 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_800 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 800 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_800_bind : case5MRow_800 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 800 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_800_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 800 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_800_ok : checkLimbsB 32 4294967296 1009 1397 800 0 (spComb 0 case5MRow_800 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_801 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 801 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_801_bind : case5MRow_801 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 801 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_801_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 801 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_801_ok : checkLimbsB 32 4294967296 1009 1397 801 0 (spComb 0 case5MRow_801 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_802 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 802 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_802_bind : case5MRow_802 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 802 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_802_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 802 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_802_ok : checkLimbsB 32 4294967296 1009 1397 802 0 (spComb 0 case5MRow_802 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_803 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 803 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_803_bind : case5MRow_803 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 803 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_803_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 803 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_803_ok : checkLimbsB 32 4294967296 1009 1397 803 0 (spComb 0 case5MRow_803 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_804 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 804 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_804_bind : case5MRow_804 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 804 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_804_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 804 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_804_ok : checkLimbsB 32 4294967296 1009 1397 804 0 (spComb 0 case5MRow_804 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_805 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 805 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_805_bind : case5MRow_805 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 805 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_805_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 805 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_805_ok : checkLimbsB 32 4294967296 1009 1397 805 0 (spComb 0 case5MRow_805 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_806 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 806 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_806_bind : case5MRow_806 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 806 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_806_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 806 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_806_ok : checkLimbsB 32 4294967296 1009 1397 806 0 (spComb 0 case5MRow_806 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_807 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 807 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_807_bind : case5MRow_807 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 807 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_807_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 807 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_807_ok : checkLimbsB 32 4294967296 1009 1397 807 0 (spComb 0 case5MRow_807 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_808 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 808 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_808_bind : case5MRow_808 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 808 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_808_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 808 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_808_ok : checkLimbsB 32 4294967296 1009 1397 808 0 (spComb 0 case5MRow_808 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_809 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 809 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_809_bind : case5MRow_809 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 809 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_809_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 809 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_809_ok : checkLimbsB 32 4294967296 1009 1397 809 0 (spComb 0 case5MRow_809 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_810 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 810 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_810_bind : case5MRow_810 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 810 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_810_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 810 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_810_ok : checkLimbsB 32 4294967296 1009 1397 810 0 (spComb 0 case5MRow_810 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_811 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 811 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_811_bind : case5MRow_811 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 811 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_811_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 811 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_811_ok : checkLimbsB 32 4294967296 1009 1397 811 0 (spComb 0 case5MRow_811 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_812 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 812 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_812_bind : case5MRow_812 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 812 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_812_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 812 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_812_ok : checkLimbsB 32 4294967296 1009 1397 812 0 (spComb 0 case5MRow_812 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_813 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 813 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_813_bind : case5MRow_813 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 813 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_813_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 813 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_813_ok : checkLimbsB 32 4294967296 1009 1397 813 0 (spComb 0 case5MRow_813 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_814 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 814 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_814_bind : case5MRow_814 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 814 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_814_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 814 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_814_ok : checkLimbsB 32 4294967296 1009 1397 814 0 (spComb 0 case5MRow_814 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_815 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 815 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_815_bind : case5MRow_815 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 815 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_815_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 815 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_815_ok : checkLimbsB 32 4294967296 1009 1397 815 0 (spComb 0 case5MRow_815 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_816 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 816 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_816_bind : case5MRow_816 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 816 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_816_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 816 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_816_ok : checkLimbsB 32 4294967296 1009 1397 816 0 (spComb 0 case5MRow_816 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_817 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 817 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_817_bind : case5MRow_817 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 817 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_817_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 817 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_817_ok : checkLimbsB 32 4294967296 1009 1397 817 0 (spComb 0 case5MRow_817 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_818 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 818 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_818_bind : case5MRow_818 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 818 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_818_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 818 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_818_ok : checkLimbsB 32 4294967296 1009 1397 818 0 (spComb 0 case5MRow_818 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_819 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 819 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_819_bind : case5MRow_819 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 819 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_819_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 819 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_819_ok : checkLimbsB 32 4294967296 1009 1397 819 0 (spComb 0 case5MRow_819 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_820 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 820 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_820_bind : case5MRow_820 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 820 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_820_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 820 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_820_ok : checkLimbsB 32 4294967296 1009 1397 820 0 (spComb 0 case5MRow_820 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_821 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 821 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_821_bind : case5MRow_821 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 821 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_821_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 821 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_821_ok : checkLimbsB 32 4294967296 1009 1397 821 0 (spComb 0 case5MRow_821 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_822 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 822 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_822_bind : case5MRow_822 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 822 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_822_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 822 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_822_ok : checkLimbsB 32 4294967296 1009 1397 822 0 (spComb 0 case5MRow_822 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_823 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 823 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_823_bind : case5MRow_823 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 823 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_823_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 823 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_823_ok : checkLimbsB 32 4294967296 1009 1397 823 0 (spComb 0 case5MRow_823 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_824 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 824 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_824_bind : case5MRow_824 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 824 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_824_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 824 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_824_ok : checkLimbsB 32 4294967296 1009 1397 824 0 (spComb 0 case5MRow_824 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_825 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 825 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_825_bind : case5MRow_825 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 825 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_825_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 825 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_825_ok : checkLimbsB 32 4294967296 1009 1397 825 0 (spComb 0 case5MRow_825 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRows_17 : List (List ℕ) := [
  case5MRow_777, case5MRow_778, case5MRow_779, case5MRow_780, case5MRow_781, case5MRow_782, case5MRow_783, case5MRow_784,
  case5MRow_785, case5MRow_786, case5MRow_787, case5MRow_788, case5MRow_789, case5MRow_790, case5MRow_791, case5MRow_792,
  case5MRow_793, case5MRow_794, case5MRow_795, case5MRow_796, case5MRow_797, case5MRow_798, case5MRow_799, case5MRow_800,
  case5MRow_801, case5MRow_802, case5MRow_803, case5MRow_804, case5MRow_805, case5MRow_806, case5MRow_807, case5MRow_808,
  case5MRow_809, case5MRow_810, case5MRow_811, case5MRow_812, case5MRow_813, case5MRow_814, case5MRow_815, case5MRow_816,
  case5MRow_817, case5MRow_818, case5MRow_819, case5MRow_820, case5MRow_821, case5MRow_822, case5MRow_823, case5MRow_824,
  case5MRow_825
]
theorem case5MRows_17_len : case5MRows_17.length = 49 := by simp only [case5MRows_17, List.length_cons, List.length_nil]

theorem case5NBound_c17 (i : ℕ) (h1 : 777 ≤ i) (h2 : i < 826) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 801
    (Packed53.rangeSplit 789
      (Packed53.rangeSplit 783
        (Packed53.rangeSplit 780
          (Packed53.rangeSplit 778
            (Packed53.rangeOne case5NBound_777_ok)
            (Packed53.rangeSplit 779
              (Packed53.rangeOne case5NBound_778_ok)
              (Packed53.rangeOne case5NBound_779_ok)))
          (Packed53.rangeSplit 781
            (Packed53.rangeOne case5NBound_780_ok)
            (Packed53.rangeSplit 782
              (Packed53.rangeOne case5NBound_781_ok)
              (Packed53.rangeOne case5NBound_782_ok))))
        (Packed53.rangeSplit 786
          (Packed53.rangeSplit 784
            (Packed53.rangeOne case5NBound_783_ok)
            (Packed53.rangeSplit 785
              (Packed53.rangeOne case5NBound_784_ok)
              (Packed53.rangeOne case5NBound_785_ok)))
          (Packed53.rangeSplit 787
            (Packed53.rangeOne case5NBound_786_ok)
            (Packed53.rangeSplit 788
              (Packed53.rangeOne case5NBound_787_ok)
              (Packed53.rangeOne case5NBound_788_ok)))))
      (Packed53.rangeSplit 795
        (Packed53.rangeSplit 792
          (Packed53.rangeSplit 790
            (Packed53.rangeOne case5NBound_789_ok)
            (Packed53.rangeSplit 791
              (Packed53.rangeOne case5NBound_790_ok)
              (Packed53.rangeOne case5NBound_791_ok)))
          (Packed53.rangeSplit 793
            (Packed53.rangeOne case5NBound_792_ok)
            (Packed53.rangeSplit 794
              (Packed53.rangeOne case5NBound_793_ok)
              (Packed53.rangeOne case5NBound_794_ok))))
        (Packed53.rangeSplit 798
          (Packed53.rangeSplit 796
            (Packed53.rangeOne case5NBound_795_ok)
            (Packed53.rangeSplit 797
              (Packed53.rangeOne case5NBound_796_ok)
              (Packed53.rangeOne case5NBound_797_ok)))
          (Packed53.rangeSplit 799
            (Packed53.rangeOne case5NBound_798_ok)
            (Packed53.rangeSplit 800
              (Packed53.rangeOne case5NBound_799_ok)
              (Packed53.rangeOne case5NBound_800_ok))))))
    (Packed53.rangeSplit 813
      (Packed53.rangeSplit 807
        (Packed53.rangeSplit 804
          (Packed53.rangeSplit 802
            (Packed53.rangeOne case5NBound_801_ok)
            (Packed53.rangeSplit 803
              (Packed53.rangeOne case5NBound_802_ok)
              (Packed53.rangeOne case5NBound_803_ok)))
          (Packed53.rangeSplit 805
            (Packed53.rangeOne case5NBound_804_ok)
            (Packed53.rangeSplit 806
              (Packed53.rangeOne case5NBound_805_ok)
              (Packed53.rangeOne case5NBound_806_ok))))
        (Packed53.rangeSplit 810
          (Packed53.rangeSplit 808
            (Packed53.rangeOne case5NBound_807_ok)
            (Packed53.rangeSplit 809
              (Packed53.rangeOne case5NBound_808_ok)
              (Packed53.rangeOne case5NBound_809_ok)))
          (Packed53.rangeSplit 811
            (Packed53.rangeOne case5NBound_810_ok)
            (Packed53.rangeSplit 812
              (Packed53.rangeOne case5NBound_811_ok)
              (Packed53.rangeOne case5NBound_812_ok)))))
      (Packed53.rangeSplit 819
        (Packed53.rangeSplit 816
          (Packed53.rangeSplit 814
            (Packed53.rangeOne case5NBound_813_ok)
            (Packed53.rangeSplit 815
              (Packed53.rangeOne case5NBound_814_ok)
              (Packed53.rangeOne case5NBound_815_ok)))
          (Packed53.rangeSplit 817
            (Packed53.rangeOne case5NBound_816_ok)
            (Packed53.rangeSplit 818
              (Packed53.rangeOne case5NBound_817_ok)
              (Packed53.rangeOne case5NBound_818_ok))))
        (Packed53.rangeSplit 822
          (Packed53.rangeSplit 820
            (Packed53.rangeOne case5NBound_819_ok)
            (Packed53.rangeSplit 821
              (Packed53.rangeOne case5NBound_820_ok)
              (Packed53.rangeOne case5NBound_821_ok)))
          (Packed53.rangeSplit 824
            (Packed53.rangeSplit 823
              (Packed53.rangeOne case5NBound_822_ok)
              (Packed53.rangeOne case5NBound_823_ok))
            (Packed53.rangeSplit 825
              (Packed53.rangeOne case5NBound_824_ok)
              (Packed53.rangeOne case5NBound_825_ok)))))))

theorem case5MRow_bind_c17 (i : ℕ) (h1 : 777 ≤ i) (h2 : i < 826) :
    case5MRows_17.getD (i - 777) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 801
    (Packed53.rangeSplit 789
      (Packed53.rangeSplit 783
        (Packed53.rangeSplit 780
          (Packed53.rangeSplit 778
            (Packed53.rangeOne case5MRow_777_bind)
            (Packed53.rangeSplit 779
              (Packed53.rangeOne case5MRow_778_bind)
              (Packed53.rangeOne case5MRow_779_bind)))
          (Packed53.rangeSplit 781
            (Packed53.rangeOne case5MRow_780_bind)
            (Packed53.rangeSplit 782
              (Packed53.rangeOne case5MRow_781_bind)
              (Packed53.rangeOne case5MRow_782_bind))))
        (Packed53.rangeSplit 786
          (Packed53.rangeSplit 784
            (Packed53.rangeOne case5MRow_783_bind)
            (Packed53.rangeSplit 785
              (Packed53.rangeOne case5MRow_784_bind)
              (Packed53.rangeOne case5MRow_785_bind)))
          (Packed53.rangeSplit 787
            (Packed53.rangeOne case5MRow_786_bind)
            (Packed53.rangeSplit 788
              (Packed53.rangeOne case5MRow_787_bind)
              (Packed53.rangeOne case5MRow_788_bind)))))
      (Packed53.rangeSplit 795
        (Packed53.rangeSplit 792
          (Packed53.rangeSplit 790
            (Packed53.rangeOne case5MRow_789_bind)
            (Packed53.rangeSplit 791
              (Packed53.rangeOne case5MRow_790_bind)
              (Packed53.rangeOne case5MRow_791_bind)))
          (Packed53.rangeSplit 793
            (Packed53.rangeOne case5MRow_792_bind)
            (Packed53.rangeSplit 794
              (Packed53.rangeOne case5MRow_793_bind)
              (Packed53.rangeOne case5MRow_794_bind))))
        (Packed53.rangeSplit 798
          (Packed53.rangeSplit 796
            (Packed53.rangeOne case5MRow_795_bind)
            (Packed53.rangeSplit 797
              (Packed53.rangeOne case5MRow_796_bind)
              (Packed53.rangeOne case5MRow_797_bind)))
          (Packed53.rangeSplit 799
            (Packed53.rangeOne case5MRow_798_bind)
            (Packed53.rangeSplit 800
              (Packed53.rangeOne case5MRow_799_bind)
              (Packed53.rangeOne case5MRow_800_bind))))))
    (Packed53.rangeSplit 813
      (Packed53.rangeSplit 807
        (Packed53.rangeSplit 804
          (Packed53.rangeSplit 802
            (Packed53.rangeOne case5MRow_801_bind)
            (Packed53.rangeSplit 803
              (Packed53.rangeOne case5MRow_802_bind)
              (Packed53.rangeOne case5MRow_803_bind)))
          (Packed53.rangeSplit 805
            (Packed53.rangeOne case5MRow_804_bind)
            (Packed53.rangeSplit 806
              (Packed53.rangeOne case5MRow_805_bind)
              (Packed53.rangeOne case5MRow_806_bind))))
        (Packed53.rangeSplit 810
          (Packed53.rangeSplit 808
            (Packed53.rangeOne case5MRow_807_bind)
            (Packed53.rangeSplit 809
              (Packed53.rangeOne case5MRow_808_bind)
              (Packed53.rangeOne case5MRow_809_bind)))
          (Packed53.rangeSplit 811
            (Packed53.rangeOne case5MRow_810_bind)
            (Packed53.rangeSplit 812
              (Packed53.rangeOne case5MRow_811_bind)
              (Packed53.rangeOne case5MRow_812_bind)))))
      (Packed53.rangeSplit 819
        (Packed53.rangeSplit 816
          (Packed53.rangeSplit 814
            (Packed53.rangeOne case5MRow_813_bind)
            (Packed53.rangeSplit 815
              (Packed53.rangeOne case5MRow_814_bind)
              (Packed53.rangeOne case5MRow_815_bind)))
          (Packed53.rangeSplit 817
            (Packed53.rangeOne case5MRow_816_bind)
            (Packed53.rangeSplit 818
              (Packed53.rangeOne case5MRow_817_bind)
              (Packed53.rangeOne case5MRow_818_bind))))
        (Packed53.rangeSplit 822
          (Packed53.rangeSplit 820
            (Packed53.rangeOne case5MRow_819_bind)
            (Packed53.rangeSplit 821
              (Packed53.rangeOne case5MRow_820_bind)
              (Packed53.rangeOne case5MRow_821_bind)))
          (Packed53.rangeSplit 824
            (Packed53.rangeSplit 823
              (Packed53.rangeOne case5MRow_822_bind)
              (Packed53.rangeOne case5MRow_823_bind))
            (Packed53.rangeSplit 825
              (Packed53.rangeOne case5MRow_824_bind)
              (Packed53.rangeOne case5MRow_825_bind)))))))

theorem case5Row_ok_c17 (i : ℕ) (h1 : 777 ≤ i) (h2 : i < 826) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MRows_17.getD (i - 777) []) case5NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 801
    (Packed53.rangeSplit 789
      (Packed53.rangeSplit 783
        (Packed53.rangeSplit 780
          (Packed53.rangeSplit 778
            (Packed53.rangeOne case5Row_777_ok)
            (Packed53.rangeSplit 779
              (Packed53.rangeOne case5Row_778_ok)
              (Packed53.rangeOne case5Row_779_ok)))
          (Packed53.rangeSplit 781
            (Packed53.rangeOne case5Row_780_ok)
            (Packed53.rangeSplit 782
              (Packed53.rangeOne case5Row_781_ok)
              (Packed53.rangeOne case5Row_782_ok))))
        (Packed53.rangeSplit 786
          (Packed53.rangeSplit 784
            (Packed53.rangeOne case5Row_783_ok)
            (Packed53.rangeSplit 785
              (Packed53.rangeOne case5Row_784_ok)
              (Packed53.rangeOne case5Row_785_ok)))
          (Packed53.rangeSplit 787
            (Packed53.rangeOne case5Row_786_ok)
            (Packed53.rangeSplit 788
              (Packed53.rangeOne case5Row_787_ok)
              (Packed53.rangeOne case5Row_788_ok)))))
      (Packed53.rangeSplit 795
        (Packed53.rangeSplit 792
          (Packed53.rangeSplit 790
            (Packed53.rangeOne case5Row_789_ok)
            (Packed53.rangeSplit 791
              (Packed53.rangeOne case5Row_790_ok)
              (Packed53.rangeOne case5Row_791_ok)))
          (Packed53.rangeSplit 793
            (Packed53.rangeOne case5Row_792_ok)
            (Packed53.rangeSplit 794
              (Packed53.rangeOne case5Row_793_ok)
              (Packed53.rangeOne case5Row_794_ok))))
        (Packed53.rangeSplit 798
          (Packed53.rangeSplit 796
            (Packed53.rangeOne case5Row_795_ok)
            (Packed53.rangeSplit 797
              (Packed53.rangeOne case5Row_796_ok)
              (Packed53.rangeOne case5Row_797_ok)))
          (Packed53.rangeSplit 799
            (Packed53.rangeOne case5Row_798_ok)
            (Packed53.rangeSplit 800
              (Packed53.rangeOne case5Row_799_ok)
              (Packed53.rangeOne case5Row_800_ok))))))
    (Packed53.rangeSplit 813
      (Packed53.rangeSplit 807
        (Packed53.rangeSplit 804
          (Packed53.rangeSplit 802
            (Packed53.rangeOne case5Row_801_ok)
            (Packed53.rangeSplit 803
              (Packed53.rangeOne case5Row_802_ok)
              (Packed53.rangeOne case5Row_803_ok)))
          (Packed53.rangeSplit 805
            (Packed53.rangeOne case5Row_804_ok)
            (Packed53.rangeSplit 806
              (Packed53.rangeOne case5Row_805_ok)
              (Packed53.rangeOne case5Row_806_ok))))
        (Packed53.rangeSplit 810
          (Packed53.rangeSplit 808
            (Packed53.rangeOne case5Row_807_ok)
            (Packed53.rangeSplit 809
              (Packed53.rangeOne case5Row_808_ok)
              (Packed53.rangeOne case5Row_809_ok)))
          (Packed53.rangeSplit 811
            (Packed53.rangeOne case5Row_810_ok)
            (Packed53.rangeSplit 812
              (Packed53.rangeOne case5Row_811_ok)
              (Packed53.rangeOne case5Row_812_ok)))))
      (Packed53.rangeSplit 819
        (Packed53.rangeSplit 816
          (Packed53.rangeSplit 814
            (Packed53.rangeOne case5Row_813_ok)
            (Packed53.rangeSplit 815
              (Packed53.rangeOne case5Row_814_ok)
              (Packed53.rangeOne case5Row_815_ok)))
          (Packed53.rangeSplit 817
            (Packed53.rangeOne case5Row_816_ok)
            (Packed53.rangeSplit 818
              (Packed53.rangeOne case5Row_817_ok)
              (Packed53.rangeOne case5Row_818_ok))))
        (Packed53.rangeSplit 822
          (Packed53.rangeSplit 820
            (Packed53.rangeOne case5Row_819_ok)
            (Packed53.rangeSplit 821
              (Packed53.rangeOne case5Row_820_ok)
              (Packed53.rangeOne case5Row_821_ok)))
          (Packed53.rangeSplit 824
            (Packed53.rangeSplit 823
              (Packed53.rangeOne case5Row_822_ok)
              (Packed53.rangeOne case5Row_823_ok))
            (Packed53.rangeSplit 825
              (Packed53.rangeOne case5Row_824_ok)
              (Packed53.rangeOne case5Row_825_ok)))))))

end Conjectures.Erdos.P931
