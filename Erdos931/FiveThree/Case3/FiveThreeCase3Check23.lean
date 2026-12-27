module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_783 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 783 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_783_bind : case3MRow_783 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 783 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_783_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 783 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_783_ok : checkLimbsB 32 4294967296 1009 1649 783 0 (spComb 0 case3MRow_783 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_784 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 784 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_784_bind : case3MRow_784 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 784 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_784_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 784 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_784_ok : checkLimbsB 32 4294967296 1009 1649 784 0 (spComb 0 case3MRow_784 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_785 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 785 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_785_bind : case3MRow_785 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 785 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_785_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 785 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_785_ok : checkLimbsB 32 4294967296 1009 1649 785 0 (spComb 0 case3MRow_785 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_786 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 786 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_786_bind : case3MRow_786 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 786 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_786_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 786 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_786_ok : checkLimbsB 32 4294967296 1009 1649 786 0 (spComb 0 case3MRow_786 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_787 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 787 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_787_bind : case3MRow_787 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 787 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_787_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 787 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_787_ok : checkLimbsB 32 4294967296 1009 1649 787 0 (spComb 0 case3MRow_787 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_788 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 788 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_788_bind : case3MRow_788 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 788 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_788_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 788 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_788_ok : checkLimbsB 32 4294967296 1009 1649 788 0 (spComb 0 case3MRow_788 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_789 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 789 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_789_bind : case3MRow_789 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 789 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_789_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 789 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_789_ok : checkLimbsB 32 4294967296 1009 1649 789 0 (spComb 0 case3MRow_789 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_790 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 790 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_790_bind : case3MRow_790 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 790 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_790_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 790 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_790_ok : checkLimbsB 32 4294967296 1009 1649 790 0 (spComb 0 case3MRow_790 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_791 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 791 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_791_bind : case3MRow_791 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 791 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_791_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 791 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_791_ok : checkLimbsB 32 4294967296 1009 1649 791 0 (spComb 0 case3MRow_791 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_792 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 792 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_792_bind : case3MRow_792 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 792 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_792_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 792 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_792_ok : checkLimbsB 32 4294967296 1009 1649 792 0 (spComb 0 case3MRow_792 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_793 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 793 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_793_bind : case3MRow_793 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 793 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_793_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 793 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_793_ok : checkLimbsB 32 4294967296 1009 1649 793 0 (spComb 0 case3MRow_793 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_794 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 794 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_794_bind : case3MRow_794 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 794 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_794_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 794 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_794_ok : checkLimbsB 32 4294967296 1009 1649 794 0 (spComb 0 case3MRow_794 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_795 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 795 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_795_bind : case3MRow_795 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 795 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_795_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 795 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_795_ok : checkLimbsB 32 4294967296 1009 1649 795 0 (spComb 0 case3MRow_795 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_796 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 796 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_796_bind : case3MRow_796 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 796 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_796_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 796 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_796_ok : checkLimbsB 32 4294967296 1009 1649 796 0 (spComb 0 case3MRow_796 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_797 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 797 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_797_bind : case3MRow_797 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 797 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_797_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 797 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_797_ok : checkLimbsB 32 4294967296 1009 1649 797 0 (spComb 0 case3MRow_797 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_798 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 798 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_798_bind : case3MRow_798 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 798 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_798_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 798 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_798_ok : checkLimbsB 32 4294967296 1009 1649 798 0 (spComb 0 case3MRow_798 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_799 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 799 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_799_bind : case3MRow_799 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 799 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_799_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 799 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_799_ok : checkLimbsB 32 4294967296 1009 1649 799 0 (spComb 0 case3MRow_799 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_800 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 800 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_800_bind : case3MRow_800 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 800 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_800_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 800 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_800_ok : checkLimbsB 32 4294967296 1009 1649 800 0 (spComb 0 case3MRow_800 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_801 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 801 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_801_bind : case3MRow_801 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 801 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_801_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 801 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_801_ok : checkLimbsB 32 4294967296 1009 1649 801 0 (spComb 0 case3MRow_801 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_802 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 802 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_802_bind : case3MRow_802 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 802 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_802_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 802 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_802_ok : checkLimbsB 32 4294967296 1009 1649 802 0 (spComb 0 case3MRow_802 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_803 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 803 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_803_bind : case3MRow_803 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 803 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_803_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 803 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_803_ok : checkLimbsB 32 4294967296 1009 1649 803 0 (spComb 0 case3MRow_803 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_804 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 804 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_804_bind : case3MRow_804 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 804 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_804_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 804 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_804_ok : checkLimbsB 32 4294967296 1009 1649 804 0 (spComb 0 case3MRow_804 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_805 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 805 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_805_bind : case3MRow_805 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 805 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_805_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 805 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_805_ok : checkLimbsB 32 4294967296 1009 1649 805 0 (spComb 0 case3MRow_805 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_806 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 806 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_806_bind : case3MRow_806 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 806 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_806_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 806 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_806_ok : checkLimbsB 32 4294967296 1009 1649 806 0 (spComb 0 case3MRow_806 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_807 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 807 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_807_bind : case3MRow_807 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 807 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_807_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 807 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_807_ok : checkLimbsB 32 4294967296 1009 1649 807 0 (spComb 0 case3MRow_807 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_808 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 808 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_808_bind : case3MRow_808 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 808 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_808_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 808 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_808_ok : checkLimbsB 32 4294967296 1009 1649 808 0 (spComb 0 case3MRow_808 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_809 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 809 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_809_bind : case3MRow_809 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 809 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_809_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 809 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_809_ok : checkLimbsB 32 4294967296 1009 1649 809 0 (spComb 0 case3MRow_809 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_810 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 810 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_810_bind : case3MRow_810 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 810 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_810_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 810 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_810_ok : checkLimbsB 32 4294967296 1009 1649 810 0 (spComb 0 case3MRow_810 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_811 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 811 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_811_bind : case3MRow_811 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 811 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_811_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 811 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_811_ok : checkLimbsB 32 4294967296 1009 1649 811 0 (spComb 0 case3MRow_811 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_812 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 812 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_812_bind : case3MRow_812 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 812 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_812_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 812 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_812_ok : checkLimbsB 32 4294967296 1009 1649 812 0 (spComb 0 case3MRow_812 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_813 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 813 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_813_bind : case3MRow_813 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 813 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_813_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 813 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_813_ok : checkLimbsB 32 4294967296 1009 1649 813 0 (spComb 0 case3MRow_813 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_814 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 814 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_814_bind : case3MRow_814 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 814 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_814_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 814 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_814_ok : checkLimbsB 32 4294967296 1009 1649 814 0 (spComb 0 case3MRow_814 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_815 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 815 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_815_bind : case3MRow_815 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 815 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_815_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 815 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_815_ok : checkLimbsB 32 4294967296 1009 1649 815 0 (spComb 0 case3MRow_815 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_816 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 816 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_816_bind : case3MRow_816 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 816 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_816_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 816 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_816_ok : checkLimbsB 32 4294967296 1009 1649 816 0 (spComb 0 case3MRow_816 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_23 : List (List ℕ) := [
  case3MRow_783, case3MRow_784, case3MRow_785, case3MRow_786, case3MRow_787, case3MRow_788, case3MRow_789, case3MRow_790,
  case3MRow_791, case3MRow_792, case3MRow_793, case3MRow_794, case3MRow_795, case3MRow_796, case3MRow_797, case3MRow_798,
  case3MRow_799, case3MRow_800, case3MRow_801, case3MRow_802, case3MRow_803, case3MRow_804, case3MRow_805, case3MRow_806,
  case3MRow_807, case3MRow_808, case3MRow_809, case3MRow_810, case3MRow_811, case3MRow_812, case3MRow_813, case3MRow_814,
  case3MRow_815, case3MRow_816
]
theorem case3MRows_23_len : case3MRows_23.length = 34 := by simp only [case3MRows_23, List.length_cons, List.length_nil]

theorem case3NBound_c23 (i : ℕ) (h1 : 783 ≤ i) (h2 : i < 817) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 800
    (Packed53.rangeSplit 791
      (Packed53.rangeSplit 787
        (Packed53.rangeSplit 785
          (Packed53.rangeSplit 784
            (Packed53.rangeOne case3NBound_783_ok)
            (Packed53.rangeOne case3NBound_784_ok))
          (Packed53.rangeSplit 786
            (Packed53.rangeOne case3NBound_785_ok)
            (Packed53.rangeOne case3NBound_786_ok)))
        (Packed53.rangeSplit 789
          (Packed53.rangeSplit 788
            (Packed53.rangeOne case3NBound_787_ok)
            (Packed53.rangeOne case3NBound_788_ok))
          (Packed53.rangeSplit 790
            (Packed53.rangeOne case3NBound_789_ok)
            (Packed53.rangeOne case3NBound_790_ok))))
      (Packed53.rangeSplit 795
        (Packed53.rangeSplit 793
          (Packed53.rangeSplit 792
            (Packed53.rangeOne case3NBound_791_ok)
            (Packed53.rangeOne case3NBound_792_ok))
          (Packed53.rangeSplit 794
            (Packed53.rangeOne case3NBound_793_ok)
            (Packed53.rangeOne case3NBound_794_ok)))
        (Packed53.rangeSplit 797
          (Packed53.rangeSplit 796
            (Packed53.rangeOne case3NBound_795_ok)
            (Packed53.rangeOne case3NBound_796_ok))
          (Packed53.rangeSplit 798
            (Packed53.rangeOne case3NBound_797_ok)
            (Packed53.rangeSplit 799
              (Packed53.rangeOne case3NBound_798_ok)
              (Packed53.rangeOne case3NBound_799_ok))))))
    (Packed53.rangeSplit 808
      (Packed53.rangeSplit 804
        (Packed53.rangeSplit 802
          (Packed53.rangeSplit 801
            (Packed53.rangeOne case3NBound_800_ok)
            (Packed53.rangeOne case3NBound_801_ok))
          (Packed53.rangeSplit 803
            (Packed53.rangeOne case3NBound_802_ok)
            (Packed53.rangeOne case3NBound_803_ok)))
        (Packed53.rangeSplit 806
          (Packed53.rangeSplit 805
            (Packed53.rangeOne case3NBound_804_ok)
            (Packed53.rangeOne case3NBound_805_ok))
          (Packed53.rangeSplit 807
            (Packed53.rangeOne case3NBound_806_ok)
            (Packed53.rangeOne case3NBound_807_ok))))
      (Packed53.rangeSplit 812
        (Packed53.rangeSplit 810
          (Packed53.rangeSplit 809
            (Packed53.rangeOne case3NBound_808_ok)
            (Packed53.rangeOne case3NBound_809_ok))
          (Packed53.rangeSplit 811
            (Packed53.rangeOne case3NBound_810_ok)
            (Packed53.rangeOne case3NBound_811_ok)))
        (Packed53.rangeSplit 814
          (Packed53.rangeSplit 813
            (Packed53.rangeOne case3NBound_812_ok)
            (Packed53.rangeOne case3NBound_813_ok))
          (Packed53.rangeSplit 815
            (Packed53.rangeOne case3NBound_814_ok)
            (Packed53.rangeSplit 816
              (Packed53.rangeOne case3NBound_815_ok)
              (Packed53.rangeOne case3NBound_816_ok)))))))

theorem case3MRow_bind_c23 (i : ℕ) (h1 : 783 ≤ i) (h2 : i < 817) :
    case3MRows_23.getD (i - 783) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 800
    (Packed53.rangeSplit 791
      (Packed53.rangeSplit 787
        (Packed53.rangeSplit 785
          (Packed53.rangeSplit 784
            (Packed53.rangeOne case3MRow_783_bind)
            (Packed53.rangeOne case3MRow_784_bind))
          (Packed53.rangeSplit 786
            (Packed53.rangeOne case3MRow_785_bind)
            (Packed53.rangeOne case3MRow_786_bind)))
        (Packed53.rangeSplit 789
          (Packed53.rangeSplit 788
            (Packed53.rangeOne case3MRow_787_bind)
            (Packed53.rangeOne case3MRow_788_bind))
          (Packed53.rangeSplit 790
            (Packed53.rangeOne case3MRow_789_bind)
            (Packed53.rangeOne case3MRow_790_bind))))
      (Packed53.rangeSplit 795
        (Packed53.rangeSplit 793
          (Packed53.rangeSplit 792
            (Packed53.rangeOne case3MRow_791_bind)
            (Packed53.rangeOne case3MRow_792_bind))
          (Packed53.rangeSplit 794
            (Packed53.rangeOne case3MRow_793_bind)
            (Packed53.rangeOne case3MRow_794_bind)))
        (Packed53.rangeSplit 797
          (Packed53.rangeSplit 796
            (Packed53.rangeOne case3MRow_795_bind)
            (Packed53.rangeOne case3MRow_796_bind))
          (Packed53.rangeSplit 798
            (Packed53.rangeOne case3MRow_797_bind)
            (Packed53.rangeSplit 799
              (Packed53.rangeOne case3MRow_798_bind)
              (Packed53.rangeOne case3MRow_799_bind))))))
    (Packed53.rangeSplit 808
      (Packed53.rangeSplit 804
        (Packed53.rangeSplit 802
          (Packed53.rangeSplit 801
            (Packed53.rangeOne case3MRow_800_bind)
            (Packed53.rangeOne case3MRow_801_bind))
          (Packed53.rangeSplit 803
            (Packed53.rangeOne case3MRow_802_bind)
            (Packed53.rangeOne case3MRow_803_bind)))
        (Packed53.rangeSplit 806
          (Packed53.rangeSplit 805
            (Packed53.rangeOne case3MRow_804_bind)
            (Packed53.rangeOne case3MRow_805_bind))
          (Packed53.rangeSplit 807
            (Packed53.rangeOne case3MRow_806_bind)
            (Packed53.rangeOne case3MRow_807_bind))))
      (Packed53.rangeSplit 812
        (Packed53.rangeSplit 810
          (Packed53.rangeSplit 809
            (Packed53.rangeOne case3MRow_808_bind)
            (Packed53.rangeOne case3MRow_809_bind))
          (Packed53.rangeSplit 811
            (Packed53.rangeOne case3MRow_810_bind)
            (Packed53.rangeOne case3MRow_811_bind)))
        (Packed53.rangeSplit 814
          (Packed53.rangeSplit 813
            (Packed53.rangeOne case3MRow_812_bind)
            (Packed53.rangeOne case3MRow_813_bind))
          (Packed53.rangeSplit 815
            (Packed53.rangeOne case3MRow_814_bind)
            (Packed53.rangeSplit 816
              (Packed53.rangeOne case3MRow_815_bind)
              (Packed53.rangeOne case3MRow_816_bind)))))))

theorem case3Row_ok_c23 (i : ℕ) (h1 : 783 ≤ i) (h2 : i < 817) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_23.getD (i - 783) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 800
    (Packed53.rangeSplit 791
      (Packed53.rangeSplit 787
        (Packed53.rangeSplit 785
          (Packed53.rangeSplit 784
            (Packed53.rangeOne case3Row_783_ok)
            (Packed53.rangeOne case3Row_784_ok))
          (Packed53.rangeSplit 786
            (Packed53.rangeOne case3Row_785_ok)
            (Packed53.rangeOne case3Row_786_ok)))
        (Packed53.rangeSplit 789
          (Packed53.rangeSplit 788
            (Packed53.rangeOne case3Row_787_ok)
            (Packed53.rangeOne case3Row_788_ok))
          (Packed53.rangeSplit 790
            (Packed53.rangeOne case3Row_789_ok)
            (Packed53.rangeOne case3Row_790_ok))))
      (Packed53.rangeSplit 795
        (Packed53.rangeSplit 793
          (Packed53.rangeSplit 792
            (Packed53.rangeOne case3Row_791_ok)
            (Packed53.rangeOne case3Row_792_ok))
          (Packed53.rangeSplit 794
            (Packed53.rangeOne case3Row_793_ok)
            (Packed53.rangeOne case3Row_794_ok)))
        (Packed53.rangeSplit 797
          (Packed53.rangeSplit 796
            (Packed53.rangeOne case3Row_795_ok)
            (Packed53.rangeOne case3Row_796_ok))
          (Packed53.rangeSplit 798
            (Packed53.rangeOne case3Row_797_ok)
            (Packed53.rangeSplit 799
              (Packed53.rangeOne case3Row_798_ok)
              (Packed53.rangeOne case3Row_799_ok))))))
    (Packed53.rangeSplit 808
      (Packed53.rangeSplit 804
        (Packed53.rangeSplit 802
          (Packed53.rangeSplit 801
            (Packed53.rangeOne case3Row_800_ok)
            (Packed53.rangeOne case3Row_801_ok))
          (Packed53.rangeSplit 803
            (Packed53.rangeOne case3Row_802_ok)
            (Packed53.rangeOne case3Row_803_ok)))
        (Packed53.rangeSplit 806
          (Packed53.rangeSplit 805
            (Packed53.rangeOne case3Row_804_ok)
            (Packed53.rangeOne case3Row_805_ok))
          (Packed53.rangeSplit 807
            (Packed53.rangeOne case3Row_806_ok)
            (Packed53.rangeOne case3Row_807_ok))))
      (Packed53.rangeSplit 812
        (Packed53.rangeSplit 810
          (Packed53.rangeSplit 809
            (Packed53.rangeOne case3Row_808_ok)
            (Packed53.rangeOne case3Row_809_ok))
          (Packed53.rangeSplit 811
            (Packed53.rangeOne case3Row_810_ok)
            (Packed53.rangeOne case3Row_811_ok)))
        (Packed53.rangeSplit 814
          (Packed53.rangeSplit 813
            (Packed53.rangeOne case3Row_812_ok)
            (Packed53.rangeOne case3Row_813_ok))
          (Packed53.rangeSplit 815
            (Packed53.rangeOne case3Row_814_ok)
            (Packed53.rangeSplit 816
              (Packed53.rangeOne case3Row_815_ok)
              (Packed53.rangeOne case3Row_816_ok)))))))

end Conjectures.Erdos.P931
