module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_798 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 798 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_798_bind : case6MRow_798 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 798 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_798_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 798 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_798_ok : checkLimbsB 32 4294967296 1009 1601 798 0 (spComb 0 case6MRow_798 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_799 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 799 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_799_bind : case6MRow_799 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 799 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_799_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 799 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_799_ok : checkLimbsB 32 4294967296 1009 1601 799 0 (spComb 0 case6MRow_799 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_800 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 800 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_800_bind : case6MRow_800 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 800 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_800_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 800 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_800_ok : checkLimbsB 32 4294967296 1009 1601 800 0 (spComb 0 case6MRow_800 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_801 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 801 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_801_bind : case6MRow_801 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 801 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_801_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 801 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_801_ok : checkLimbsB 32 4294967296 1009 1601 801 0 (spComb 0 case6MRow_801 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_802 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 802 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_802_bind : case6MRow_802 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 802 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_802_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 802 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_802_ok : checkLimbsB 32 4294967296 1009 1601 802 0 (spComb 0 case6MRow_802 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_803 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 803 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_803_bind : case6MRow_803 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 803 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_803_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 803 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_803_ok : checkLimbsB 32 4294967296 1009 1601 803 0 (spComb 0 case6MRow_803 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_804 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 804 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_804_bind : case6MRow_804 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 804 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_804_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 804 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_804_ok : checkLimbsB 32 4294967296 1009 1601 804 0 (spComb 0 case6MRow_804 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_805 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 805 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_805_bind : case6MRow_805 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 805 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_805_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 805 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_805_ok : checkLimbsB 32 4294967296 1009 1601 805 0 (spComb 0 case6MRow_805 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_806 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 806 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_806_bind : case6MRow_806 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 806 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_806_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 806 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_806_ok : checkLimbsB 32 4294967296 1009 1601 806 0 (spComb 0 case6MRow_806 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_807 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 807 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_807_bind : case6MRow_807 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 807 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_807_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 807 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_807_ok : checkLimbsB 32 4294967296 1009 1601 807 0 (spComb 0 case6MRow_807 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_808 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 808 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_808_bind : case6MRow_808 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 808 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_808_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 808 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_808_ok : checkLimbsB 32 4294967296 1009 1601 808 0 (spComb 0 case6MRow_808 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_809 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 809 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_809_bind : case6MRow_809 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 809 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_809_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 809 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_809_ok : checkLimbsB 32 4294967296 1009 1601 809 0 (spComb 0 case6MRow_809 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_810 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 810 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_810_bind : case6MRow_810 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 810 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_810_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 810 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_810_ok : checkLimbsB 32 4294967296 1009 1601 810 0 (spComb 0 case6MRow_810 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_811 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 811 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_811_bind : case6MRow_811 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 811 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_811_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 811 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_811_ok : checkLimbsB 32 4294967296 1009 1601 811 0 (spComb 0 case6MRow_811 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_812 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 812 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_812_bind : case6MRow_812 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 812 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_812_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 812 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_812_ok : checkLimbsB 32 4294967296 1009 1601 812 0 (spComb 0 case6MRow_812 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_813 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 813 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_813_bind : case6MRow_813 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 813 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_813_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 813 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_813_ok : checkLimbsB 32 4294967296 1009 1601 813 0 (spComb 0 case6MRow_813 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_814 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 814 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_814_bind : case6MRow_814 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 814 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_814_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 814 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_814_ok : checkLimbsB 32 4294967296 1009 1601 814 0 (spComb 0 case6MRow_814 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_815 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 815 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_815_bind : case6MRow_815 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 815 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_815_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 815 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_815_ok : checkLimbsB 32 4294967296 1009 1601 815 0 (spComb 0 case6MRow_815 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_816 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 816 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_816_bind : case6MRow_816 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 816 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_816_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 816 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_816_ok : checkLimbsB 32 4294967296 1009 1601 816 0 (spComb 0 case6MRow_816 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_817 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 817 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_817_bind : case6MRow_817 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 817 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_817_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 817 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_817_ok : checkLimbsB 32 4294967296 1009 1601 817 0 (spComb 0 case6MRow_817 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_818 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 818 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_818_bind : case6MRow_818 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 818 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_818_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 818 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_818_ok : checkLimbsB 32 4294967296 1009 1601 818 0 (spComb 0 case6MRow_818 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_819 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 819 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_819_bind : case6MRow_819 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 819 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_819_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 819 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_819_ok : checkLimbsB 32 4294967296 1009 1601 819 0 (spComb 0 case6MRow_819 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_820 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 820 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_820_bind : case6MRow_820 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 820 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_820_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 820 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_820_ok : checkLimbsB 32 4294967296 1009 1601 820 0 (spComb 0 case6MRow_820 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_821 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 821 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_821_bind : case6MRow_821 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 821 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_821_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 821 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_821_ok : checkLimbsB 32 4294967296 1009 1601 821 0 (spComb 0 case6MRow_821 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_822 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 822 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_822_bind : case6MRow_822 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 822 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_822_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 822 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_822_ok : checkLimbsB 32 4294967296 1009 1601 822 0 (spComb 0 case6MRow_822 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_823 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 823 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_823_bind : case6MRow_823 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 823 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_823_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 823 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_823_ok : checkLimbsB 32 4294967296 1009 1601 823 0 (spComb 0 case6MRow_823 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_824 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 824 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_824_bind : case6MRow_824 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 824 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_824_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 824 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_824_ok : checkLimbsB 32 4294967296 1009 1601 824 0 (spComb 0 case6MRow_824 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_825 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 825 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_825_bind : case6MRow_825 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 825 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_825_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 825 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_825_ok : checkLimbsB 32 4294967296 1009 1601 825 0 (spComb 0 case6MRow_825 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_826 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 826 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_826_bind : case6MRow_826 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 826 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_826_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 826 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_826_ok : checkLimbsB 32 4294967296 1009 1601 826 0 (spComb 0 case6MRow_826 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_827 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 827 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_827_bind : case6MRow_827 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 827 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_827_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 827 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_827_ok : checkLimbsB 32 4294967296 1009 1601 827 0 (spComb 0 case6MRow_827 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_828 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 828 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_828_bind : case6MRow_828 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 828 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_828_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 828 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_828_ok : checkLimbsB 32 4294967296 1009 1601 828 0 (spComb 0 case6MRow_828 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_829 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 829 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_829_bind : case6MRow_829 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 829 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_829_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 829 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_829_ok : checkLimbsB 32 4294967296 1009 1601 829 0 (spComb 0 case6MRow_829 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_830 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 830 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_830_bind : case6MRow_830 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 830 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_830_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 830 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_830_ok : checkLimbsB 32 4294967296 1009 1601 830 0 (spComb 0 case6MRow_830 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_22 : List (List ℕ) := [
  case6MRow_798, case6MRow_799, case6MRow_800, case6MRow_801, case6MRow_802, case6MRow_803, case6MRow_804, case6MRow_805,
  case6MRow_806, case6MRow_807, case6MRow_808, case6MRow_809, case6MRow_810, case6MRow_811, case6MRow_812, case6MRow_813,
  case6MRow_814, case6MRow_815, case6MRow_816, case6MRow_817, case6MRow_818, case6MRow_819, case6MRow_820, case6MRow_821,
  case6MRow_822, case6MRow_823, case6MRow_824, case6MRow_825, case6MRow_826, case6MRow_827, case6MRow_828, case6MRow_829,
  case6MRow_830
]
theorem case6MRows_22_len : case6MRows_22.length = 33 := by simp only [case6MRows_22, List.length_cons, List.length_nil]

theorem case6NBound_c22 (i : ℕ) (h1 : 798 ≤ i) (h2 : i < 831) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 814
    (Packed53.rangeSplit 806
      (Packed53.rangeSplit 802
        (Packed53.rangeSplit 800
          (Packed53.rangeSplit 799
            (Packed53.rangeOne case6NBound_798_ok)
            (Packed53.rangeOne case6NBound_799_ok))
          (Packed53.rangeSplit 801
            (Packed53.rangeOne case6NBound_800_ok)
            (Packed53.rangeOne case6NBound_801_ok)))
        (Packed53.rangeSplit 804
          (Packed53.rangeSplit 803
            (Packed53.rangeOne case6NBound_802_ok)
            (Packed53.rangeOne case6NBound_803_ok))
          (Packed53.rangeSplit 805
            (Packed53.rangeOne case6NBound_804_ok)
            (Packed53.rangeOne case6NBound_805_ok))))
      (Packed53.rangeSplit 810
        (Packed53.rangeSplit 808
          (Packed53.rangeSplit 807
            (Packed53.rangeOne case6NBound_806_ok)
            (Packed53.rangeOne case6NBound_807_ok))
          (Packed53.rangeSplit 809
            (Packed53.rangeOne case6NBound_808_ok)
            (Packed53.rangeOne case6NBound_809_ok)))
        (Packed53.rangeSplit 812
          (Packed53.rangeSplit 811
            (Packed53.rangeOne case6NBound_810_ok)
            (Packed53.rangeOne case6NBound_811_ok))
          (Packed53.rangeSplit 813
            (Packed53.rangeOne case6NBound_812_ok)
            (Packed53.rangeOne case6NBound_813_ok)))))
    (Packed53.rangeSplit 822
      (Packed53.rangeSplit 818
        (Packed53.rangeSplit 816
          (Packed53.rangeSplit 815
            (Packed53.rangeOne case6NBound_814_ok)
            (Packed53.rangeOne case6NBound_815_ok))
          (Packed53.rangeSplit 817
            (Packed53.rangeOne case6NBound_816_ok)
            (Packed53.rangeOne case6NBound_817_ok)))
        (Packed53.rangeSplit 820
          (Packed53.rangeSplit 819
            (Packed53.rangeOne case6NBound_818_ok)
            (Packed53.rangeOne case6NBound_819_ok))
          (Packed53.rangeSplit 821
            (Packed53.rangeOne case6NBound_820_ok)
            (Packed53.rangeOne case6NBound_821_ok))))
      (Packed53.rangeSplit 826
        (Packed53.rangeSplit 824
          (Packed53.rangeSplit 823
            (Packed53.rangeOne case6NBound_822_ok)
            (Packed53.rangeOne case6NBound_823_ok))
          (Packed53.rangeSplit 825
            (Packed53.rangeOne case6NBound_824_ok)
            (Packed53.rangeOne case6NBound_825_ok)))
        (Packed53.rangeSplit 828
          (Packed53.rangeSplit 827
            (Packed53.rangeOne case6NBound_826_ok)
            (Packed53.rangeOne case6NBound_827_ok))
          (Packed53.rangeSplit 829
            (Packed53.rangeOne case6NBound_828_ok)
            (Packed53.rangeSplit 830
              (Packed53.rangeOne case6NBound_829_ok)
              (Packed53.rangeOne case6NBound_830_ok)))))))

theorem case6MRow_bind_c22 (i : ℕ) (h1 : 798 ≤ i) (h2 : i < 831) :
    case6MRows_22.getD (i - 798) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 814
    (Packed53.rangeSplit 806
      (Packed53.rangeSplit 802
        (Packed53.rangeSplit 800
          (Packed53.rangeSplit 799
            (Packed53.rangeOne case6MRow_798_bind)
            (Packed53.rangeOne case6MRow_799_bind))
          (Packed53.rangeSplit 801
            (Packed53.rangeOne case6MRow_800_bind)
            (Packed53.rangeOne case6MRow_801_bind)))
        (Packed53.rangeSplit 804
          (Packed53.rangeSplit 803
            (Packed53.rangeOne case6MRow_802_bind)
            (Packed53.rangeOne case6MRow_803_bind))
          (Packed53.rangeSplit 805
            (Packed53.rangeOne case6MRow_804_bind)
            (Packed53.rangeOne case6MRow_805_bind))))
      (Packed53.rangeSplit 810
        (Packed53.rangeSplit 808
          (Packed53.rangeSplit 807
            (Packed53.rangeOne case6MRow_806_bind)
            (Packed53.rangeOne case6MRow_807_bind))
          (Packed53.rangeSplit 809
            (Packed53.rangeOne case6MRow_808_bind)
            (Packed53.rangeOne case6MRow_809_bind)))
        (Packed53.rangeSplit 812
          (Packed53.rangeSplit 811
            (Packed53.rangeOne case6MRow_810_bind)
            (Packed53.rangeOne case6MRow_811_bind))
          (Packed53.rangeSplit 813
            (Packed53.rangeOne case6MRow_812_bind)
            (Packed53.rangeOne case6MRow_813_bind)))))
    (Packed53.rangeSplit 822
      (Packed53.rangeSplit 818
        (Packed53.rangeSplit 816
          (Packed53.rangeSplit 815
            (Packed53.rangeOne case6MRow_814_bind)
            (Packed53.rangeOne case6MRow_815_bind))
          (Packed53.rangeSplit 817
            (Packed53.rangeOne case6MRow_816_bind)
            (Packed53.rangeOne case6MRow_817_bind)))
        (Packed53.rangeSplit 820
          (Packed53.rangeSplit 819
            (Packed53.rangeOne case6MRow_818_bind)
            (Packed53.rangeOne case6MRow_819_bind))
          (Packed53.rangeSplit 821
            (Packed53.rangeOne case6MRow_820_bind)
            (Packed53.rangeOne case6MRow_821_bind))))
      (Packed53.rangeSplit 826
        (Packed53.rangeSplit 824
          (Packed53.rangeSplit 823
            (Packed53.rangeOne case6MRow_822_bind)
            (Packed53.rangeOne case6MRow_823_bind))
          (Packed53.rangeSplit 825
            (Packed53.rangeOne case6MRow_824_bind)
            (Packed53.rangeOne case6MRow_825_bind)))
        (Packed53.rangeSplit 828
          (Packed53.rangeSplit 827
            (Packed53.rangeOne case6MRow_826_bind)
            (Packed53.rangeOne case6MRow_827_bind))
          (Packed53.rangeSplit 829
            (Packed53.rangeOne case6MRow_828_bind)
            (Packed53.rangeSplit 830
              (Packed53.rangeOne case6MRow_829_bind)
              (Packed53.rangeOne case6MRow_830_bind)))))))

theorem case6Row_ok_c22 (i : ℕ) (h1 : 798 ≤ i) (h2 : i < 831) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_22.getD (i - 798) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 814
    (Packed53.rangeSplit 806
      (Packed53.rangeSplit 802
        (Packed53.rangeSplit 800
          (Packed53.rangeSplit 799
            (Packed53.rangeOne case6Row_798_ok)
            (Packed53.rangeOne case6Row_799_ok))
          (Packed53.rangeSplit 801
            (Packed53.rangeOne case6Row_800_ok)
            (Packed53.rangeOne case6Row_801_ok)))
        (Packed53.rangeSplit 804
          (Packed53.rangeSplit 803
            (Packed53.rangeOne case6Row_802_ok)
            (Packed53.rangeOne case6Row_803_ok))
          (Packed53.rangeSplit 805
            (Packed53.rangeOne case6Row_804_ok)
            (Packed53.rangeOne case6Row_805_ok))))
      (Packed53.rangeSplit 810
        (Packed53.rangeSplit 808
          (Packed53.rangeSplit 807
            (Packed53.rangeOne case6Row_806_ok)
            (Packed53.rangeOne case6Row_807_ok))
          (Packed53.rangeSplit 809
            (Packed53.rangeOne case6Row_808_ok)
            (Packed53.rangeOne case6Row_809_ok)))
        (Packed53.rangeSplit 812
          (Packed53.rangeSplit 811
            (Packed53.rangeOne case6Row_810_ok)
            (Packed53.rangeOne case6Row_811_ok))
          (Packed53.rangeSplit 813
            (Packed53.rangeOne case6Row_812_ok)
            (Packed53.rangeOne case6Row_813_ok)))))
    (Packed53.rangeSplit 822
      (Packed53.rangeSplit 818
        (Packed53.rangeSplit 816
          (Packed53.rangeSplit 815
            (Packed53.rangeOne case6Row_814_ok)
            (Packed53.rangeOne case6Row_815_ok))
          (Packed53.rangeSplit 817
            (Packed53.rangeOne case6Row_816_ok)
            (Packed53.rangeOne case6Row_817_ok)))
        (Packed53.rangeSplit 820
          (Packed53.rangeSplit 819
            (Packed53.rangeOne case6Row_818_ok)
            (Packed53.rangeOne case6Row_819_ok))
          (Packed53.rangeSplit 821
            (Packed53.rangeOne case6Row_820_ok)
            (Packed53.rangeOne case6Row_821_ok))))
      (Packed53.rangeSplit 826
        (Packed53.rangeSplit 824
          (Packed53.rangeSplit 823
            (Packed53.rangeOne case6Row_822_ok)
            (Packed53.rangeOne case6Row_823_ok))
          (Packed53.rangeSplit 825
            (Packed53.rangeOne case6Row_824_ok)
            (Packed53.rangeOne case6Row_825_ok)))
        (Packed53.rangeSplit 828
          (Packed53.rangeSplit 827
            (Packed53.rangeOne case6Row_826_ok)
            (Packed53.rangeOne case6Row_827_ok))
          (Packed53.rangeSplit 829
            (Packed53.rangeOne case6Row_828_ok)
            (Packed53.rangeSplit 830
              (Packed53.rangeOne case6Row_829_ok)
              (Packed53.rangeOne case6Row_830_ok)))))))

end Conjectures.Erdos.P931
