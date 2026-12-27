module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_796 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 796 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_796_bind : case7MRow_796 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 796 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_796_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 796 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_796_ok : checkLimbsB 32 4294967296 1009 1601 796 0 (spComb 0 case7MRow_796 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_797 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 797 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_797_bind : case7MRow_797 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 797 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_797_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 797 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_797_ok : checkLimbsB 32 4294967296 1009 1601 797 0 (spComb 0 case7MRow_797 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_798 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 798 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_798_bind : case7MRow_798 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 798 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_798_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 798 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_798_ok : checkLimbsB 32 4294967296 1009 1601 798 0 (spComb 0 case7MRow_798 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_799 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 799 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_799_bind : case7MRow_799 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 799 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_799_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 799 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_799_ok : checkLimbsB 32 4294967296 1009 1601 799 0 (spComb 0 case7MRow_799 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_800 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 800 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_800_bind : case7MRow_800 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 800 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_800_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 800 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_800_ok : checkLimbsB 32 4294967296 1009 1601 800 0 (spComb 0 case7MRow_800 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_801 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 801 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_801_bind : case7MRow_801 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 801 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_801_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 801 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_801_ok : checkLimbsB 32 4294967296 1009 1601 801 0 (spComb 0 case7MRow_801 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_802 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 802 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_802_bind : case7MRow_802 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 802 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_802_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 802 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_802_ok : checkLimbsB 32 4294967296 1009 1601 802 0 (spComb 0 case7MRow_802 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_803 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 803 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_803_bind : case7MRow_803 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 803 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_803_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 803 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_803_ok : checkLimbsB 32 4294967296 1009 1601 803 0 (spComb 0 case7MRow_803 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_804 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 804 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_804_bind : case7MRow_804 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 804 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_804_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 804 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_804_ok : checkLimbsB 32 4294967296 1009 1601 804 0 (spComb 0 case7MRow_804 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_805 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 805 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_805_bind : case7MRow_805 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 805 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_805_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 805 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_805_ok : checkLimbsB 32 4294967296 1009 1601 805 0 (spComb 0 case7MRow_805 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_806 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 806 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_806_bind : case7MRow_806 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 806 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_806_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 806 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_806_ok : checkLimbsB 32 4294967296 1009 1601 806 0 (spComb 0 case7MRow_806 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_807 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 807 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_807_bind : case7MRow_807 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 807 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_807_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 807 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_807_ok : checkLimbsB 32 4294967296 1009 1601 807 0 (spComb 0 case7MRow_807 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_808 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 808 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_808_bind : case7MRow_808 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 808 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_808_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 808 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_808_ok : checkLimbsB 32 4294967296 1009 1601 808 0 (spComb 0 case7MRow_808 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_809 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 809 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_809_bind : case7MRow_809 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 809 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_809_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 809 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_809_ok : checkLimbsB 32 4294967296 1009 1601 809 0 (spComb 0 case7MRow_809 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_810 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 810 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_810_bind : case7MRow_810 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 810 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_810_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 810 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_810_ok : checkLimbsB 32 4294967296 1009 1601 810 0 (spComb 0 case7MRow_810 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_811 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 811 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_811_bind : case7MRow_811 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 811 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_811_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 811 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_811_ok : checkLimbsB 32 4294967296 1009 1601 811 0 (spComb 0 case7MRow_811 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_812 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 812 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_812_bind : case7MRow_812 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 812 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_812_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 812 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_812_ok : checkLimbsB 32 4294967296 1009 1601 812 0 (spComb 0 case7MRow_812 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_813 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 813 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_813_bind : case7MRow_813 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 813 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_813_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 813 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_813_ok : checkLimbsB 32 4294967296 1009 1601 813 0 (spComb 0 case7MRow_813 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_814 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 814 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_814_bind : case7MRow_814 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 814 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_814_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 814 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_814_ok : checkLimbsB 32 4294967296 1009 1601 814 0 (spComb 0 case7MRow_814 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_815 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 815 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_815_bind : case7MRow_815 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 815 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_815_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 815 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_815_ok : checkLimbsB 32 4294967296 1009 1601 815 0 (spComb 0 case7MRow_815 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_816 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 816 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_816_bind : case7MRow_816 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 816 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_816_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 816 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_816_ok : checkLimbsB 32 4294967296 1009 1601 816 0 (spComb 0 case7MRow_816 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_817 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 817 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_817_bind : case7MRow_817 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 817 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_817_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 817 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_817_ok : checkLimbsB 32 4294967296 1009 1601 817 0 (spComb 0 case7MRow_817 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_818 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 818 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_818_bind : case7MRow_818 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 818 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_818_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 818 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_818_ok : checkLimbsB 32 4294967296 1009 1601 818 0 (spComb 0 case7MRow_818 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_819 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 819 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_819_bind : case7MRow_819 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 819 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_819_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 819 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_819_ok : checkLimbsB 32 4294967296 1009 1601 819 0 (spComb 0 case7MRow_819 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_820 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 820 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_820_bind : case7MRow_820 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 820 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_820_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 820 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_820_ok : checkLimbsB 32 4294967296 1009 1601 820 0 (spComb 0 case7MRow_820 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_821 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 821 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_821_bind : case7MRow_821 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 821 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_821_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 821 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_821_ok : checkLimbsB 32 4294967296 1009 1601 821 0 (spComb 0 case7MRow_821 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_822 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 822 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_822_bind : case7MRow_822 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 822 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_822_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 822 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_822_ok : checkLimbsB 32 4294967296 1009 1601 822 0 (spComb 0 case7MRow_822 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_823 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 823 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_823_bind : case7MRow_823 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 823 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_823_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 823 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_823_ok : checkLimbsB 32 4294967296 1009 1601 823 0 (spComb 0 case7MRow_823 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_824 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 824 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_824_bind : case7MRow_824 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 824 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_824_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 824 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_824_ok : checkLimbsB 32 4294967296 1009 1601 824 0 (spComb 0 case7MRow_824 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_825 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 825 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_825_bind : case7MRow_825 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 825 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_825_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 825 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_825_ok : checkLimbsB 32 4294967296 1009 1601 825 0 (spComb 0 case7MRow_825 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_826 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 826 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_826_bind : case7MRow_826 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 826 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_826_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 826 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_826_ok : checkLimbsB 32 4294967296 1009 1601 826 0 (spComb 0 case7MRow_826 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_22 : List (List ℕ) := [
  case7MRow_796, case7MRow_797, case7MRow_798, case7MRow_799, case7MRow_800, case7MRow_801, case7MRow_802, case7MRow_803,
  case7MRow_804, case7MRow_805, case7MRow_806, case7MRow_807, case7MRow_808, case7MRow_809, case7MRow_810, case7MRow_811,
  case7MRow_812, case7MRow_813, case7MRow_814, case7MRow_815, case7MRow_816, case7MRow_817, case7MRow_818, case7MRow_819,
  case7MRow_820, case7MRow_821, case7MRow_822, case7MRow_823, case7MRow_824, case7MRow_825, case7MRow_826
]
theorem case7MRows_22_len : case7MRows_22.length = 31 := by simp only [case7MRows_22, List.length_cons, List.length_nil]

theorem case7NBound_c22 (i : ℕ) (h1 : 796 ≤ i) (h2 : i < 827) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 811
    (Packed53.rangeSplit 803
      (Packed53.rangeSplit 799
        (Packed53.rangeSplit 797
          (Packed53.rangeOne case7NBound_796_ok)
          (Packed53.rangeSplit 798
            (Packed53.rangeOne case7NBound_797_ok)
            (Packed53.rangeOne case7NBound_798_ok)))
        (Packed53.rangeSplit 801
          (Packed53.rangeSplit 800
            (Packed53.rangeOne case7NBound_799_ok)
            (Packed53.rangeOne case7NBound_800_ok))
          (Packed53.rangeSplit 802
            (Packed53.rangeOne case7NBound_801_ok)
            (Packed53.rangeOne case7NBound_802_ok))))
      (Packed53.rangeSplit 807
        (Packed53.rangeSplit 805
          (Packed53.rangeSplit 804
            (Packed53.rangeOne case7NBound_803_ok)
            (Packed53.rangeOne case7NBound_804_ok))
          (Packed53.rangeSplit 806
            (Packed53.rangeOne case7NBound_805_ok)
            (Packed53.rangeOne case7NBound_806_ok)))
        (Packed53.rangeSplit 809
          (Packed53.rangeSplit 808
            (Packed53.rangeOne case7NBound_807_ok)
            (Packed53.rangeOne case7NBound_808_ok))
          (Packed53.rangeSplit 810
            (Packed53.rangeOne case7NBound_809_ok)
            (Packed53.rangeOne case7NBound_810_ok)))))
    (Packed53.rangeSplit 819
      (Packed53.rangeSplit 815
        (Packed53.rangeSplit 813
          (Packed53.rangeSplit 812
            (Packed53.rangeOne case7NBound_811_ok)
            (Packed53.rangeOne case7NBound_812_ok))
          (Packed53.rangeSplit 814
            (Packed53.rangeOne case7NBound_813_ok)
            (Packed53.rangeOne case7NBound_814_ok)))
        (Packed53.rangeSplit 817
          (Packed53.rangeSplit 816
            (Packed53.rangeOne case7NBound_815_ok)
            (Packed53.rangeOne case7NBound_816_ok))
          (Packed53.rangeSplit 818
            (Packed53.rangeOne case7NBound_817_ok)
            (Packed53.rangeOne case7NBound_818_ok))))
      (Packed53.rangeSplit 823
        (Packed53.rangeSplit 821
          (Packed53.rangeSplit 820
            (Packed53.rangeOne case7NBound_819_ok)
            (Packed53.rangeOne case7NBound_820_ok))
          (Packed53.rangeSplit 822
            (Packed53.rangeOne case7NBound_821_ok)
            (Packed53.rangeOne case7NBound_822_ok)))
        (Packed53.rangeSplit 825
          (Packed53.rangeSplit 824
            (Packed53.rangeOne case7NBound_823_ok)
            (Packed53.rangeOne case7NBound_824_ok))
          (Packed53.rangeSplit 826
            (Packed53.rangeOne case7NBound_825_ok)
            (Packed53.rangeOne case7NBound_826_ok))))))

theorem case7MRow_bind_c22 (i : ℕ) (h1 : 796 ≤ i) (h2 : i < 827) :
    case7MRows_22.getD (i - 796) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 811
    (Packed53.rangeSplit 803
      (Packed53.rangeSplit 799
        (Packed53.rangeSplit 797
          (Packed53.rangeOne case7MRow_796_bind)
          (Packed53.rangeSplit 798
            (Packed53.rangeOne case7MRow_797_bind)
            (Packed53.rangeOne case7MRow_798_bind)))
        (Packed53.rangeSplit 801
          (Packed53.rangeSplit 800
            (Packed53.rangeOne case7MRow_799_bind)
            (Packed53.rangeOne case7MRow_800_bind))
          (Packed53.rangeSplit 802
            (Packed53.rangeOne case7MRow_801_bind)
            (Packed53.rangeOne case7MRow_802_bind))))
      (Packed53.rangeSplit 807
        (Packed53.rangeSplit 805
          (Packed53.rangeSplit 804
            (Packed53.rangeOne case7MRow_803_bind)
            (Packed53.rangeOne case7MRow_804_bind))
          (Packed53.rangeSplit 806
            (Packed53.rangeOne case7MRow_805_bind)
            (Packed53.rangeOne case7MRow_806_bind)))
        (Packed53.rangeSplit 809
          (Packed53.rangeSplit 808
            (Packed53.rangeOne case7MRow_807_bind)
            (Packed53.rangeOne case7MRow_808_bind))
          (Packed53.rangeSplit 810
            (Packed53.rangeOne case7MRow_809_bind)
            (Packed53.rangeOne case7MRow_810_bind)))))
    (Packed53.rangeSplit 819
      (Packed53.rangeSplit 815
        (Packed53.rangeSplit 813
          (Packed53.rangeSplit 812
            (Packed53.rangeOne case7MRow_811_bind)
            (Packed53.rangeOne case7MRow_812_bind))
          (Packed53.rangeSplit 814
            (Packed53.rangeOne case7MRow_813_bind)
            (Packed53.rangeOne case7MRow_814_bind)))
        (Packed53.rangeSplit 817
          (Packed53.rangeSplit 816
            (Packed53.rangeOne case7MRow_815_bind)
            (Packed53.rangeOne case7MRow_816_bind))
          (Packed53.rangeSplit 818
            (Packed53.rangeOne case7MRow_817_bind)
            (Packed53.rangeOne case7MRow_818_bind))))
      (Packed53.rangeSplit 823
        (Packed53.rangeSplit 821
          (Packed53.rangeSplit 820
            (Packed53.rangeOne case7MRow_819_bind)
            (Packed53.rangeOne case7MRow_820_bind))
          (Packed53.rangeSplit 822
            (Packed53.rangeOne case7MRow_821_bind)
            (Packed53.rangeOne case7MRow_822_bind)))
        (Packed53.rangeSplit 825
          (Packed53.rangeSplit 824
            (Packed53.rangeOne case7MRow_823_bind)
            (Packed53.rangeOne case7MRow_824_bind))
          (Packed53.rangeSplit 826
            (Packed53.rangeOne case7MRow_825_bind)
            (Packed53.rangeOne case7MRow_826_bind))))))

theorem case7Row_ok_c22 (i : ℕ) (h1 : 796 ≤ i) (h2 : i < 827) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_22.getD (i - 796) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 811
    (Packed53.rangeSplit 803
      (Packed53.rangeSplit 799
        (Packed53.rangeSplit 797
          (Packed53.rangeOne case7Row_796_ok)
          (Packed53.rangeSplit 798
            (Packed53.rangeOne case7Row_797_ok)
            (Packed53.rangeOne case7Row_798_ok)))
        (Packed53.rangeSplit 801
          (Packed53.rangeSplit 800
            (Packed53.rangeOne case7Row_799_ok)
            (Packed53.rangeOne case7Row_800_ok))
          (Packed53.rangeSplit 802
            (Packed53.rangeOne case7Row_801_ok)
            (Packed53.rangeOne case7Row_802_ok))))
      (Packed53.rangeSplit 807
        (Packed53.rangeSplit 805
          (Packed53.rangeSplit 804
            (Packed53.rangeOne case7Row_803_ok)
            (Packed53.rangeOne case7Row_804_ok))
          (Packed53.rangeSplit 806
            (Packed53.rangeOne case7Row_805_ok)
            (Packed53.rangeOne case7Row_806_ok)))
        (Packed53.rangeSplit 809
          (Packed53.rangeSplit 808
            (Packed53.rangeOne case7Row_807_ok)
            (Packed53.rangeOne case7Row_808_ok))
          (Packed53.rangeSplit 810
            (Packed53.rangeOne case7Row_809_ok)
            (Packed53.rangeOne case7Row_810_ok)))))
    (Packed53.rangeSplit 819
      (Packed53.rangeSplit 815
        (Packed53.rangeSplit 813
          (Packed53.rangeSplit 812
            (Packed53.rangeOne case7Row_811_ok)
            (Packed53.rangeOne case7Row_812_ok))
          (Packed53.rangeSplit 814
            (Packed53.rangeOne case7Row_813_ok)
            (Packed53.rangeOne case7Row_814_ok)))
        (Packed53.rangeSplit 817
          (Packed53.rangeSplit 816
            (Packed53.rangeOne case7Row_815_ok)
            (Packed53.rangeOne case7Row_816_ok))
          (Packed53.rangeSplit 818
            (Packed53.rangeOne case7Row_817_ok)
            (Packed53.rangeOne case7Row_818_ok))))
      (Packed53.rangeSplit 823
        (Packed53.rangeSplit 821
          (Packed53.rangeSplit 820
            (Packed53.rangeOne case7Row_819_ok)
            (Packed53.rangeOne case7Row_820_ok))
          (Packed53.rangeSplit 822
            (Packed53.rangeOne case7Row_821_ok)
            (Packed53.rangeOne case7Row_822_ok)))
        (Packed53.rangeSplit 825
          (Packed53.rangeSplit 824
            (Packed53.rangeOne case7Row_823_ok)
            (Packed53.rangeOne case7Row_824_ok))
          (Packed53.rangeSplit 826
            (Packed53.rangeOne case7Row_825_ok)
            (Packed53.rangeOne case7Row_826_ok))))))

end Conjectures.Erdos.P931
