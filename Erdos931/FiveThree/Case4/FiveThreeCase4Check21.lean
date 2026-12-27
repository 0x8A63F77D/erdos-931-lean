module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_794 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 794 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_794_bind : case4MRow_794 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 794 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_794_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 794 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_794_ok : checkLimbsB 32 4294967296 1009 1664 794 0 (spComb 0 case4MRow_794 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_795 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 795 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_795_bind : case4MRow_795 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 795 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_795_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 795 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_795_ok : checkLimbsB 32 4294967296 1009 1664 795 0 (spComb 0 case4MRow_795 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_796 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 796 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_796_bind : case4MRow_796 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 796 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_796_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 796 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_796_ok : checkLimbsB 32 4294967296 1009 1664 796 0 (spComb 0 case4MRow_796 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_797 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 797 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_797_bind : case4MRow_797 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 797 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_797_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 797 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_797_ok : checkLimbsB 32 4294967296 1009 1664 797 0 (spComb 0 case4MRow_797 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_798 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 798 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_798_bind : case4MRow_798 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 798 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_798_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 798 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_798_ok : checkLimbsB 32 4294967296 1009 1664 798 0 (spComb 0 case4MRow_798 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_799 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 799 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_799_bind : case4MRow_799 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 799 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_799_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 799 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_799_ok : checkLimbsB 32 4294967296 1009 1664 799 0 (spComb 0 case4MRow_799 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_800 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 800 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_800_bind : case4MRow_800 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 800 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_800_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 800 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_800_ok : checkLimbsB 32 4294967296 1009 1664 800 0 (spComb 0 case4MRow_800 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_801 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 801 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_801_bind : case4MRow_801 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 801 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_801_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 801 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_801_ok : checkLimbsB 32 4294967296 1009 1664 801 0 (spComb 0 case4MRow_801 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_802 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 802 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_802_bind : case4MRow_802 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 802 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_802_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 802 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_802_ok : checkLimbsB 32 4294967296 1009 1664 802 0 (spComb 0 case4MRow_802 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_803 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 803 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_803_bind : case4MRow_803 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 803 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_803_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 803 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_803_ok : checkLimbsB 32 4294967296 1009 1664 803 0 (spComb 0 case4MRow_803 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_804 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 804 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_804_bind : case4MRow_804 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 804 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_804_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 804 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_804_ok : checkLimbsB 32 4294967296 1009 1664 804 0 (spComb 0 case4MRow_804 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_805 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 805 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_805_bind : case4MRow_805 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 805 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_805_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 805 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_805_ok : checkLimbsB 32 4294967296 1009 1664 805 0 (spComb 0 case4MRow_805 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_806 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 806 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_806_bind : case4MRow_806 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 806 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_806_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 806 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_806_ok : checkLimbsB 32 4294967296 1009 1664 806 0 (spComb 0 case4MRow_806 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_807 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 807 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_807_bind : case4MRow_807 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 807 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_807_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 807 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_807_ok : checkLimbsB 32 4294967296 1009 1664 807 0 (spComb 0 case4MRow_807 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_808 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 808 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_808_bind : case4MRow_808 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 808 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_808_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 808 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_808_ok : checkLimbsB 32 4294967296 1009 1664 808 0 (spComb 0 case4MRow_808 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_809 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 809 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_809_bind : case4MRow_809 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 809 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_809_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 809 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_809_ok : checkLimbsB 32 4294967296 1009 1664 809 0 (spComb 0 case4MRow_809 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_810 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 810 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_810_bind : case4MRow_810 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 810 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_810_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 810 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_810_ok : checkLimbsB 32 4294967296 1009 1664 810 0 (spComb 0 case4MRow_810 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_811 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 811 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_811_bind : case4MRow_811 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 811 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_811_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 811 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_811_ok : checkLimbsB 32 4294967296 1009 1664 811 0 (spComb 0 case4MRow_811 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_812 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 812 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_812_bind : case4MRow_812 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 812 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_812_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 812 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_812_ok : checkLimbsB 32 4294967296 1009 1664 812 0 (spComb 0 case4MRow_812 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_813 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 813 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_813_bind : case4MRow_813 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 813 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_813_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 813 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_813_ok : checkLimbsB 32 4294967296 1009 1664 813 0 (spComb 0 case4MRow_813 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_814 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 814 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_814_bind : case4MRow_814 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 814 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_814_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 814 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_814_ok : checkLimbsB 32 4294967296 1009 1664 814 0 (spComb 0 case4MRow_814 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_815 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 815 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_815_bind : case4MRow_815 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 815 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_815_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 815 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_815_ok : checkLimbsB 32 4294967296 1009 1664 815 0 (spComb 0 case4MRow_815 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_816 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 816 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_816_bind : case4MRow_816 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 816 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_816_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 816 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_816_ok : checkLimbsB 32 4294967296 1009 1664 816 0 (spComb 0 case4MRow_816 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_817 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 817 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_817_bind : case4MRow_817 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 817 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_817_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 817 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_817_ok : checkLimbsB 32 4294967296 1009 1664 817 0 (spComb 0 case4MRow_817 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_818 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 818 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_818_bind : case4MRow_818 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 818 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_818_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 818 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_818_ok : checkLimbsB 32 4294967296 1009 1664 818 0 (spComb 0 case4MRow_818 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_819 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 819 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_819_bind : case4MRow_819 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 819 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_819_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 819 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_819_ok : checkLimbsB 32 4294967296 1009 1664 819 0 (spComb 0 case4MRow_819 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_21 : List (List ℕ) := [
  case4MRow_794, case4MRow_795, case4MRow_796, case4MRow_797, case4MRow_798, case4MRow_799, case4MRow_800, case4MRow_801,
  case4MRow_802, case4MRow_803, case4MRow_804, case4MRow_805, case4MRow_806, case4MRow_807, case4MRow_808, case4MRow_809,
  case4MRow_810, case4MRow_811, case4MRow_812, case4MRow_813, case4MRow_814, case4MRow_815, case4MRow_816, case4MRow_817,
  case4MRow_818, case4MRow_819
]
theorem case4MRows_21_len : case4MRows_21.length = 26 := by simp only [case4MRows_21, List.length_cons, List.length_nil]

theorem case4NBound_c21 (i : ℕ) (h1 : 794 ≤ i) (h2 : i < 820) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 807
    (Packed53.rangeSplit 800
      (Packed53.rangeSplit 797
        (Packed53.rangeSplit 795
          (Packed53.rangeOne case4NBound_794_ok)
          (Packed53.rangeSplit 796
            (Packed53.rangeOne case4NBound_795_ok)
            (Packed53.rangeOne case4NBound_796_ok)))
        (Packed53.rangeSplit 798
          (Packed53.rangeOne case4NBound_797_ok)
          (Packed53.rangeSplit 799
            (Packed53.rangeOne case4NBound_798_ok)
            (Packed53.rangeOne case4NBound_799_ok))))
      (Packed53.rangeSplit 803
        (Packed53.rangeSplit 801
          (Packed53.rangeOne case4NBound_800_ok)
          (Packed53.rangeSplit 802
            (Packed53.rangeOne case4NBound_801_ok)
            (Packed53.rangeOne case4NBound_802_ok)))
        (Packed53.rangeSplit 805
          (Packed53.rangeSplit 804
            (Packed53.rangeOne case4NBound_803_ok)
            (Packed53.rangeOne case4NBound_804_ok))
          (Packed53.rangeSplit 806
            (Packed53.rangeOne case4NBound_805_ok)
            (Packed53.rangeOne case4NBound_806_ok)))))
    (Packed53.rangeSplit 813
      (Packed53.rangeSplit 810
        (Packed53.rangeSplit 808
          (Packed53.rangeOne case4NBound_807_ok)
          (Packed53.rangeSplit 809
            (Packed53.rangeOne case4NBound_808_ok)
            (Packed53.rangeOne case4NBound_809_ok)))
        (Packed53.rangeSplit 811
          (Packed53.rangeOne case4NBound_810_ok)
          (Packed53.rangeSplit 812
            (Packed53.rangeOne case4NBound_811_ok)
            (Packed53.rangeOne case4NBound_812_ok))))
      (Packed53.rangeSplit 816
        (Packed53.rangeSplit 814
          (Packed53.rangeOne case4NBound_813_ok)
          (Packed53.rangeSplit 815
            (Packed53.rangeOne case4NBound_814_ok)
            (Packed53.rangeOne case4NBound_815_ok)))
        (Packed53.rangeSplit 818
          (Packed53.rangeSplit 817
            (Packed53.rangeOne case4NBound_816_ok)
            (Packed53.rangeOne case4NBound_817_ok))
          (Packed53.rangeSplit 819
            (Packed53.rangeOne case4NBound_818_ok)
            (Packed53.rangeOne case4NBound_819_ok))))))

theorem case4MRow_bind_c21 (i : ℕ) (h1 : 794 ≤ i) (h2 : i < 820) :
    case4MRows_21.getD (i - 794) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 807
    (Packed53.rangeSplit 800
      (Packed53.rangeSplit 797
        (Packed53.rangeSplit 795
          (Packed53.rangeOne case4MRow_794_bind)
          (Packed53.rangeSplit 796
            (Packed53.rangeOne case4MRow_795_bind)
            (Packed53.rangeOne case4MRow_796_bind)))
        (Packed53.rangeSplit 798
          (Packed53.rangeOne case4MRow_797_bind)
          (Packed53.rangeSplit 799
            (Packed53.rangeOne case4MRow_798_bind)
            (Packed53.rangeOne case4MRow_799_bind))))
      (Packed53.rangeSplit 803
        (Packed53.rangeSplit 801
          (Packed53.rangeOne case4MRow_800_bind)
          (Packed53.rangeSplit 802
            (Packed53.rangeOne case4MRow_801_bind)
            (Packed53.rangeOne case4MRow_802_bind)))
        (Packed53.rangeSplit 805
          (Packed53.rangeSplit 804
            (Packed53.rangeOne case4MRow_803_bind)
            (Packed53.rangeOne case4MRow_804_bind))
          (Packed53.rangeSplit 806
            (Packed53.rangeOne case4MRow_805_bind)
            (Packed53.rangeOne case4MRow_806_bind)))))
    (Packed53.rangeSplit 813
      (Packed53.rangeSplit 810
        (Packed53.rangeSplit 808
          (Packed53.rangeOne case4MRow_807_bind)
          (Packed53.rangeSplit 809
            (Packed53.rangeOne case4MRow_808_bind)
            (Packed53.rangeOne case4MRow_809_bind)))
        (Packed53.rangeSplit 811
          (Packed53.rangeOne case4MRow_810_bind)
          (Packed53.rangeSplit 812
            (Packed53.rangeOne case4MRow_811_bind)
            (Packed53.rangeOne case4MRow_812_bind))))
      (Packed53.rangeSplit 816
        (Packed53.rangeSplit 814
          (Packed53.rangeOne case4MRow_813_bind)
          (Packed53.rangeSplit 815
            (Packed53.rangeOne case4MRow_814_bind)
            (Packed53.rangeOne case4MRow_815_bind)))
        (Packed53.rangeSplit 818
          (Packed53.rangeSplit 817
            (Packed53.rangeOne case4MRow_816_bind)
            (Packed53.rangeOne case4MRow_817_bind))
          (Packed53.rangeSplit 819
            (Packed53.rangeOne case4MRow_818_bind)
            (Packed53.rangeOne case4MRow_819_bind))))))

theorem case4Row_ok_c21 (i : ℕ) (h1 : 794 ≤ i) (h2 : i < 820) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_21.getD (i - 794) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 807
    (Packed53.rangeSplit 800
      (Packed53.rangeSplit 797
        (Packed53.rangeSplit 795
          (Packed53.rangeOne case4Row_794_ok)
          (Packed53.rangeSplit 796
            (Packed53.rangeOne case4Row_795_ok)
            (Packed53.rangeOne case4Row_796_ok)))
        (Packed53.rangeSplit 798
          (Packed53.rangeOne case4Row_797_ok)
          (Packed53.rangeSplit 799
            (Packed53.rangeOne case4Row_798_ok)
            (Packed53.rangeOne case4Row_799_ok))))
      (Packed53.rangeSplit 803
        (Packed53.rangeSplit 801
          (Packed53.rangeOne case4Row_800_ok)
          (Packed53.rangeSplit 802
            (Packed53.rangeOne case4Row_801_ok)
            (Packed53.rangeOne case4Row_802_ok)))
        (Packed53.rangeSplit 805
          (Packed53.rangeSplit 804
            (Packed53.rangeOne case4Row_803_ok)
            (Packed53.rangeOne case4Row_804_ok))
          (Packed53.rangeSplit 806
            (Packed53.rangeOne case4Row_805_ok)
            (Packed53.rangeOne case4Row_806_ok)))))
    (Packed53.rangeSplit 813
      (Packed53.rangeSplit 810
        (Packed53.rangeSplit 808
          (Packed53.rangeOne case4Row_807_ok)
          (Packed53.rangeSplit 809
            (Packed53.rangeOne case4Row_808_ok)
            (Packed53.rangeOne case4Row_809_ok)))
        (Packed53.rangeSplit 811
          (Packed53.rangeOne case4Row_810_ok)
          (Packed53.rangeSplit 812
            (Packed53.rangeOne case4Row_811_ok)
            (Packed53.rangeOne case4Row_812_ok))))
      (Packed53.rangeSplit 816
        (Packed53.rangeSplit 814
          (Packed53.rangeOne case4Row_813_ok)
          (Packed53.rangeSplit 815
            (Packed53.rangeOne case4Row_814_ok)
            (Packed53.rangeOne case4Row_815_ok)))
        (Packed53.rangeSplit 818
          (Packed53.rangeSplit 817
            (Packed53.rangeOne case4Row_816_ok)
            (Packed53.rangeOne case4Row_817_ok))
          (Packed53.rangeSplit 819
            (Packed53.rangeOne case4Row_818_ok)
            (Packed53.rangeOne case4Row_819_ok))))))

end Conjectures.Erdos.P931
