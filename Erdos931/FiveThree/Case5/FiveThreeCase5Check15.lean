module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case5.FiveThreeCase5NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case5MRow_684 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 684 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_684_bind : case5MRow_684 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 684 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_684_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 684 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_684_ok : checkLimbsB 32 4294967296 1009 1397 684 0 (spComb 0 case5MRow_684 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_685 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 685 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_685_bind : case5MRow_685 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 685 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_685_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 685 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_685_ok : checkLimbsB 32 4294967296 1009 1397 685 0 (spComb 0 case5MRow_685 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_686 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 686 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_686_bind : case5MRow_686 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 686 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_686_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 686 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_686_ok : checkLimbsB 32 4294967296 1009 1397 686 0 (spComb 0 case5MRow_686 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_687 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 687 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_687_bind : case5MRow_687 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 687 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_687_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 687 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_687_ok : checkLimbsB 32 4294967296 1009 1397 687 0 (spComb 0 case5MRow_687 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_688 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 688 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_688_bind : case5MRow_688 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 688 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_688_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 688 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_688_ok : checkLimbsB 32 4294967296 1009 1397 688 0 (spComb 0 case5MRow_688 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_689 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 689 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_689_bind : case5MRow_689 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 689 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_689_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 689 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_689_ok : checkLimbsB 32 4294967296 1009 1397 689 0 (spComb 0 case5MRow_689 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_690 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 690 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_690_bind : case5MRow_690 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 690 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_690_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 690 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_690_ok : checkLimbsB 32 4294967296 1009 1397 690 0 (spComb 0 case5MRow_690 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_691 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 691 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_691_bind : case5MRow_691 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 691 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_691_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 691 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_691_ok : checkLimbsB 32 4294967296 1009 1397 691 0 (spComb 0 case5MRow_691 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_692 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 692 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_692_bind : case5MRow_692 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 692 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_692_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 692 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_692_ok : checkLimbsB 32 4294967296 1009 1397 692 0 (spComb 0 case5MRow_692 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_693 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 693 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_693_bind : case5MRow_693 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 693 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_693_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 693 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_693_ok : checkLimbsB 32 4294967296 1009 1397 693 0 (spComb 0 case5MRow_693 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_694 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 694 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_694_bind : case5MRow_694 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 694 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_694_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 694 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_694_ok : checkLimbsB 32 4294967296 1009 1397 694 0 (spComb 0 case5MRow_694 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_695 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 695 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_695_bind : case5MRow_695 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 695 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_695_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 695 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_695_ok : checkLimbsB 32 4294967296 1009 1397 695 0 (spComb 0 case5MRow_695 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_696 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 696 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_696_bind : case5MRow_696 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 696 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_696_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 696 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_696_ok : checkLimbsB 32 4294967296 1009 1397 696 0 (spComb 0 case5MRow_696 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_697 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 697 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_697_bind : case5MRow_697 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 697 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_697_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 697 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_697_ok : checkLimbsB 32 4294967296 1009 1397 697 0 (spComb 0 case5MRow_697 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_698 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 698 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_698_bind : case5MRow_698 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 698 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_698_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 698 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_698_ok : checkLimbsB 32 4294967296 1009 1397 698 0 (spComb 0 case5MRow_698 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_699 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 699 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_699_bind : case5MRow_699 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 699 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_699_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 699 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_699_ok : checkLimbsB 32 4294967296 1009 1397 699 0 (spComb 0 case5MRow_699 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_700 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 700 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_700_bind : case5MRow_700 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 700 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_700_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 700 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_700_ok : checkLimbsB 32 4294967296 1009 1397 700 0 (spComb 0 case5MRow_700 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_701 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 701 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_701_bind : case5MRow_701 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 701 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_701_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 701 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_701_ok : checkLimbsB 32 4294967296 1009 1397 701 0 (spComb 0 case5MRow_701 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_702 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 702 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_702_bind : case5MRow_702 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 702 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_702_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 702 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_702_ok : checkLimbsB 32 4294967296 1009 1397 702 0 (spComb 0 case5MRow_702 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_703 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 703 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_703_bind : case5MRow_703 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 703 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_703_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 703 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_703_ok : checkLimbsB 32 4294967296 1009 1397 703 0 (spComb 0 case5MRow_703 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_704 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 704 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_704_bind : case5MRow_704 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 704 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_704_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 704 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_704_ok : checkLimbsB 32 4294967296 1009 1397 704 0 (spComb 0 case5MRow_704 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_705 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 705 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_705_bind : case5MRow_705 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 705 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_705_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 705 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_705_ok : checkLimbsB 32 4294967296 1009 1397 705 0 (spComb 0 case5MRow_705 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_706 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 706 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_706_bind : case5MRow_706 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 706 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_706_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 706 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_706_ok : checkLimbsB 32 4294967296 1009 1397 706 0 (spComb 0 case5MRow_706 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_707 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 707 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_707_bind : case5MRow_707 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 707 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_707_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 707 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_707_ok : checkLimbsB 32 4294967296 1009 1397 707 0 (spComb 0 case5MRow_707 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_708 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 708 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_708_bind : case5MRow_708 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 708 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_708_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 708 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_708_ok : checkLimbsB 32 4294967296 1009 1397 708 0 (spComb 0 case5MRow_708 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_709 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 709 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_709_bind : case5MRow_709 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 709 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_709_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 709 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_709_ok : checkLimbsB 32 4294967296 1009 1397 709 0 (spComb 0 case5MRow_709 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_710 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 710 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_710_bind : case5MRow_710 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 710 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_710_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 710 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_710_ok : checkLimbsB 32 4294967296 1009 1397 710 0 (spComb 0 case5MRow_710 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_711 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 711 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_711_bind : case5MRow_711 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 711 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_711_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 711 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_711_ok : checkLimbsB 32 4294967296 1009 1397 711 0 (spComb 0 case5MRow_711 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_712 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 712 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_712_bind : case5MRow_712 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 712 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_712_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 712 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_712_ok : checkLimbsB 32 4294967296 1009 1397 712 0 (spComb 0 case5MRow_712 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_713 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 713 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_713_bind : case5MRow_713 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 713 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_713_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 713 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_713_ok : checkLimbsB 32 4294967296 1009 1397 713 0 (spComb 0 case5MRow_713 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_714 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 714 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_714_bind : case5MRow_714 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 714 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_714_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 714 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_714_ok : checkLimbsB 32 4294967296 1009 1397 714 0 (spComb 0 case5MRow_714 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_715 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 715 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_715_bind : case5MRow_715 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 715 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_715_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 715 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_715_ok : checkLimbsB 32 4294967296 1009 1397 715 0 (spComb 0 case5MRow_715 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_716 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 716 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_716_bind : case5MRow_716 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 716 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_716_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 716 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_716_ok : checkLimbsB 32 4294967296 1009 1397 716 0 (spComb 0 case5MRow_716 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_717 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 717 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_717_bind : case5MRow_717 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 717 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_717_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 717 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_717_ok : checkLimbsB 32 4294967296 1009 1397 717 0 (spComb 0 case5MRow_717 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_718 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 718 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_718_bind : case5MRow_718 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 718 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_718_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 718 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_718_ok : checkLimbsB 32 4294967296 1009 1397 718 0 (spComb 0 case5MRow_718 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_719 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 719 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_719_bind : case5MRow_719 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 719 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_719_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 719 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_719_ok : checkLimbsB 32 4294967296 1009 1397 719 0 (spComb 0 case5MRow_719 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_720 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 720 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_720_bind : case5MRow_720 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 720 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_720_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 720 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_720_ok : checkLimbsB 32 4294967296 1009 1397 720 0 (spComb 0 case5MRow_720 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_721 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 721 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_721_bind : case5MRow_721 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 721 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_721_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 721 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_721_ok : checkLimbsB 32 4294967296 1009 1397 721 0 (spComb 0 case5MRow_721 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_722 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 722 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_722_bind : case5MRow_722 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 722 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_722_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 722 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_722_ok : checkLimbsB 32 4294967296 1009 1397 722 0 (spComb 0 case5MRow_722 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_723 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 723 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_723_bind : case5MRow_723 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 723 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_723_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 723 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_723_ok : checkLimbsB 32 4294967296 1009 1397 723 0 (spComb 0 case5MRow_723 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_724 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 724 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_724_bind : case5MRow_724 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 724 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_724_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 724 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_724_ok : checkLimbsB 32 4294967296 1009 1397 724 0 (spComb 0 case5MRow_724 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_725 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 725 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_725_bind : case5MRow_725 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 725 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_725_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 725 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_725_ok : checkLimbsB 32 4294967296 1009 1397 725 0 (spComb 0 case5MRow_725 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_726 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 726 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_726_bind : case5MRow_726 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 726 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_726_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 726 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_726_ok : checkLimbsB 32 4294967296 1009 1397 726 0 (spComb 0 case5MRow_726 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_727 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 727 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_727_bind : case5MRow_727 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 727 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_727_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 727 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_727_ok : checkLimbsB 32 4294967296 1009 1397 727 0 (spComb 0 case5MRow_727 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_728 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 728 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_728_bind : case5MRow_728 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 728 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_728_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 728 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_728_ok : checkLimbsB 32 4294967296 1009 1397 728 0 (spComb 0 case5MRow_728 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_729 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 729 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_729_bind : case5MRow_729 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 729 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_729_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 729 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_729_ok : checkLimbsB 32 4294967296 1009 1397 729 0 (spComb 0 case5MRow_729 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_730 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 730 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_730_bind : case5MRow_730 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 730 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_730_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 730 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_730_ok : checkLimbsB 32 4294967296 1009 1397 730 0 (spComb 0 case5MRow_730 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRows_15 : List (List ℕ) := [
  case5MRow_684, case5MRow_685, case5MRow_686, case5MRow_687, case5MRow_688, case5MRow_689, case5MRow_690, case5MRow_691,
  case5MRow_692, case5MRow_693, case5MRow_694, case5MRow_695, case5MRow_696, case5MRow_697, case5MRow_698, case5MRow_699,
  case5MRow_700, case5MRow_701, case5MRow_702, case5MRow_703, case5MRow_704, case5MRow_705, case5MRow_706, case5MRow_707,
  case5MRow_708, case5MRow_709, case5MRow_710, case5MRow_711, case5MRow_712, case5MRow_713, case5MRow_714, case5MRow_715,
  case5MRow_716, case5MRow_717, case5MRow_718, case5MRow_719, case5MRow_720, case5MRow_721, case5MRow_722, case5MRow_723,
  case5MRow_724, case5MRow_725, case5MRow_726, case5MRow_727, case5MRow_728, case5MRow_729, case5MRow_730
]
theorem case5MRows_15_len : case5MRows_15.length = 47 := by simp only [case5MRows_15, List.length_cons, List.length_nil]

theorem case5NBound_c15 (i : ℕ) (h1 : 684 ≤ i) (h2 : i < 731) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 707
    (Packed53.rangeSplit 695
      (Packed53.rangeSplit 689
        (Packed53.rangeSplit 686
          (Packed53.rangeSplit 685
            (Packed53.rangeOne case5NBound_684_ok)
            (Packed53.rangeOne case5NBound_685_ok))
          (Packed53.rangeSplit 687
            (Packed53.rangeOne case5NBound_686_ok)
            (Packed53.rangeSplit 688
              (Packed53.rangeOne case5NBound_687_ok)
              (Packed53.rangeOne case5NBound_688_ok))))
        (Packed53.rangeSplit 692
          (Packed53.rangeSplit 690
            (Packed53.rangeOne case5NBound_689_ok)
            (Packed53.rangeSplit 691
              (Packed53.rangeOne case5NBound_690_ok)
              (Packed53.rangeOne case5NBound_691_ok)))
          (Packed53.rangeSplit 693
            (Packed53.rangeOne case5NBound_692_ok)
            (Packed53.rangeSplit 694
              (Packed53.rangeOne case5NBound_693_ok)
              (Packed53.rangeOne case5NBound_694_ok)))))
      (Packed53.rangeSplit 701
        (Packed53.rangeSplit 698
          (Packed53.rangeSplit 696
            (Packed53.rangeOne case5NBound_695_ok)
            (Packed53.rangeSplit 697
              (Packed53.rangeOne case5NBound_696_ok)
              (Packed53.rangeOne case5NBound_697_ok)))
          (Packed53.rangeSplit 699
            (Packed53.rangeOne case5NBound_698_ok)
            (Packed53.rangeSplit 700
              (Packed53.rangeOne case5NBound_699_ok)
              (Packed53.rangeOne case5NBound_700_ok))))
        (Packed53.rangeSplit 704
          (Packed53.rangeSplit 702
            (Packed53.rangeOne case5NBound_701_ok)
            (Packed53.rangeSplit 703
              (Packed53.rangeOne case5NBound_702_ok)
              (Packed53.rangeOne case5NBound_703_ok)))
          (Packed53.rangeSplit 705
            (Packed53.rangeOne case5NBound_704_ok)
            (Packed53.rangeSplit 706
              (Packed53.rangeOne case5NBound_705_ok)
              (Packed53.rangeOne case5NBound_706_ok))))))
    (Packed53.rangeSplit 719
      (Packed53.rangeSplit 713
        (Packed53.rangeSplit 710
          (Packed53.rangeSplit 708
            (Packed53.rangeOne case5NBound_707_ok)
            (Packed53.rangeSplit 709
              (Packed53.rangeOne case5NBound_708_ok)
              (Packed53.rangeOne case5NBound_709_ok)))
          (Packed53.rangeSplit 711
            (Packed53.rangeOne case5NBound_710_ok)
            (Packed53.rangeSplit 712
              (Packed53.rangeOne case5NBound_711_ok)
              (Packed53.rangeOne case5NBound_712_ok))))
        (Packed53.rangeSplit 716
          (Packed53.rangeSplit 714
            (Packed53.rangeOne case5NBound_713_ok)
            (Packed53.rangeSplit 715
              (Packed53.rangeOne case5NBound_714_ok)
              (Packed53.rangeOne case5NBound_715_ok)))
          (Packed53.rangeSplit 717
            (Packed53.rangeOne case5NBound_716_ok)
            (Packed53.rangeSplit 718
              (Packed53.rangeOne case5NBound_717_ok)
              (Packed53.rangeOne case5NBound_718_ok)))))
      (Packed53.rangeSplit 725
        (Packed53.rangeSplit 722
          (Packed53.rangeSplit 720
            (Packed53.rangeOne case5NBound_719_ok)
            (Packed53.rangeSplit 721
              (Packed53.rangeOne case5NBound_720_ok)
              (Packed53.rangeOne case5NBound_721_ok)))
          (Packed53.rangeSplit 723
            (Packed53.rangeOne case5NBound_722_ok)
            (Packed53.rangeSplit 724
              (Packed53.rangeOne case5NBound_723_ok)
              (Packed53.rangeOne case5NBound_724_ok))))
        (Packed53.rangeSplit 728
          (Packed53.rangeSplit 726
            (Packed53.rangeOne case5NBound_725_ok)
            (Packed53.rangeSplit 727
              (Packed53.rangeOne case5NBound_726_ok)
              (Packed53.rangeOne case5NBound_727_ok)))
          (Packed53.rangeSplit 729
            (Packed53.rangeOne case5NBound_728_ok)
            (Packed53.rangeSplit 730
              (Packed53.rangeOne case5NBound_729_ok)
              (Packed53.rangeOne case5NBound_730_ok)))))))

theorem case5MRow_bind_c15 (i : ℕ) (h1 : 684 ≤ i) (h2 : i < 731) :
    case5MRows_15.getD (i - 684) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 707
    (Packed53.rangeSplit 695
      (Packed53.rangeSplit 689
        (Packed53.rangeSplit 686
          (Packed53.rangeSplit 685
            (Packed53.rangeOne case5MRow_684_bind)
            (Packed53.rangeOne case5MRow_685_bind))
          (Packed53.rangeSplit 687
            (Packed53.rangeOne case5MRow_686_bind)
            (Packed53.rangeSplit 688
              (Packed53.rangeOne case5MRow_687_bind)
              (Packed53.rangeOne case5MRow_688_bind))))
        (Packed53.rangeSplit 692
          (Packed53.rangeSplit 690
            (Packed53.rangeOne case5MRow_689_bind)
            (Packed53.rangeSplit 691
              (Packed53.rangeOne case5MRow_690_bind)
              (Packed53.rangeOne case5MRow_691_bind)))
          (Packed53.rangeSplit 693
            (Packed53.rangeOne case5MRow_692_bind)
            (Packed53.rangeSplit 694
              (Packed53.rangeOne case5MRow_693_bind)
              (Packed53.rangeOne case5MRow_694_bind)))))
      (Packed53.rangeSplit 701
        (Packed53.rangeSplit 698
          (Packed53.rangeSplit 696
            (Packed53.rangeOne case5MRow_695_bind)
            (Packed53.rangeSplit 697
              (Packed53.rangeOne case5MRow_696_bind)
              (Packed53.rangeOne case5MRow_697_bind)))
          (Packed53.rangeSplit 699
            (Packed53.rangeOne case5MRow_698_bind)
            (Packed53.rangeSplit 700
              (Packed53.rangeOne case5MRow_699_bind)
              (Packed53.rangeOne case5MRow_700_bind))))
        (Packed53.rangeSplit 704
          (Packed53.rangeSplit 702
            (Packed53.rangeOne case5MRow_701_bind)
            (Packed53.rangeSplit 703
              (Packed53.rangeOne case5MRow_702_bind)
              (Packed53.rangeOne case5MRow_703_bind)))
          (Packed53.rangeSplit 705
            (Packed53.rangeOne case5MRow_704_bind)
            (Packed53.rangeSplit 706
              (Packed53.rangeOne case5MRow_705_bind)
              (Packed53.rangeOne case5MRow_706_bind))))))
    (Packed53.rangeSplit 719
      (Packed53.rangeSplit 713
        (Packed53.rangeSplit 710
          (Packed53.rangeSplit 708
            (Packed53.rangeOne case5MRow_707_bind)
            (Packed53.rangeSplit 709
              (Packed53.rangeOne case5MRow_708_bind)
              (Packed53.rangeOne case5MRow_709_bind)))
          (Packed53.rangeSplit 711
            (Packed53.rangeOne case5MRow_710_bind)
            (Packed53.rangeSplit 712
              (Packed53.rangeOne case5MRow_711_bind)
              (Packed53.rangeOne case5MRow_712_bind))))
        (Packed53.rangeSplit 716
          (Packed53.rangeSplit 714
            (Packed53.rangeOne case5MRow_713_bind)
            (Packed53.rangeSplit 715
              (Packed53.rangeOne case5MRow_714_bind)
              (Packed53.rangeOne case5MRow_715_bind)))
          (Packed53.rangeSplit 717
            (Packed53.rangeOne case5MRow_716_bind)
            (Packed53.rangeSplit 718
              (Packed53.rangeOne case5MRow_717_bind)
              (Packed53.rangeOne case5MRow_718_bind)))))
      (Packed53.rangeSplit 725
        (Packed53.rangeSplit 722
          (Packed53.rangeSplit 720
            (Packed53.rangeOne case5MRow_719_bind)
            (Packed53.rangeSplit 721
              (Packed53.rangeOne case5MRow_720_bind)
              (Packed53.rangeOne case5MRow_721_bind)))
          (Packed53.rangeSplit 723
            (Packed53.rangeOne case5MRow_722_bind)
            (Packed53.rangeSplit 724
              (Packed53.rangeOne case5MRow_723_bind)
              (Packed53.rangeOne case5MRow_724_bind))))
        (Packed53.rangeSplit 728
          (Packed53.rangeSplit 726
            (Packed53.rangeOne case5MRow_725_bind)
            (Packed53.rangeSplit 727
              (Packed53.rangeOne case5MRow_726_bind)
              (Packed53.rangeOne case5MRow_727_bind)))
          (Packed53.rangeSplit 729
            (Packed53.rangeOne case5MRow_728_bind)
            (Packed53.rangeSplit 730
              (Packed53.rangeOne case5MRow_729_bind)
              (Packed53.rangeOne case5MRow_730_bind)))))))

theorem case5Row_ok_c15 (i : ℕ) (h1 : 684 ≤ i) (h2 : i < 731) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MRows_15.getD (i - 684) []) case5NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 707
    (Packed53.rangeSplit 695
      (Packed53.rangeSplit 689
        (Packed53.rangeSplit 686
          (Packed53.rangeSplit 685
            (Packed53.rangeOne case5Row_684_ok)
            (Packed53.rangeOne case5Row_685_ok))
          (Packed53.rangeSplit 687
            (Packed53.rangeOne case5Row_686_ok)
            (Packed53.rangeSplit 688
              (Packed53.rangeOne case5Row_687_ok)
              (Packed53.rangeOne case5Row_688_ok))))
        (Packed53.rangeSplit 692
          (Packed53.rangeSplit 690
            (Packed53.rangeOne case5Row_689_ok)
            (Packed53.rangeSplit 691
              (Packed53.rangeOne case5Row_690_ok)
              (Packed53.rangeOne case5Row_691_ok)))
          (Packed53.rangeSplit 693
            (Packed53.rangeOne case5Row_692_ok)
            (Packed53.rangeSplit 694
              (Packed53.rangeOne case5Row_693_ok)
              (Packed53.rangeOne case5Row_694_ok)))))
      (Packed53.rangeSplit 701
        (Packed53.rangeSplit 698
          (Packed53.rangeSplit 696
            (Packed53.rangeOne case5Row_695_ok)
            (Packed53.rangeSplit 697
              (Packed53.rangeOne case5Row_696_ok)
              (Packed53.rangeOne case5Row_697_ok)))
          (Packed53.rangeSplit 699
            (Packed53.rangeOne case5Row_698_ok)
            (Packed53.rangeSplit 700
              (Packed53.rangeOne case5Row_699_ok)
              (Packed53.rangeOne case5Row_700_ok))))
        (Packed53.rangeSplit 704
          (Packed53.rangeSplit 702
            (Packed53.rangeOne case5Row_701_ok)
            (Packed53.rangeSplit 703
              (Packed53.rangeOne case5Row_702_ok)
              (Packed53.rangeOne case5Row_703_ok)))
          (Packed53.rangeSplit 705
            (Packed53.rangeOne case5Row_704_ok)
            (Packed53.rangeSplit 706
              (Packed53.rangeOne case5Row_705_ok)
              (Packed53.rangeOne case5Row_706_ok))))))
    (Packed53.rangeSplit 719
      (Packed53.rangeSplit 713
        (Packed53.rangeSplit 710
          (Packed53.rangeSplit 708
            (Packed53.rangeOne case5Row_707_ok)
            (Packed53.rangeSplit 709
              (Packed53.rangeOne case5Row_708_ok)
              (Packed53.rangeOne case5Row_709_ok)))
          (Packed53.rangeSplit 711
            (Packed53.rangeOne case5Row_710_ok)
            (Packed53.rangeSplit 712
              (Packed53.rangeOne case5Row_711_ok)
              (Packed53.rangeOne case5Row_712_ok))))
        (Packed53.rangeSplit 716
          (Packed53.rangeSplit 714
            (Packed53.rangeOne case5Row_713_ok)
            (Packed53.rangeSplit 715
              (Packed53.rangeOne case5Row_714_ok)
              (Packed53.rangeOne case5Row_715_ok)))
          (Packed53.rangeSplit 717
            (Packed53.rangeOne case5Row_716_ok)
            (Packed53.rangeSplit 718
              (Packed53.rangeOne case5Row_717_ok)
              (Packed53.rangeOne case5Row_718_ok)))))
      (Packed53.rangeSplit 725
        (Packed53.rangeSplit 722
          (Packed53.rangeSplit 720
            (Packed53.rangeOne case5Row_719_ok)
            (Packed53.rangeSplit 721
              (Packed53.rangeOne case5Row_720_ok)
              (Packed53.rangeOne case5Row_721_ok)))
          (Packed53.rangeSplit 723
            (Packed53.rangeOne case5Row_722_ok)
            (Packed53.rangeSplit 724
              (Packed53.rangeOne case5Row_723_ok)
              (Packed53.rangeOne case5Row_724_ok))))
        (Packed53.rangeSplit 728
          (Packed53.rangeSplit 726
            (Packed53.rangeOne case5Row_725_ok)
            (Packed53.rangeSplit 727
              (Packed53.rangeOne case5Row_726_ok)
              (Packed53.rangeOne case5Row_727_ok)))
          (Packed53.rangeSplit 729
            (Packed53.rangeOne case5Row_728_ok)
            (Packed53.rangeSplit 730
              (Packed53.rangeOne case5Row_729_ok)
              (Packed53.rangeOne case5Row_730_ok)))))))

end Conjectures.Erdos.P931
