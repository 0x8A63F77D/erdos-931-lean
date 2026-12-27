module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_672 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 672 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_672_bind : case7MRow_672 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 672 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_672_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 672 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_672_ok : checkLimbsB 32 4294967296 1009 1601 672 0 (spComb 0 case7MRow_672 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_673 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 673 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_673_bind : case7MRow_673 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 673 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_673_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 673 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_673_ok : checkLimbsB 32 4294967296 1009 1601 673 0 (spComb 0 case7MRow_673 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_674 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 674 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_674_bind : case7MRow_674 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 674 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_674_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 674 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_674_ok : checkLimbsB 32 4294967296 1009 1601 674 0 (spComb 0 case7MRow_674 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_675 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 675 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_675_bind : case7MRow_675 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 675 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_675_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 675 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_675_ok : checkLimbsB 32 4294967296 1009 1601 675 0 (spComb 0 case7MRow_675 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_676 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 676 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_676_bind : case7MRow_676 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 676 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_676_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 676 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_676_ok : checkLimbsB 32 4294967296 1009 1601 676 0 (spComb 0 case7MRow_676 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_677 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 677 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_677_bind : case7MRow_677 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 677 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_677_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 677 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_677_ok : checkLimbsB 32 4294967296 1009 1601 677 0 (spComb 0 case7MRow_677 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_678 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 678 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_678_bind : case7MRow_678 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 678 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_678_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 678 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_678_ok : checkLimbsB 32 4294967296 1009 1601 678 0 (spComb 0 case7MRow_678 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_679 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 679 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_679_bind : case7MRow_679 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 679 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_679_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 679 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_679_ok : checkLimbsB 32 4294967296 1009 1601 679 0 (spComb 0 case7MRow_679 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_680 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 680 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_680_bind : case7MRow_680 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 680 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_680_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 680 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_680_ok : checkLimbsB 32 4294967296 1009 1601 680 0 (spComb 0 case7MRow_680 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_681 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 681 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_681_bind : case7MRow_681 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 681 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_681_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 681 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_681_ok : checkLimbsB 32 4294967296 1009 1601 681 0 (spComb 0 case7MRow_681 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_682 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 682 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_682_bind : case7MRow_682 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 682 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_682_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 682 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_682_ok : checkLimbsB 32 4294967296 1009 1601 682 0 (spComb 0 case7MRow_682 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_683 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 683 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_683_bind : case7MRow_683 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 683 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_683_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 683 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_683_ok : checkLimbsB 32 4294967296 1009 1601 683 0 (spComb 0 case7MRow_683 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_684 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 684 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_684_bind : case7MRow_684 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 684 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_684_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 684 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_684_ok : checkLimbsB 32 4294967296 1009 1601 684 0 (spComb 0 case7MRow_684 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_685 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 685 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_685_bind : case7MRow_685 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 685 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_685_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 685 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_685_ok : checkLimbsB 32 4294967296 1009 1601 685 0 (spComb 0 case7MRow_685 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_686 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 686 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_686_bind : case7MRow_686 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 686 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_686_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 686 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_686_ok : checkLimbsB 32 4294967296 1009 1601 686 0 (spComb 0 case7MRow_686 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_687 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 687 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_687_bind : case7MRow_687 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 687 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_687_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 687 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_687_ok : checkLimbsB 32 4294967296 1009 1601 687 0 (spComb 0 case7MRow_687 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_688 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 688 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_688_bind : case7MRow_688 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 688 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_688_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 688 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_688_ok : checkLimbsB 32 4294967296 1009 1601 688 0 (spComb 0 case7MRow_688 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_689 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 689 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_689_bind : case7MRow_689 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 689 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_689_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 689 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_689_ok : checkLimbsB 32 4294967296 1009 1601 689 0 (spComb 0 case7MRow_689 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_690 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 690 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_690_bind : case7MRow_690 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 690 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_690_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 690 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_690_ok : checkLimbsB 32 4294967296 1009 1601 690 0 (spComb 0 case7MRow_690 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_691 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 691 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_691_bind : case7MRow_691 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 691 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_691_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 691 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_691_ok : checkLimbsB 32 4294967296 1009 1601 691 0 (spComb 0 case7MRow_691 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_692 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 692 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_692_bind : case7MRow_692 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 692 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_692_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 692 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_692_ok : checkLimbsB 32 4294967296 1009 1601 692 0 (spComb 0 case7MRow_692 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_693 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 693 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_693_bind : case7MRow_693 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 693 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_693_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 693 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_693_ok : checkLimbsB 32 4294967296 1009 1601 693 0 (spComb 0 case7MRow_693 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_694 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 694 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_694_bind : case7MRow_694 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 694 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_694_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 694 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_694_ok : checkLimbsB 32 4294967296 1009 1601 694 0 (spComb 0 case7MRow_694 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_695 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 695 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_695_bind : case7MRow_695 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 695 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_695_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 695 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_695_ok : checkLimbsB 32 4294967296 1009 1601 695 0 (spComb 0 case7MRow_695 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_696 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 696 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_696_bind : case7MRow_696 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 696 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_696_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 696 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_696_ok : checkLimbsB 32 4294967296 1009 1601 696 0 (spComb 0 case7MRow_696 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_697 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 697 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_697_bind : case7MRow_697 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 697 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_697_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 697 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_697_ok : checkLimbsB 32 4294967296 1009 1601 697 0 (spComb 0 case7MRow_697 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_698 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 698 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_698_bind : case7MRow_698 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 698 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_698_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 698 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_698_ok : checkLimbsB 32 4294967296 1009 1601 698 0 (spComb 0 case7MRow_698 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_699 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 699 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_699_bind : case7MRow_699 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 699 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_699_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 699 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_699_ok : checkLimbsB 32 4294967296 1009 1601 699 0 (spComb 0 case7MRow_699 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_700 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 700 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_700_bind : case7MRow_700 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 700 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_700_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 700 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_700_ok : checkLimbsB 32 4294967296 1009 1601 700 0 (spComb 0 case7MRow_700 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_701 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 701 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_701_bind : case7MRow_701 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 701 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_701_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 701 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_701_ok : checkLimbsB 32 4294967296 1009 1601 701 0 (spComb 0 case7MRow_701 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_702 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 702 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_702_bind : case7MRow_702 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 702 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_702_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 702 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_702_ok : checkLimbsB 32 4294967296 1009 1601 702 0 (spComb 0 case7MRow_702 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_703 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 703 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_703_bind : case7MRow_703 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 703 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_703_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 703 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_703_ok : checkLimbsB 32 4294967296 1009 1601 703 0 (spComb 0 case7MRow_703 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_704 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 704 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_704_bind : case7MRow_704 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 704 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_704_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 704 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_704_ok : checkLimbsB 32 4294967296 1009 1601 704 0 (spComb 0 case7MRow_704 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_705 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 705 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_705_bind : case7MRow_705 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 705 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_705_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 705 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_705_ok : checkLimbsB 32 4294967296 1009 1601 705 0 (spComb 0 case7MRow_705 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_706 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 706 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_706_bind : case7MRow_706 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 706 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_706_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 706 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_706_ok : checkLimbsB 32 4294967296 1009 1601 706 0 (spComb 0 case7MRow_706 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_707 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 707 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_707_bind : case7MRow_707 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 707 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_707_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 707 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_707_ok : checkLimbsB 32 4294967296 1009 1601 707 0 (spComb 0 case7MRow_707 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_708 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 708 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_708_bind : case7MRow_708 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 708 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_708_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 708 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_708_ok : checkLimbsB 32 4294967296 1009 1601 708 0 (spComb 0 case7MRow_708 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_709 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 709 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_709_bind : case7MRow_709 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 709 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_709_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 709 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_709_ok : checkLimbsB 32 4294967296 1009 1601 709 0 (spComb 0 case7MRow_709 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_710 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 710 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_710_bind : case7MRow_710 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 710 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_710_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 710 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_710_ok : checkLimbsB 32 4294967296 1009 1601 710 0 (spComb 0 case7MRow_710 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_18 : List (List ℕ) := [
  case7MRow_672, case7MRow_673, case7MRow_674, case7MRow_675, case7MRow_676, case7MRow_677, case7MRow_678, case7MRow_679,
  case7MRow_680, case7MRow_681, case7MRow_682, case7MRow_683, case7MRow_684, case7MRow_685, case7MRow_686, case7MRow_687,
  case7MRow_688, case7MRow_689, case7MRow_690, case7MRow_691, case7MRow_692, case7MRow_693, case7MRow_694, case7MRow_695,
  case7MRow_696, case7MRow_697, case7MRow_698, case7MRow_699, case7MRow_700, case7MRow_701, case7MRow_702, case7MRow_703,
  case7MRow_704, case7MRow_705, case7MRow_706, case7MRow_707, case7MRow_708, case7MRow_709, case7MRow_710
]
theorem case7MRows_18_len : case7MRows_18.length = 39 := by simp only [case7MRows_18, List.length_cons, List.length_nil]

theorem case7NBound_c18 (i : ℕ) (h1 : 672 ≤ i) (h2 : i < 711) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 691
    (Packed53.rangeSplit 681
      (Packed53.rangeSplit 676
        (Packed53.rangeSplit 674
          (Packed53.rangeSplit 673
            (Packed53.rangeOne case7NBound_672_ok)
            (Packed53.rangeOne case7NBound_673_ok))
          (Packed53.rangeSplit 675
            (Packed53.rangeOne case7NBound_674_ok)
            (Packed53.rangeOne case7NBound_675_ok)))
        (Packed53.rangeSplit 678
          (Packed53.rangeSplit 677
            (Packed53.rangeOne case7NBound_676_ok)
            (Packed53.rangeOne case7NBound_677_ok))
          (Packed53.rangeSplit 679
            (Packed53.rangeOne case7NBound_678_ok)
            (Packed53.rangeSplit 680
              (Packed53.rangeOne case7NBound_679_ok)
              (Packed53.rangeOne case7NBound_680_ok)))))
      (Packed53.rangeSplit 686
        (Packed53.rangeSplit 683
          (Packed53.rangeSplit 682
            (Packed53.rangeOne case7NBound_681_ok)
            (Packed53.rangeOne case7NBound_682_ok))
          (Packed53.rangeSplit 684
            (Packed53.rangeOne case7NBound_683_ok)
            (Packed53.rangeSplit 685
              (Packed53.rangeOne case7NBound_684_ok)
              (Packed53.rangeOne case7NBound_685_ok))))
        (Packed53.rangeSplit 688
          (Packed53.rangeSplit 687
            (Packed53.rangeOne case7NBound_686_ok)
            (Packed53.rangeOne case7NBound_687_ok))
          (Packed53.rangeSplit 689
            (Packed53.rangeOne case7NBound_688_ok)
            (Packed53.rangeSplit 690
              (Packed53.rangeOne case7NBound_689_ok)
              (Packed53.rangeOne case7NBound_690_ok))))))
    (Packed53.rangeSplit 701
      (Packed53.rangeSplit 696
        (Packed53.rangeSplit 693
          (Packed53.rangeSplit 692
            (Packed53.rangeOne case7NBound_691_ok)
            (Packed53.rangeOne case7NBound_692_ok))
          (Packed53.rangeSplit 694
            (Packed53.rangeOne case7NBound_693_ok)
            (Packed53.rangeSplit 695
              (Packed53.rangeOne case7NBound_694_ok)
              (Packed53.rangeOne case7NBound_695_ok))))
        (Packed53.rangeSplit 698
          (Packed53.rangeSplit 697
            (Packed53.rangeOne case7NBound_696_ok)
            (Packed53.rangeOne case7NBound_697_ok))
          (Packed53.rangeSplit 699
            (Packed53.rangeOne case7NBound_698_ok)
            (Packed53.rangeSplit 700
              (Packed53.rangeOne case7NBound_699_ok)
              (Packed53.rangeOne case7NBound_700_ok)))))
      (Packed53.rangeSplit 706
        (Packed53.rangeSplit 703
          (Packed53.rangeSplit 702
            (Packed53.rangeOne case7NBound_701_ok)
            (Packed53.rangeOne case7NBound_702_ok))
          (Packed53.rangeSplit 704
            (Packed53.rangeOne case7NBound_703_ok)
            (Packed53.rangeSplit 705
              (Packed53.rangeOne case7NBound_704_ok)
              (Packed53.rangeOne case7NBound_705_ok))))
        (Packed53.rangeSplit 708
          (Packed53.rangeSplit 707
            (Packed53.rangeOne case7NBound_706_ok)
            (Packed53.rangeOne case7NBound_707_ok))
          (Packed53.rangeSplit 709
            (Packed53.rangeOne case7NBound_708_ok)
            (Packed53.rangeSplit 710
              (Packed53.rangeOne case7NBound_709_ok)
              (Packed53.rangeOne case7NBound_710_ok)))))))

theorem case7MRow_bind_c18 (i : ℕ) (h1 : 672 ≤ i) (h2 : i < 711) :
    case7MRows_18.getD (i - 672) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 691
    (Packed53.rangeSplit 681
      (Packed53.rangeSplit 676
        (Packed53.rangeSplit 674
          (Packed53.rangeSplit 673
            (Packed53.rangeOne case7MRow_672_bind)
            (Packed53.rangeOne case7MRow_673_bind))
          (Packed53.rangeSplit 675
            (Packed53.rangeOne case7MRow_674_bind)
            (Packed53.rangeOne case7MRow_675_bind)))
        (Packed53.rangeSplit 678
          (Packed53.rangeSplit 677
            (Packed53.rangeOne case7MRow_676_bind)
            (Packed53.rangeOne case7MRow_677_bind))
          (Packed53.rangeSplit 679
            (Packed53.rangeOne case7MRow_678_bind)
            (Packed53.rangeSplit 680
              (Packed53.rangeOne case7MRow_679_bind)
              (Packed53.rangeOne case7MRow_680_bind)))))
      (Packed53.rangeSplit 686
        (Packed53.rangeSplit 683
          (Packed53.rangeSplit 682
            (Packed53.rangeOne case7MRow_681_bind)
            (Packed53.rangeOne case7MRow_682_bind))
          (Packed53.rangeSplit 684
            (Packed53.rangeOne case7MRow_683_bind)
            (Packed53.rangeSplit 685
              (Packed53.rangeOne case7MRow_684_bind)
              (Packed53.rangeOne case7MRow_685_bind))))
        (Packed53.rangeSplit 688
          (Packed53.rangeSplit 687
            (Packed53.rangeOne case7MRow_686_bind)
            (Packed53.rangeOne case7MRow_687_bind))
          (Packed53.rangeSplit 689
            (Packed53.rangeOne case7MRow_688_bind)
            (Packed53.rangeSplit 690
              (Packed53.rangeOne case7MRow_689_bind)
              (Packed53.rangeOne case7MRow_690_bind))))))
    (Packed53.rangeSplit 701
      (Packed53.rangeSplit 696
        (Packed53.rangeSplit 693
          (Packed53.rangeSplit 692
            (Packed53.rangeOne case7MRow_691_bind)
            (Packed53.rangeOne case7MRow_692_bind))
          (Packed53.rangeSplit 694
            (Packed53.rangeOne case7MRow_693_bind)
            (Packed53.rangeSplit 695
              (Packed53.rangeOne case7MRow_694_bind)
              (Packed53.rangeOne case7MRow_695_bind))))
        (Packed53.rangeSplit 698
          (Packed53.rangeSplit 697
            (Packed53.rangeOne case7MRow_696_bind)
            (Packed53.rangeOne case7MRow_697_bind))
          (Packed53.rangeSplit 699
            (Packed53.rangeOne case7MRow_698_bind)
            (Packed53.rangeSplit 700
              (Packed53.rangeOne case7MRow_699_bind)
              (Packed53.rangeOne case7MRow_700_bind)))))
      (Packed53.rangeSplit 706
        (Packed53.rangeSplit 703
          (Packed53.rangeSplit 702
            (Packed53.rangeOne case7MRow_701_bind)
            (Packed53.rangeOne case7MRow_702_bind))
          (Packed53.rangeSplit 704
            (Packed53.rangeOne case7MRow_703_bind)
            (Packed53.rangeSplit 705
              (Packed53.rangeOne case7MRow_704_bind)
              (Packed53.rangeOne case7MRow_705_bind))))
        (Packed53.rangeSplit 708
          (Packed53.rangeSplit 707
            (Packed53.rangeOne case7MRow_706_bind)
            (Packed53.rangeOne case7MRow_707_bind))
          (Packed53.rangeSplit 709
            (Packed53.rangeOne case7MRow_708_bind)
            (Packed53.rangeSplit 710
              (Packed53.rangeOne case7MRow_709_bind)
              (Packed53.rangeOne case7MRow_710_bind)))))))

theorem case7Row_ok_c18 (i : ℕ) (h1 : 672 ≤ i) (h2 : i < 711) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_18.getD (i - 672) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 691
    (Packed53.rangeSplit 681
      (Packed53.rangeSplit 676
        (Packed53.rangeSplit 674
          (Packed53.rangeSplit 673
            (Packed53.rangeOne case7Row_672_ok)
            (Packed53.rangeOne case7Row_673_ok))
          (Packed53.rangeSplit 675
            (Packed53.rangeOne case7Row_674_ok)
            (Packed53.rangeOne case7Row_675_ok)))
        (Packed53.rangeSplit 678
          (Packed53.rangeSplit 677
            (Packed53.rangeOne case7Row_676_ok)
            (Packed53.rangeOne case7Row_677_ok))
          (Packed53.rangeSplit 679
            (Packed53.rangeOne case7Row_678_ok)
            (Packed53.rangeSplit 680
              (Packed53.rangeOne case7Row_679_ok)
              (Packed53.rangeOne case7Row_680_ok)))))
      (Packed53.rangeSplit 686
        (Packed53.rangeSplit 683
          (Packed53.rangeSplit 682
            (Packed53.rangeOne case7Row_681_ok)
            (Packed53.rangeOne case7Row_682_ok))
          (Packed53.rangeSplit 684
            (Packed53.rangeOne case7Row_683_ok)
            (Packed53.rangeSplit 685
              (Packed53.rangeOne case7Row_684_ok)
              (Packed53.rangeOne case7Row_685_ok))))
        (Packed53.rangeSplit 688
          (Packed53.rangeSplit 687
            (Packed53.rangeOne case7Row_686_ok)
            (Packed53.rangeOne case7Row_687_ok))
          (Packed53.rangeSplit 689
            (Packed53.rangeOne case7Row_688_ok)
            (Packed53.rangeSplit 690
              (Packed53.rangeOne case7Row_689_ok)
              (Packed53.rangeOne case7Row_690_ok))))))
    (Packed53.rangeSplit 701
      (Packed53.rangeSplit 696
        (Packed53.rangeSplit 693
          (Packed53.rangeSplit 692
            (Packed53.rangeOne case7Row_691_ok)
            (Packed53.rangeOne case7Row_692_ok))
          (Packed53.rangeSplit 694
            (Packed53.rangeOne case7Row_693_ok)
            (Packed53.rangeSplit 695
              (Packed53.rangeOne case7Row_694_ok)
              (Packed53.rangeOne case7Row_695_ok))))
        (Packed53.rangeSplit 698
          (Packed53.rangeSplit 697
            (Packed53.rangeOne case7Row_696_ok)
            (Packed53.rangeOne case7Row_697_ok))
          (Packed53.rangeSplit 699
            (Packed53.rangeOne case7Row_698_ok)
            (Packed53.rangeSplit 700
              (Packed53.rangeOne case7Row_699_ok)
              (Packed53.rangeOne case7Row_700_ok)))))
      (Packed53.rangeSplit 706
        (Packed53.rangeSplit 703
          (Packed53.rangeSplit 702
            (Packed53.rangeOne case7Row_701_ok)
            (Packed53.rangeOne case7Row_702_ok))
          (Packed53.rangeSplit 704
            (Packed53.rangeOne case7Row_703_ok)
            (Packed53.rangeSplit 705
              (Packed53.rangeOne case7Row_704_ok)
              (Packed53.rangeOne case7Row_705_ok))))
        (Packed53.rangeSplit 708
          (Packed53.rangeSplit 707
            (Packed53.rangeOne case7Row_706_ok)
            (Packed53.rangeOne case7Row_707_ok))
          (Packed53.rangeSplit 709
            (Packed53.rangeOne case7Row_708_ok)
            (Packed53.rangeSplit 710
              (Packed53.rangeOne case7Row_709_ok)
              (Packed53.rangeOne case7Row_710_ok)))))))

end Conjectures.Erdos.P931
