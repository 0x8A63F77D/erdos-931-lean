module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_674 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 674 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_674_bind : case6MRow_674 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 674 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_674_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 674 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_674_ok : checkLimbsB 32 4294967296 1009 1601 674 0 (spComb 0 case6MRow_674 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_675 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 675 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_675_bind : case6MRow_675 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 675 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_675_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 675 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_675_ok : checkLimbsB 32 4294967296 1009 1601 675 0 (spComb 0 case6MRow_675 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_676 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 676 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_676_bind : case6MRow_676 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 676 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_676_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 676 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_676_ok : checkLimbsB 32 4294967296 1009 1601 676 0 (spComb 0 case6MRow_676 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_677 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 677 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_677_bind : case6MRow_677 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 677 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_677_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 677 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_677_ok : checkLimbsB 32 4294967296 1009 1601 677 0 (spComb 0 case6MRow_677 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_678 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 678 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_678_bind : case6MRow_678 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 678 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_678_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 678 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_678_ok : checkLimbsB 32 4294967296 1009 1601 678 0 (spComb 0 case6MRow_678 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_679 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 679 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_679_bind : case6MRow_679 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 679 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_679_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 679 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_679_ok : checkLimbsB 32 4294967296 1009 1601 679 0 (spComb 0 case6MRow_679 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_680 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 680 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_680_bind : case6MRow_680 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 680 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_680_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 680 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_680_ok : checkLimbsB 32 4294967296 1009 1601 680 0 (spComb 0 case6MRow_680 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_681 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 681 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_681_bind : case6MRow_681 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 681 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_681_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 681 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_681_ok : checkLimbsB 32 4294967296 1009 1601 681 0 (spComb 0 case6MRow_681 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_682 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 682 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_682_bind : case6MRow_682 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 682 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_682_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 682 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_682_ok : checkLimbsB 32 4294967296 1009 1601 682 0 (spComb 0 case6MRow_682 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_683 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 683 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_683_bind : case6MRow_683 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 683 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_683_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 683 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_683_ok : checkLimbsB 32 4294967296 1009 1601 683 0 (spComb 0 case6MRow_683 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_684 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 684 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_684_bind : case6MRow_684 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 684 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_684_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 684 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_684_ok : checkLimbsB 32 4294967296 1009 1601 684 0 (spComb 0 case6MRow_684 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_685 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 685 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_685_bind : case6MRow_685 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 685 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_685_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 685 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_685_ok : checkLimbsB 32 4294967296 1009 1601 685 0 (spComb 0 case6MRow_685 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_686 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 686 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_686_bind : case6MRow_686 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 686 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_686_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 686 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_686_ok : checkLimbsB 32 4294967296 1009 1601 686 0 (spComb 0 case6MRow_686 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_687 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 687 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_687_bind : case6MRow_687 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 687 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_687_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 687 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_687_ok : checkLimbsB 32 4294967296 1009 1601 687 0 (spComb 0 case6MRow_687 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_688 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 688 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_688_bind : case6MRow_688 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 688 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_688_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 688 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_688_ok : checkLimbsB 32 4294967296 1009 1601 688 0 (spComb 0 case6MRow_688 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_689 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 689 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_689_bind : case6MRow_689 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 689 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_689_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 689 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_689_ok : checkLimbsB 32 4294967296 1009 1601 689 0 (spComb 0 case6MRow_689 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_690 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 690 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_690_bind : case6MRow_690 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 690 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_690_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 690 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_690_ok : checkLimbsB 32 4294967296 1009 1601 690 0 (spComb 0 case6MRow_690 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_691 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 691 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_691_bind : case6MRow_691 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 691 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_691_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 691 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_691_ok : checkLimbsB 32 4294967296 1009 1601 691 0 (spComb 0 case6MRow_691 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_692 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 692 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_692_bind : case6MRow_692 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 692 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_692_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 692 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_692_ok : checkLimbsB 32 4294967296 1009 1601 692 0 (spComb 0 case6MRow_692 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_693 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 693 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_693_bind : case6MRow_693 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 693 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_693_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 693 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_693_ok : checkLimbsB 32 4294967296 1009 1601 693 0 (spComb 0 case6MRow_693 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_694 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 694 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_694_bind : case6MRow_694 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 694 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_694_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 694 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_694_ok : checkLimbsB 32 4294967296 1009 1601 694 0 (spComb 0 case6MRow_694 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_695 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 695 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_695_bind : case6MRow_695 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 695 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_695_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 695 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_695_ok : checkLimbsB 32 4294967296 1009 1601 695 0 (spComb 0 case6MRow_695 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_696 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 696 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_696_bind : case6MRow_696 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 696 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_696_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 696 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_696_ok : checkLimbsB 32 4294967296 1009 1601 696 0 (spComb 0 case6MRow_696 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_697 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 697 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_697_bind : case6MRow_697 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 697 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_697_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 697 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_697_ok : checkLimbsB 32 4294967296 1009 1601 697 0 (spComb 0 case6MRow_697 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_698 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 698 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_698_bind : case6MRow_698 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 698 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_698_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 698 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_698_ok : checkLimbsB 32 4294967296 1009 1601 698 0 (spComb 0 case6MRow_698 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_699 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 699 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_699_bind : case6MRow_699 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 699 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_699_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 699 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_699_ok : checkLimbsB 32 4294967296 1009 1601 699 0 (spComb 0 case6MRow_699 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_700 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 700 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_700_bind : case6MRow_700 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 700 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_700_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 700 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_700_ok : checkLimbsB 32 4294967296 1009 1601 700 0 (spComb 0 case6MRow_700 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_701 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 701 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_701_bind : case6MRow_701 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 701 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_701_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 701 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_701_ok : checkLimbsB 32 4294967296 1009 1601 701 0 (spComb 0 case6MRow_701 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_702 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 702 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_702_bind : case6MRow_702 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 702 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_702_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 702 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_702_ok : checkLimbsB 32 4294967296 1009 1601 702 0 (spComb 0 case6MRow_702 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_703 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 703 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_703_bind : case6MRow_703 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 703 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_703_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 703 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_703_ok : checkLimbsB 32 4294967296 1009 1601 703 0 (spComb 0 case6MRow_703 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_704 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 704 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_704_bind : case6MRow_704 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 704 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_704_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 704 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_704_ok : checkLimbsB 32 4294967296 1009 1601 704 0 (spComb 0 case6MRow_704 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_705 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 705 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_705_bind : case6MRow_705 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 705 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_705_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 705 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_705_ok : checkLimbsB 32 4294967296 1009 1601 705 0 (spComb 0 case6MRow_705 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_706 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 706 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_706_bind : case6MRow_706 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 706 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_706_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 706 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_706_ok : checkLimbsB 32 4294967296 1009 1601 706 0 (spComb 0 case6MRow_706 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_707 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 707 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_707_bind : case6MRow_707 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 707 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_707_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 707 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_707_ok : checkLimbsB 32 4294967296 1009 1601 707 0 (spComb 0 case6MRow_707 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_708 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 708 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_708_bind : case6MRow_708 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 708 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_708_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 708 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_708_ok : checkLimbsB 32 4294967296 1009 1601 708 0 (spComb 0 case6MRow_708 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_709 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 709 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_709_bind : case6MRow_709 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 709 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_709_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 709 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_709_ok : checkLimbsB 32 4294967296 1009 1601 709 0 (spComb 0 case6MRow_709 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_710 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 710 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_710_bind : case6MRow_710 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 710 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_710_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 710 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_710_ok : checkLimbsB 32 4294967296 1009 1601 710 0 (spComb 0 case6MRow_710 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_711 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 711 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_711_bind : case6MRow_711 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 711 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_711_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 711 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_711_ok : checkLimbsB 32 4294967296 1009 1601 711 0 (spComb 0 case6MRow_711 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_712 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 712 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_712_bind : case6MRow_712 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 712 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_712_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 712 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_712_ok : checkLimbsB 32 4294967296 1009 1601 712 0 (spComb 0 case6MRow_712 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_18 : List (List ℕ) := [
  case6MRow_674, case6MRow_675, case6MRow_676, case6MRow_677, case6MRow_678, case6MRow_679, case6MRow_680, case6MRow_681,
  case6MRow_682, case6MRow_683, case6MRow_684, case6MRow_685, case6MRow_686, case6MRow_687, case6MRow_688, case6MRow_689,
  case6MRow_690, case6MRow_691, case6MRow_692, case6MRow_693, case6MRow_694, case6MRow_695, case6MRow_696, case6MRow_697,
  case6MRow_698, case6MRow_699, case6MRow_700, case6MRow_701, case6MRow_702, case6MRow_703, case6MRow_704, case6MRow_705,
  case6MRow_706, case6MRow_707, case6MRow_708, case6MRow_709, case6MRow_710, case6MRow_711, case6MRow_712
]
theorem case6MRows_18_len : case6MRows_18.length = 39 := by simp only [case6MRows_18, List.length_cons, List.length_nil]

theorem case6NBound_c18 (i : ℕ) (h1 : 674 ≤ i) (h2 : i < 713) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 693
    (Packed53.rangeSplit 683
      (Packed53.rangeSplit 678
        (Packed53.rangeSplit 676
          (Packed53.rangeSplit 675
            (Packed53.rangeOne case6NBound_674_ok)
            (Packed53.rangeOne case6NBound_675_ok))
          (Packed53.rangeSplit 677
            (Packed53.rangeOne case6NBound_676_ok)
            (Packed53.rangeOne case6NBound_677_ok)))
        (Packed53.rangeSplit 680
          (Packed53.rangeSplit 679
            (Packed53.rangeOne case6NBound_678_ok)
            (Packed53.rangeOne case6NBound_679_ok))
          (Packed53.rangeSplit 681
            (Packed53.rangeOne case6NBound_680_ok)
            (Packed53.rangeSplit 682
              (Packed53.rangeOne case6NBound_681_ok)
              (Packed53.rangeOne case6NBound_682_ok)))))
      (Packed53.rangeSplit 688
        (Packed53.rangeSplit 685
          (Packed53.rangeSplit 684
            (Packed53.rangeOne case6NBound_683_ok)
            (Packed53.rangeOne case6NBound_684_ok))
          (Packed53.rangeSplit 686
            (Packed53.rangeOne case6NBound_685_ok)
            (Packed53.rangeSplit 687
              (Packed53.rangeOne case6NBound_686_ok)
              (Packed53.rangeOne case6NBound_687_ok))))
        (Packed53.rangeSplit 690
          (Packed53.rangeSplit 689
            (Packed53.rangeOne case6NBound_688_ok)
            (Packed53.rangeOne case6NBound_689_ok))
          (Packed53.rangeSplit 691
            (Packed53.rangeOne case6NBound_690_ok)
            (Packed53.rangeSplit 692
              (Packed53.rangeOne case6NBound_691_ok)
              (Packed53.rangeOne case6NBound_692_ok))))))
    (Packed53.rangeSplit 703
      (Packed53.rangeSplit 698
        (Packed53.rangeSplit 695
          (Packed53.rangeSplit 694
            (Packed53.rangeOne case6NBound_693_ok)
            (Packed53.rangeOne case6NBound_694_ok))
          (Packed53.rangeSplit 696
            (Packed53.rangeOne case6NBound_695_ok)
            (Packed53.rangeSplit 697
              (Packed53.rangeOne case6NBound_696_ok)
              (Packed53.rangeOne case6NBound_697_ok))))
        (Packed53.rangeSplit 700
          (Packed53.rangeSplit 699
            (Packed53.rangeOne case6NBound_698_ok)
            (Packed53.rangeOne case6NBound_699_ok))
          (Packed53.rangeSplit 701
            (Packed53.rangeOne case6NBound_700_ok)
            (Packed53.rangeSplit 702
              (Packed53.rangeOne case6NBound_701_ok)
              (Packed53.rangeOne case6NBound_702_ok)))))
      (Packed53.rangeSplit 708
        (Packed53.rangeSplit 705
          (Packed53.rangeSplit 704
            (Packed53.rangeOne case6NBound_703_ok)
            (Packed53.rangeOne case6NBound_704_ok))
          (Packed53.rangeSplit 706
            (Packed53.rangeOne case6NBound_705_ok)
            (Packed53.rangeSplit 707
              (Packed53.rangeOne case6NBound_706_ok)
              (Packed53.rangeOne case6NBound_707_ok))))
        (Packed53.rangeSplit 710
          (Packed53.rangeSplit 709
            (Packed53.rangeOne case6NBound_708_ok)
            (Packed53.rangeOne case6NBound_709_ok))
          (Packed53.rangeSplit 711
            (Packed53.rangeOne case6NBound_710_ok)
            (Packed53.rangeSplit 712
              (Packed53.rangeOne case6NBound_711_ok)
              (Packed53.rangeOne case6NBound_712_ok)))))))

theorem case6MRow_bind_c18 (i : ℕ) (h1 : 674 ≤ i) (h2 : i < 713) :
    case6MRows_18.getD (i - 674) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 693
    (Packed53.rangeSplit 683
      (Packed53.rangeSplit 678
        (Packed53.rangeSplit 676
          (Packed53.rangeSplit 675
            (Packed53.rangeOne case6MRow_674_bind)
            (Packed53.rangeOne case6MRow_675_bind))
          (Packed53.rangeSplit 677
            (Packed53.rangeOne case6MRow_676_bind)
            (Packed53.rangeOne case6MRow_677_bind)))
        (Packed53.rangeSplit 680
          (Packed53.rangeSplit 679
            (Packed53.rangeOne case6MRow_678_bind)
            (Packed53.rangeOne case6MRow_679_bind))
          (Packed53.rangeSplit 681
            (Packed53.rangeOne case6MRow_680_bind)
            (Packed53.rangeSplit 682
              (Packed53.rangeOne case6MRow_681_bind)
              (Packed53.rangeOne case6MRow_682_bind)))))
      (Packed53.rangeSplit 688
        (Packed53.rangeSplit 685
          (Packed53.rangeSplit 684
            (Packed53.rangeOne case6MRow_683_bind)
            (Packed53.rangeOne case6MRow_684_bind))
          (Packed53.rangeSplit 686
            (Packed53.rangeOne case6MRow_685_bind)
            (Packed53.rangeSplit 687
              (Packed53.rangeOne case6MRow_686_bind)
              (Packed53.rangeOne case6MRow_687_bind))))
        (Packed53.rangeSplit 690
          (Packed53.rangeSplit 689
            (Packed53.rangeOne case6MRow_688_bind)
            (Packed53.rangeOne case6MRow_689_bind))
          (Packed53.rangeSplit 691
            (Packed53.rangeOne case6MRow_690_bind)
            (Packed53.rangeSplit 692
              (Packed53.rangeOne case6MRow_691_bind)
              (Packed53.rangeOne case6MRow_692_bind))))))
    (Packed53.rangeSplit 703
      (Packed53.rangeSplit 698
        (Packed53.rangeSplit 695
          (Packed53.rangeSplit 694
            (Packed53.rangeOne case6MRow_693_bind)
            (Packed53.rangeOne case6MRow_694_bind))
          (Packed53.rangeSplit 696
            (Packed53.rangeOne case6MRow_695_bind)
            (Packed53.rangeSplit 697
              (Packed53.rangeOne case6MRow_696_bind)
              (Packed53.rangeOne case6MRow_697_bind))))
        (Packed53.rangeSplit 700
          (Packed53.rangeSplit 699
            (Packed53.rangeOne case6MRow_698_bind)
            (Packed53.rangeOne case6MRow_699_bind))
          (Packed53.rangeSplit 701
            (Packed53.rangeOne case6MRow_700_bind)
            (Packed53.rangeSplit 702
              (Packed53.rangeOne case6MRow_701_bind)
              (Packed53.rangeOne case6MRow_702_bind)))))
      (Packed53.rangeSplit 708
        (Packed53.rangeSplit 705
          (Packed53.rangeSplit 704
            (Packed53.rangeOne case6MRow_703_bind)
            (Packed53.rangeOne case6MRow_704_bind))
          (Packed53.rangeSplit 706
            (Packed53.rangeOne case6MRow_705_bind)
            (Packed53.rangeSplit 707
              (Packed53.rangeOne case6MRow_706_bind)
              (Packed53.rangeOne case6MRow_707_bind))))
        (Packed53.rangeSplit 710
          (Packed53.rangeSplit 709
            (Packed53.rangeOne case6MRow_708_bind)
            (Packed53.rangeOne case6MRow_709_bind))
          (Packed53.rangeSplit 711
            (Packed53.rangeOne case6MRow_710_bind)
            (Packed53.rangeSplit 712
              (Packed53.rangeOne case6MRow_711_bind)
              (Packed53.rangeOne case6MRow_712_bind)))))))

theorem case6Row_ok_c18 (i : ℕ) (h1 : 674 ≤ i) (h2 : i < 713) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_18.getD (i - 674) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 693
    (Packed53.rangeSplit 683
      (Packed53.rangeSplit 678
        (Packed53.rangeSplit 676
          (Packed53.rangeSplit 675
            (Packed53.rangeOne case6Row_674_ok)
            (Packed53.rangeOne case6Row_675_ok))
          (Packed53.rangeSplit 677
            (Packed53.rangeOne case6Row_676_ok)
            (Packed53.rangeOne case6Row_677_ok)))
        (Packed53.rangeSplit 680
          (Packed53.rangeSplit 679
            (Packed53.rangeOne case6Row_678_ok)
            (Packed53.rangeOne case6Row_679_ok))
          (Packed53.rangeSplit 681
            (Packed53.rangeOne case6Row_680_ok)
            (Packed53.rangeSplit 682
              (Packed53.rangeOne case6Row_681_ok)
              (Packed53.rangeOne case6Row_682_ok)))))
      (Packed53.rangeSplit 688
        (Packed53.rangeSplit 685
          (Packed53.rangeSplit 684
            (Packed53.rangeOne case6Row_683_ok)
            (Packed53.rangeOne case6Row_684_ok))
          (Packed53.rangeSplit 686
            (Packed53.rangeOne case6Row_685_ok)
            (Packed53.rangeSplit 687
              (Packed53.rangeOne case6Row_686_ok)
              (Packed53.rangeOne case6Row_687_ok))))
        (Packed53.rangeSplit 690
          (Packed53.rangeSplit 689
            (Packed53.rangeOne case6Row_688_ok)
            (Packed53.rangeOne case6Row_689_ok))
          (Packed53.rangeSplit 691
            (Packed53.rangeOne case6Row_690_ok)
            (Packed53.rangeSplit 692
              (Packed53.rangeOne case6Row_691_ok)
              (Packed53.rangeOne case6Row_692_ok))))))
    (Packed53.rangeSplit 703
      (Packed53.rangeSplit 698
        (Packed53.rangeSplit 695
          (Packed53.rangeSplit 694
            (Packed53.rangeOne case6Row_693_ok)
            (Packed53.rangeOne case6Row_694_ok))
          (Packed53.rangeSplit 696
            (Packed53.rangeOne case6Row_695_ok)
            (Packed53.rangeSplit 697
              (Packed53.rangeOne case6Row_696_ok)
              (Packed53.rangeOne case6Row_697_ok))))
        (Packed53.rangeSplit 700
          (Packed53.rangeSplit 699
            (Packed53.rangeOne case6Row_698_ok)
            (Packed53.rangeOne case6Row_699_ok))
          (Packed53.rangeSplit 701
            (Packed53.rangeOne case6Row_700_ok)
            (Packed53.rangeSplit 702
              (Packed53.rangeOne case6Row_701_ok)
              (Packed53.rangeOne case6Row_702_ok)))))
      (Packed53.rangeSplit 708
        (Packed53.rangeSplit 705
          (Packed53.rangeSplit 704
            (Packed53.rangeOne case6Row_703_ok)
            (Packed53.rangeOne case6Row_704_ok))
          (Packed53.rangeSplit 706
            (Packed53.rangeOne case6Row_705_ok)
            (Packed53.rangeSplit 707
              (Packed53.rangeOne case6Row_706_ok)
              (Packed53.rangeOne case6Row_707_ok))))
        (Packed53.rangeSplit 710
          (Packed53.rangeSplit 709
            (Packed53.rangeOne case6Row_708_ok)
            (Packed53.rangeOne case6Row_709_ok))
          (Packed53.rangeSplit 711
            (Packed53.rangeOne case6Row_710_ok)
            (Packed53.rangeSplit 712
              (Packed53.rangeOne case6Row_711_ok)
              (Packed53.rangeOne case6Row_712_ok)))))))

end Conjectures.Erdos.P931
