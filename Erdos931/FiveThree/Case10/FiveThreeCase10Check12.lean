module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case10.FiveThreeCase10NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case10MRow_720 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 720 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_720_bind : case10MRow_720 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 720 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_720_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 720 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_720_ok : checkLimbsB 32 4294967296 1009 1017 720 0 (spComb 0 case10MRow_720 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_721 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 721 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_721_bind : case10MRow_721 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 721 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_721_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 721 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_721_ok : checkLimbsB 32 4294967296 1009 1017 721 0 (spComb 0 case10MRow_721 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_722 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 722 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_722_bind : case10MRow_722 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 722 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_722_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 722 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_722_ok : checkLimbsB 32 4294967296 1009 1017 722 0 (spComb 0 case10MRow_722 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_723 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 723 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_723_bind : case10MRow_723 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 723 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_723_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 723 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_723_ok : checkLimbsB 32 4294967296 1009 1017 723 0 (spComb 0 case10MRow_723 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_724 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 724 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_724_bind : case10MRow_724 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 724 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_724_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 724 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_724_ok : checkLimbsB 32 4294967296 1009 1017 724 0 (spComb 0 case10MRow_724 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_725 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 725 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_725_bind : case10MRow_725 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 725 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_725_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 725 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_725_ok : checkLimbsB 32 4294967296 1009 1017 725 0 (spComb 0 case10MRow_725 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_726 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 726 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_726_bind : case10MRow_726 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 726 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_726_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 726 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_726_ok : checkLimbsB 32 4294967296 1009 1017 726 0 (spComb 0 case10MRow_726 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_727 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 727 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_727_bind : case10MRow_727 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 727 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_727_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 727 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_727_ok : checkLimbsB 32 4294967296 1009 1017 727 0 (spComb 0 case10MRow_727 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_728 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 728 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_728_bind : case10MRow_728 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 728 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_728_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 728 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_728_ok : checkLimbsB 32 4294967296 1009 1017 728 0 (spComb 0 case10MRow_728 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_729 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 729 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_729_bind : case10MRow_729 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 729 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_729_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 729 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_729_ok : checkLimbsB 32 4294967296 1009 1017 729 0 (spComb 0 case10MRow_729 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_730 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 730 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_730_bind : case10MRow_730 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 730 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_730_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 730 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_730_ok : checkLimbsB 32 4294967296 1009 1017 730 0 (spComb 0 case10MRow_730 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_731 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 731 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_731_bind : case10MRow_731 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 731 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_731_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 731 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_731_ok : checkLimbsB 32 4294967296 1009 1017 731 0 (spComb 0 case10MRow_731 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_732 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 732 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_732_bind : case10MRow_732 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 732 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_732_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 732 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_732_ok : checkLimbsB 32 4294967296 1009 1017 732 0 (spComb 0 case10MRow_732 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_733 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 733 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_733_bind : case10MRow_733 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 733 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_733_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 733 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_733_ok : checkLimbsB 32 4294967296 1009 1017 733 0 (spComb 0 case10MRow_733 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_734 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 734 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_734_bind : case10MRow_734 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 734 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_734_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 734 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_734_ok : checkLimbsB 32 4294967296 1009 1017 734 0 (spComb 0 case10MRow_734 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_735 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 735 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_735_bind : case10MRow_735 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 735 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_735_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 735 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_735_ok : checkLimbsB 32 4294967296 1009 1017 735 0 (spComb 0 case10MRow_735 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_736 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 736 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_736_bind : case10MRow_736 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 736 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_736_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 736 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_736_ok : checkLimbsB 32 4294967296 1009 1017 736 0 (spComb 0 case10MRow_736 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_737 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 737 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_737_bind : case10MRow_737 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 737 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_737_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 737 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_737_ok : checkLimbsB 32 4294967296 1009 1017 737 0 (spComb 0 case10MRow_737 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_738 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 738 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_738_bind : case10MRow_738 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 738 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_738_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 738 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_738_ok : checkLimbsB 32 4294967296 1009 1017 738 0 (spComb 0 case10MRow_738 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_739 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 739 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_739_bind : case10MRow_739 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 739 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_739_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 739 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_739_ok : checkLimbsB 32 4294967296 1009 1017 739 0 (spComb 0 case10MRow_739 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_740 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 740 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_740_bind : case10MRow_740 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 740 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_740_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 740 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_740_ok : checkLimbsB 32 4294967296 1009 1017 740 0 (spComb 0 case10MRow_740 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_741 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 741 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_741_bind : case10MRow_741 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 741 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_741_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 741 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_741_ok : checkLimbsB 32 4294967296 1009 1017 741 0 (spComb 0 case10MRow_741 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_742 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 742 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_742_bind : case10MRow_742 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 742 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_742_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 742 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_742_ok : checkLimbsB 32 4294967296 1009 1017 742 0 (spComb 0 case10MRow_742 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_743 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 743 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_743_bind : case10MRow_743 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 743 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_743_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 743 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_743_ok : checkLimbsB 32 4294967296 1009 1017 743 0 (spComb 0 case10MRow_743 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_744 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 744 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_744_bind : case10MRow_744 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 744 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_744_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 744 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_744_ok : checkLimbsB 32 4294967296 1009 1017 744 0 (spComb 0 case10MRow_744 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_745 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 745 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_745_bind : case10MRow_745 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 745 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_745_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 745 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_745_ok : checkLimbsB 32 4294967296 1009 1017 745 0 (spComb 0 case10MRow_745 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_746 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 746 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_746_bind : case10MRow_746 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 746 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_746_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 746 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_746_ok : checkLimbsB 32 4294967296 1009 1017 746 0 (spComb 0 case10MRow_746 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_747 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 747 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_747_bind : case10MRow_747 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 747 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_747_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 747 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_747_ok : checkLimbsB 32 4294967296 1009 1017 747 0 (spComb 0 case10MRow_747 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_748 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 748 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_748_bind : case10MRow_748 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 748 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_748_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 748 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_748_ok : checkLimbsB 32 4294967296 1009 1017 748 0 (spComb 0 case10MRow_748 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_749 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 749 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_749_bind : case10MRow_749 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 749 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_749_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 749 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_749_ok : checkLimbsB 32 4294967296 1009 1017 749 0 (spComb 0 case10MRow_749 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_750 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 750 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_750_bind : case10MRow_750 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 750 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_750_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 750 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_750_ok : checkLimbsB 32 4294967296 1009 1017 750 0 (spComb 0 case10MRow_750 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_751 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 751 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_751_bind : case10MRow_751 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 751 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_751_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 751 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_751_ok : checkLimbsB 32 4294967296 1009 1017 751 0 (spComb 0 case10MRow_751 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_752 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 752 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_752_bind : case10MRow_752 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 752 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_752_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 752 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_752_ok : checkLimbsB 32 4294967296 1009 1017 752 0 (spComb 0 case10MRow_752 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_753 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 753 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_753_bind : case10MRow_753 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 753 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_753_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 753 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_753_ok : checkLimbsB 32 4294967296 1009 1017 753 0 (spComb 0 case10MRow_753 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_754 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 754 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_754_bind : case10MRow_754 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 754 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_754_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 754 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_754_ok : checkLimbsB 32 4294967296 1009 1017 754 0 (spComb 0 case10MRow_754 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_755 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 755 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_755_bind : case10MRow_755 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 755 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_755_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 755 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_755_ok : checkLimbsB 32 4294967296 1009 1017 755 0 (spComb 0 case10MRow_755 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_756 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 756 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_756_bind : case10MRow_756 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 756 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_756_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 756 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_756_ok : checkLimbsB 32 4294967296 1009 1017 756 0 (spComb 0 case10MRow_756 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_757 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 757 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_757_bind : case10MRow_757 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 757 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_757_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 757 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_757_ok : checkLimbsB 32 4294967296 1009 1017 757 0 (spComb 0 case10MRow_757 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_758 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 758 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_758_bind : case10MRow_758 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 758 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_758_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 758 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_758_ok : checkLimbsB 32 4294967296 1009 1017 758 0 (spComb 0 case10MRow_758 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_759 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 759 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_759_bind : case10MRow_759 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 759 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_759_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 759 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_759_ok : checkLimbsB 32 4294967296 1009 1017 759 0 (spComb 0 case10MRow_759 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_760 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 760 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_760_bind : case10MRow_760 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 760 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_760_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 760 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_760_ok : checkLimbsB 32 4294967296 1009 1017 760 0 (spComb 0 case10MRow_760 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_761 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 761 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_761_bind : case10MRow_761 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 761 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_761_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 761 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_761_ok : checkLimbsB 32 4294967296 1009 1017 761 0 (spComb 0 case10MRow_761 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_762 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 762 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_762_bind : case10MRow_762 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 762 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_762_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 762 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_762_ok : checkLimbsB 32 4294967296 1009 1017 762 0 (spComb 0 case10MRow_762 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_763 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 763 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_763_bind : case10MRow_763 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 763 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_763_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 763 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_763_ok : checkLimbsB 32 4294967296 1009 1017 763 0 (spComb 0 case10MRow_763 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_764 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 764 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_764_bind : case10MRow_764 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 764 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_764_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 764 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_764_ok : checkLimbsB 32 4294967296 1009 1017 764 0 (spComb 0 case10MRow_764 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_765 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 765 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_765_bind : case10MRow_765 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 765 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_765_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 765 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_765_ok : checkLimbsB 32 4294967296 1009 1017 765 0 (spComb 0 case10MRow_765 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_766 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 766 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_766_bind : case10MRow_766 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 766 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_766_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 766 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_766_ok : checkLimbsB 32 4294967296 1009 1017 766 0 (spComb 0 case10MRow_766 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_767 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 767 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_767_bind : case10MRow_767 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 767 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_767_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 767 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_767_ok : checkLimbsB 32 4294967296 1009 1017 767 0 (spComb 0 case10MRow_767 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_768 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 768 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_768_bind : case10MRow_768 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 768 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_768_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 768 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_768_ok : checkLimbsB 32 4294967296 1009 1017 768 0 (spComb 0 case10MRow_768 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_769 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 769 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_769_bind : case10MRow_769 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 769 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_769_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 769 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_769_ok : checkLimbsB 32 4294967296 1009 1017 769 0 (spComb 0 case10MRow_769 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_770 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 770 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_770_bind : case10MRow_770 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 770 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_770_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 770 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_770_ok : checkLimbsB 32 4294967296 1009 1017 770 0 (spComb 0 case10MRow_770 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_771 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 771 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_771_bind : case10MRow_771 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 771 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_771_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 771 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_771_ok : checkLimbsB 32 4294967296 1009 1017 771 0 (spComb 0 case10MRow_771 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_772 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 772 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_772_bind : case10MRow_772 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 772 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_772_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 772 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_772_ok : checkLimbsB 32 4294967296 1009 1017 772 0 (spComb 0 case10MRow_772 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_773 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 773 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_773_bind : case10MRow_773 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 773 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_773_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 773 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_773_ok : checkLimbsB 32 4294967296 1009 1017 773 0 (spComb 0 case10MRow_773 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_774 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 774 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_774_bind : case10MRow_774 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 774 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_774_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 774 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_774_ok : checkLimbsB 32 4294967296 1009 1017 774 0 (spComb 0 case10MRow_774 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_775 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 775 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_775_bind : case10MRow_775 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 775 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_775_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 775 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_775_ok : checkLimbsB 32 4294967296 1009 1017 775 0 (spComb 0 case10MRow_775 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_776 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 776 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_776_bind : case10MRow_776 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 776 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_776_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 776 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_776_ok : checkLimbsB 32 4294967296 1009 1017 776 0 (spComb 0 case10MRow_776 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_777 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 777 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_777_bind : case10MRow_777 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 777 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_777_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 777 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_777_ok : checkLimbsB 32 4294967296 1009 1017 777 0 (spComb 0 case10MRow_777 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_778 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 778 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_778_bind : case10MRow_778 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 778 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_778_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 778 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_778_ok : checkLimbsB 32 4294967296 1009 1017 778 0 (spComb 0 case10MRow_778 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_779 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 779 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_779_bind : case10MRow_779 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 779 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_779_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 779 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_779_ok : checkLimbsB 32 4294967296 1009 1017 779 0 (spComb 0 case10MRow_779 case10NPacked) = true := case10Product (by decide +kernel)

end Conjectures.Erdos.P931
