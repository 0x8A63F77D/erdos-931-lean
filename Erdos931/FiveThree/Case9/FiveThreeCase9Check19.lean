module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_731 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 731 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_731_bind : case9MRow_731 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 731 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_731_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 731 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_731_ok : checkLimbsB 32 4294967296 1009 1919 731 0 (spComb 0 case9MRow_731 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_732 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 732 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_732_bind : case9MRow_732 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 732 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_732_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 732 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_732_ok : checkLimbsB 32 4294967296 1009 1919 732 0 (spComb 0 case9MRow_732 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_733 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 733 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_733_bind : case9MRow_733 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 733 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_733_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 733 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_733_ok : checkLimbsB 32 4294967296 1009 1919 733 0 (spComb 0 case9MRow_733 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_734 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 734 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_734_bind : case9MRow_734 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 734 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_734_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 734 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_734_ok : checkLimbsB 32 4294967296 1009 1919 734 0 (spComb 0 case9MRow_734 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_735 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 735 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_735_bind : case9MRow_735 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 735 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_735_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 735 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_735_ok : checkLimbsB 32 4294967296 1009 1919 735 0 (spComb 0 case9MRow_735 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_736 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 736 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_736_bind : case9MRow_736 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 736 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_736_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 736 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_736_ok : checkLimbsB 32 4294967296 1009 1919 736 0 (spComb 0 case9MRow_736 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_737 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 737 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_737_bind : case9MRow_737 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 737 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_737_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 737 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_737_ok : checkLimbsB 32 4294967296 1009 1919 737 0 (spComb 0 case9MRow_737 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_738 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 738 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_738_bind : case9MRow_738 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 738 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_738_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 738 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_738_ok : checkLimbsB 32 4294967296 1009 1919 738 0 (spComb 0 case9MRow_738 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_739 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 739 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_739_bind : case9MRow_739 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 739 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_739_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 739 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_739_ok : checkLimbsB 32 4294967296 1009 1919 739 0 (spComb 0 case9MRow_739 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_740 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 740 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_740_bind : case9MRow_740 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 740 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_740_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 740 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_740_ok : checkLimbsB 32 4294967296 1009 1919 740 0 (spComb 0 case9MRow_740 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_741 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 741 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_741_bind : case9MRow_741 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 741 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_741_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 741 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_741_ok : checkLimbsB 32 4294967296 1009 1919 741 0 (spComb 0 case9MRow_741 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_742 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 742 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_742_bind : case9MRow_742 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 742 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_742_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 742 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_742_ok : checkLimbsB 32 4294967296 1009 1919 742 0 (spComb 0 case9MRow_742 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_743 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 743 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_743_bind : case9MRow_743 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 743 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_743_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 743 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_743_ok : checkLimbsB 32 4294967296 1009 1919 743 0 (spComb 0 case9MRow_743 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_744 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 744 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_744_bind : case9MRow_744 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 744 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_744_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 744 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_744_ok : checkLimbsB 32 4294967296 1009 1919 744 0 (spComb 0 case9MRow_744 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_745 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 745 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_745_bind : case9MRow_745 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 745 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_745_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 745 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_745_ok : checkLimbsB 32 4294967296 1009 1919 745 0 (spComb 0 case9MRow_745 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_746 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 746 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_746_bind : case9MRow_746 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 746 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_746_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 746 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_746_ok : checkLimbsB 32 4294967296 1009 1919 746 0 (spComb 0 case9MRow_746 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_747 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 747 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_747_bind : case9MRow_747 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 747 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_747_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 747 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_747_ok : checkLimbsB 32 4294967296 1009 1919 747 0 (spComb 0 case9MRow_747 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_748 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 748 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_748_bind : case9MRow_748 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 748 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_748_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 748 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_748_ok : checkLimbsB 32 4294967296 1009 1919 748 0 (spComb 0 case9MRow_748 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_749 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 749 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_749_bind : case9MRow_749 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 749 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_749_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 749 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_749_ok : checkLimbsB 32 4294967296 1009 1919 749 0 (spComb 0 case9MRow_749 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_750 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 750 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_750_bind : case9MRow_750 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 750 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_750_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 750 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_750_ok : checkLimbsB 32 4294967296 1009 1919 750 0 (spComb 0 case9MRow_750 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_751 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 751 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_751_bind : case9MRow_751 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 751 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_751_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 751 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_751_ok : checkLimbsB 32 4294967296 1009 1919 751 0 (spComb 0 case9MRow_751 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_752 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 752 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_752_bind : case9MRow_752 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 752 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_752_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 752 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_752_ok : checkLimbsB 32 4294967296 1009 1919 752 0 (spComb 0 case9MRow_752 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_753 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 753 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_753_bind : case9MRow_753 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 753 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_753_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 753 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_753_ok : checkLimbsB 32 4294967296 1009 1919 753 0 (spComb 0 case9MRow_753 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_754 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 754 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_754_bind : case9MRow_754 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 754 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_754_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 754 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_754_ok : checkLimbsB 32 4294967296 1009 1919 754 0 (spComb 0 case9MRow_754 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_755 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 755 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_755_bind : case9MRow_755 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 755 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_755_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 755 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_755_ok : checkLimbsB 32 4294967296 1009 1919 755 0 (spComb 0 case9MRow_755 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_756 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 756 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_756_bind : case9MRow_756 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 756 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_756_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 756 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_756_ok : checkLimbsB 32 4294967296 1009 1919 756 0 (spComb 0 case9MRow_756 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_757 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 757 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_757_bind : case9MRow_757 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 757 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_757_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 757 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_757_ok : checkLimbsB 32 4294967296 1009 1919 757 0 (spComb 0 case9MRow_757 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_758 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 758 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_758_bind : case9MRow_758 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 758 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_758_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 758 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_758_ok : checkLimbsB 32 4294967296 1009 1919 758 0 (spComb 0 case9MRow_758 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_759 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 759 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_759_bind : case9MRow_759 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 759 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_759_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 759 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_759_ok : checkLimbsB 32 4294967296 1009 1919 759 0 (spComb 0 case9MRow_759 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_760 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 760 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_760_bind : case9MRow_760 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 760 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_760_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 760 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_760_ok : checkLimbsB 32 4294967296 1009 1919 760 0 (spComb 0 case9MRow_760 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_761 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 761 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_761_bind : case9MRow_761 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 761 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_761_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 761 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_761_ok : checkLimbsB 32 4294967296 1009 1919 761 0 (spComb 0 case9MRow_761 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_762 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 762 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_762_bind : case9MRow_762 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 762 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_762_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 762 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_762_ok : checkLimbsB 32 4294967296 1009 1919 762 0 (spComb 0 case9MRow_762 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_763 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 763 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_763_bind : case9MRow_763 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 763 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_763_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 763 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_763_ok : checkLimbsB 32 4294967296 1009 1919 763 0 (spComb 0 case9MRow_763 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_764 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 764 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_764_bind : case9MRow_764 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 764 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_764_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 764 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_764_ok : checkLimbsB 32 4294967296 1009 1919 764 0 (spComb 0 case9MRow_764 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_765 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 765 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_765_bind : case9MRow_765 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 765 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_765_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 765 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_765_ok : checkLimbsB 32 4294967296 1009 1919 765 0 (spComb 0 case9MRow_765 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_766 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 766 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_766_bind : case9MRow_766 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 766 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_766_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 766 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_766_ok : checkLimbsB 32 4294967296 1009 1919 766 0 (spComb 0 case9MRow_766 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_767 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 767 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_767_bind : case9MRow_767 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 767 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_767_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 767 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_767_ok : checkLimbsB 32 4294967296 1009 1919 767 0 (spComb 0 case9MRow_767 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_768 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 768 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_768_bind : case9MRow_768 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 768 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_768_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 768 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_768_ok : checkLimbsB 32 4294967296 1009 1919 768 0 (spComb 0 case9MRow_768 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_769 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 769 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_769_bind : case9MRow_769 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 769 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_769_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 769 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_769_ok : checkLimbsB 32 4294967296 1009 1919 769 0 (spComb 0 case9MRow_769 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_770 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 770 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_770_bind : case9MRow_770 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 770 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_770_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 770 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_770_ok : checkLimbsB 32 4294967296 1009 1919 770 0 (spComb 0 case9MRow_770 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_771 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 771 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_771_bind : case9MRow_771 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 771 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_771_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 771 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_771_ok : checkLimbsB 32 4294967296 1009 1919 771 0 (spComb 0 case9MRow_771 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_772 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 772 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_772_bind : case9MRow_772 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 772 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_772_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 772 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_772_ok : checkLimbsB 32 4294967296 1009 1919 772 0 (spComb 0 case9MRow_772 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_773 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 773 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_773_bind : case9MRow_773 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 773 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_773_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 773 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_773_ok : checkLimbsB 32 4294967296 1009 1919 773 0 (spComb 0 case9MRow_773 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_774 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 774 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_774_bind : case9MRow_774 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 774 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_774_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 774 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_774_ok : checkLimbsB 32 4294967296 1009 1919 774 0 (spComb 0 case9MRow_774 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_775 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 775 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_775_bind : case9MRow_775 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 775 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_775_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 775 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_775_ok : checkLimbsB 32 4294967296 1009 1919 775 0 (spComb 0 case9MRow_775 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
