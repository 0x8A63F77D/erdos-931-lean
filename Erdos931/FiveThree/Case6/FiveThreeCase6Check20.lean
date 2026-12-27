module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_737 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 737 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_737_bind : case6MRow_737 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 737 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_737_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 737 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_737_ok : checkLimbsB 32 4294967296 1009 1601 737 0 (spComb 0 case6MRow_737 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_738 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 738 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_738_bind : case6MRow_738 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 738 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_738_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 738 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_738_ok : checkLimbsB 32 4294967296 1009 1601 738 0 (spComb 0 case6MRow_738 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_739 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 739 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_739_bind : case6MRow_739 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 739 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_739_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 739 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_739_ok : checkLimbsB 32 4294967296 1009 1601 739 0 (spComb 0 case6MRow_739 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_740 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 740 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_740_bind : case6MRow_740 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 740 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_740_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 740 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_740_ok : checkLimbsB 32 4294967296 1009 1601 740 0 (spComb 0 case6MRow_740 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_741 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 741 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_741_bind : case6MRow_741 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 741 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_741_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 741 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_741_ok : checkLimbsB 32 4294967296 1009 1601 741 0 (spComb 0 case6MRow_741 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_742 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 742 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_742_bind : case6MRow_742 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 742 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_742_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 742 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_742_ok : checkLimbsB 32 4294967296 1009 1601 742 0 (spComb 0 case6MRow_742 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_743 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 743 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_743_bind : case6MRow_743 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 743 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_743_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 743 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_743_ok : checkLimbsB 32 4294967296 1009 1601 743 0 (spComb 0 case6MRow_743 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_744 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 744 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_744_bind : case6MRow_744 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 744 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_744_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 744 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_744_ok : checkLimbsB 32 4294967296 1009 1601 744 0 (spComb 0 case6MRow_744 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_745 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 745 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_745_bind : case6MRow_745 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 745 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_745_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 745 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_745_ok : checkLimbsB 32 4294967296 1009 1601 745 0 (spComb 0 case6MRow_745 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_746 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 746 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_746_bind : case6MRow_746 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 746 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_746_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 746 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_746_ok : checkLimbsB 32 4294967296 1009 1601 746 0 (spComb 0 case6MRow_746 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_747 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 747 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_747_bind : case6MRow_747 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 747 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_747_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 747 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_747_ok : checkLimbsB 32 4294967296 1009 1601 747 0 (spComb 0 case6MRow_747 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_748 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 748 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_748_bind : case6MRow_748 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 748 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_748_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 748 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_748_ok : checkLimbsB 32 4294967296 1009 1601 748 0 (spComb 0 case6MRow_748 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_749 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 749 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_749_bind : case6MRow_749 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 749 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_749_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 749 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_749_ok : checkLimbsB 32 4294967296 1009 1601 749 0 (spComb 0 case6MRow_749 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_750 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 750 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_750_bind : case6MRow_750 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 750 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_750_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 750 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_750_ok : checkLimbsB 32 4294967296 1009 1601 750 0 (spComb 0 case6MRow_750 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_751 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 751 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_751_bind : case6MRow_751 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 751 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_751_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 751 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_751_ok : checkLimbsB 32 4294967296 1009 1601 751 0 (spComb 0 case6MRow_751 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_752 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 752 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_752_bind : case6MRow_752 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 752 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_752_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 752 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_752_ok : checkLimbsB 32 4294967296 1009 1601 752 0 (spComb 0 case6MRow_752 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_753 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 753 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_753_bind : case6MRow_753 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 753 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_753_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 753 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_753_ok : checkLimbsB 32 4294967296 1009 1601 753 0 (spComb 0 case6MRow_753 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_754 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 754 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_754_bind : case6MRow_754 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 754 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_754_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 754 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_754_ok : checkLimbsB 32 4294967296 1009 1601 754 0 (spComb 0 case6MRow_754 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_755 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 755 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_755_bind : case6MRow_755 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 755 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_755_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 755 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_755_ok : checkLimbsB 32 4294967296 1009 1601 755 0 (spComb 0 case6MRow_755 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_756 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 756 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_756_bind : case6MRow_756 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 756 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_756_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 756 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_756_ok : checkLimbsB 32 4294967296 1009 1601 756 0 (spComb 0 case6MRow_756 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_757 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 757 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_757_bind : case6MRow_757 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 757 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_757_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 757 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_757_ok : checkLimbsB 32 4294967296 1009 1601 757 0 (spComb 0 case6MRow_757 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_758 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 758 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_758_bind : case6MRow_758 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 758 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_758_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 758 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_758_ok : checkLimbsB 32 4294967296 1009 1601 758 0 (spComb 0 case6MRow_758 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_759 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 759 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_759_bind : case6MRow_759 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 759 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_759_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 759 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_759_ok : checkLimbsB 32 4294967296 1009 1601 759 0 (spComb 0 case6MRow_759 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_760 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 760 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_760_bind : case6MRow_760 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 760 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_760_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 760 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_760_ok : checkLimbsB 32 4294967296 1009 1601 760 0 (spComb 0 case6MRow_760 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_761 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 761 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_761_bind : case6MRow_761 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 761 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_761_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 761 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_761_ok : checkLimbsB 32 4294967296 1009 1601 761 0 (spComb 0 case6MRow_761 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_762 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 762 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_762_bind : case6MRow_762 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 762 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_762_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 762 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_762_ok : checkLimbsB 32 4294967296 1009 1601 762 0 (spComb 0 case6MRow_762 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_763 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 763 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_763_bind : case6MRow_763 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 763 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_763_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 763 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_763_ok : checkLimbsB 32 4294967296 1009 1601 763 0 (spComb 0 case6MRow_763 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_764 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 764 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_764_bind : case6MRow_764 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 764 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_764_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 764 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_764_ok : checkLimbsB 32 4294967296 1009 1601 764 0 (spComb 0 case6MRow_764 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_20 : List (List ℕ) := [
  case6MRow_737, case6MRow_738, case6MRow_739, case6MRow_740, case6MRow_741, case6MRow_742, case6MRow_743, case6MRow_744,
  case6MRow_745, case6MRow_746, case6MRow_747, case6MRow_748, case6MRow_749, case6MRow_750, case6MRow_751, case6MRow_752,
  case6MRow_753, case6MRow_754, case6MRow_755, case6MRow_756, case6MRow_757, case6MRow_758, case6MRow_759, case6MRow_760,
  case6MRow_761, case6MRow_762, case6MRow_763, case6MRow_764
]
theorem case6MRows_20_len : case6MRows_20.length = 28 := by simp only [case6MRows_20, List.length_cons, List.length_nil]

theorem case6NBound_c20 (i : ℕ) (h1 : 737 ≤ i) (h2 : i < 765) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 751
    (Packed53.rangeSplit 744
      (Packed53.rangeSplit 740
        (Packed53.rangeSplit 738
          (Packed53.rangeOne case6NBound_737_ok)
          (Packed53.rangeSplit 739
            (Packed53.rangeOne case6NBound_738_ok)
            (Packed53.rangeOne case6NBound_739_ok)))
        (Packed53.rangeSplit 742
          (Packed53.rangeSplit 741
            (Packed53.rangeOne case6NBound_740_ok)
            (Packed53.rangeOne case6NBound_741_ok))
          (Packed53.rangeSplit 743
            (Packed53.rangeOne case6NBound_742_ok)
            (Packed53.rangeOne case6NBound_743_ok))))
      (Packed53.rangeSplit 747
        (Packed53.rangeSplit 745
          (Packed53.rangeOne case6NBound_744_ok)
          (Packed53.rangeSplit 746
            (Packed53.rangeOne case6NBound_745_ok)
            (Packed53.rangeOne case6NBound_746_ok)))
        (Packed53.rangeSplit 749
          (Packed53.rangeSplit 748
            (Packed53.rangeOne case6NBound_747_ok)
            (Packed53.rangeOne case6NBound_748_ok))
          (Packed53.rangeSplit 750
            (Packed53.rangeOne case6NBound_749_ok)
            (Packed53.rangeOne case6NBound_750_ok)))))
    (Packed53.rangeSplit 758
      (Packed53.rangeSplit 754
        (Packed53.rangeSplit 752
          (Packed53.rangeOne case6NBound_751_ok)
          (Packed53.rangeSplit 753
            (Packed53.rangeOne case6NBound_752_ok)
            (Packed53.rangeOne case6NBound_753_ok)))
        (Packed53.rangeSplit 756
          (Packed53.rangeSplit 755
            (Packed53.rangeOne case6NBound_754_ok)
            (Packed53.rangeOne case6NBound_755_ok))
          (Packed53.rangeSplit 757
            (Packed53.rangeOne case6NBound_756_ok)
            (Packed53.rangeOne case6NBound_757_ok))))
      (Packed53.rangeSplit 761
        (Packed53.rangeSplit 759
          (Packed53.rangeOne case6NBound_758_ok)
          (Packed53.rangeSplit 760
            (Packed53.rangeOne case6NBound_759_ok)
            (Packed53.rangeOne case6NBound_760_ok)))
        (Packed53.rangeSplit 763
          (Packed53.rangeSplit 762
            (Packed53.rangeOne case6NBound_761_ok)
            (Packed53.rangeOne case6NBound_762_ok))
          (Packed53.rangeSplit 764
            (Packed53.rangeOne case6NBound_763_ok)
            (Packed53.rangeOne case6NBound_764_ok))))))

theorem case6MRow_bind_c20 (i : ℕ) (h1 : 737 ≤ i) (h2 : i < 765) :
    case6MRows_20.getD (i - 737) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 751
    (Packed53.rangeSplit 744
      (Packed53.rangeSplit 740
        (Packed53.rangeSplit 738
          (Packed53.rangeOne case6MRow_737_bind)
          (Packed53.rangeSplit 739
            (Packed53.rangeOne case6MRow_738_bind)
            (Packed53.rangeOne case6MRow_739_bind)))
        (Packed53.rangeSplit 742
          (Packed53.rangeSplit 741
            (Packed53.rangeOne case6MRow_740_bind)
            (Packed53.rangeOne case6MRow_741_bind))
          (Packed53.rangeSplit 743
            (Packed53.rangeOne case6MRow_742_bind)
            (Packed53.rangeOne case6MRow_743_bind))))
      (Packed53.rangeSplit 747
        (Packed53.rangeSplit 745
          (Packed53.rangeOne case6MRow_744_bind)
          (Packed53.rangeSplit 746
            (Packed53.rangeOne case6MRow_745_bind)
            (Packed53.rangeOne case6MRow_746_bind)))
        (Packed53.rangeSplit 749
          (Packed53.rangeSplit 748
            (Packed53.rangeOne case6MRow_747_bind)
            (Packed53.rangeOne case6MRow_748_bind))
          (Packed53.rangeSplit 750
            (Packed53.rangeOne case6MRow_749_bind)
            (Packed53.rangeOne case6MRow_750_bind)))))
    (Packed53.rangeSplit 758
      (Packed53.rangeSplit 754
        (Packed53.rangeSplit 752
          (Packed53.rangeOne case6MRow_751_bind)
          (Packed53.rangeSplit 753
            (Packed53.rangeOne case6MRow_752_bind)
            (Packed53.rangeOne case6MRow_753_bind)))
        (Packed53.rangeSplit 756
          (Packed53.rangeSplit 755
            (Packed53.rangeOne case6MRow_754_bind)
            (Packed53.rangeOne case6MRow_755_bind))
          (Packed53.rangeSplit 757
            (Packed53.rangeOne case6MRow_756_bind)
            (Packed53.rangeOne case6MRow_757_bind))))
      (Packed53.rangeSplit 761
        (Packed53.rangeSplit 759
          (Packed53.rangeOne case6MRow_758_bind)
          (Packed53.rangeSplit 760
            (Packed53.rangeOne case6MRow_759_bind)
            (Packed53.rangeOne case6MRow_760_bind)))
        (Packed53.rangeSplit 763
          (Packed53.rangeSplit 762
            (Packed53.rangeOne case6MRow_761_bind)
            (Packed53.rangeOne case6MRow_762_bind))
          (Packed53.rangeSplit 764
            (Packed53.rangeOne case6MRow_763_bind)
            (Packed53.rangeOne case6MRow_764_bind))))))

theorem case6Row_ok_c20 (i : ℕ) (h1 : 737 ≤ i) (h2 : i < 765) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_20.getD (i - 737) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 751
    (Packed53.rangeSplit 744
      (Packed53.rangeSplit 740
        (Packed53.rangeSplit 738
          (Packed53.rangeOne case6Row_737_ok)
          (Packed53.rangeSplit 739
            (Packed53.rangeOne case6Row_738_ok)
            (Packed53.rangeOne case6Row_739_ok)))
        (Packed53.rangeSplit 742
          (Packed53.rangeSplit 741
            (Packed53.rangeOne case6Row_740_ok)
            (Packed53.rangeOne case6Row_741_ok))
          (Packed53.rangeSplit 743
            (Packed53.rangeOne case6Row_742_ok)
            (Packed53.rangeOne case6Row_743_ok))))
      (Packed53.rangeSplit 747
        (Packed53.rangeSplit 745
          (Packed53.rangeOne case6Row_744_ok)
          (Packed53.rangeSplit 746
            (Packed53.rangeOne case6Row_745_ok)
            (Packed53.rangeOne case6Row_746_ok)))
        (Packed53.rangeSplit 749
          (Packed53.rangeSplit 748
            (Packed53.rangeOne case6Row_747_ok)
            (Packed53.rangeOne case6Row_748_ok))
          (Packed53.rangeSplit 750
            (Packed53.rangeOne case6Row_749_ok)
            (Packed53.rangeOne case6Row_750_ok)))))
    (Packed53.rangeSplit 758
      (Packed53.rangeSplit 754
        (Packed53.rangeSplit 752
          (Packed53.rangeOne case6Row_751_ok)
          (Packed53.rangeSplit 753
            (Packed53.rangeOne case6Row_752_ok)
            (Packed53.rangeOne case6Row_753_ok)))
        (Packed53.rangeSplit 756
          (Packed53.rangeSplit 755
            (Packed53.rangeOne case6Row_754_ok)
            (Packed53.rangeOne case6Row_755_ok))
          (Packed53.rangeSplit 757
            (Packed53.rangeOne case6Row_756_ok)
            (Packed53.rangeOne case6Row_757_ok))))
      (Packed53.rangeSplit 761
        (Packed53.rangeSplit 759
          (Packed53.rangeOne case6Row_758_ok)
          (Packed53.rangeSplit 760
            (Packed53.rangeOne case6Row_759_ok)
            (Packed53.rangeOne case6Row_760_ok)))
        (Packed53.rangeSplit 763
          (Packed53.rangeSplit 762
            (Packed53.rangeOne case6Row_761_ok)
            (Packed53.rangeOne case6Row_762_ok))
          (Packed53.rangeSplit 764
            (Packed53.rangeOne case6Row_763_ok)
            (Packed53.rangeOne case6Row_764_ok))))))

end Conjectures.Erdos.P931
