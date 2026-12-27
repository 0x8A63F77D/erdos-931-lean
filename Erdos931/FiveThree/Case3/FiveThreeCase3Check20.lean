module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_700 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 700 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_700_bind : case3MRow_700 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 700 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_700_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 700 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_700_ok : checkLimbsB 32 4294967296 1009 1649 700 0 (spComb 0 case3MRow_700 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_701 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 701 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_701_bind : case3MRow_701 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 701 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_701_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 701 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_701_ok : checkLimbsB 32 4294967296 1009 1649 701 0 (spComb 0 case3MRow_701 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_702 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 702 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_702_bind : case3MRow_702 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 702 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_702_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 702 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_702_ok : checkLimbsB 32 4294967296 1009 1649 702 0 (spComb 0 case3MRow_702 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_703 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 703 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_703_bind : case3MRow_703 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 703 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_703_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 703 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_703_ok : checkLimbsB 32 4294967296 1009 1649 703 0 (spComb 0 case3MRow_703 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_704 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 704 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_704_bind : case3MRow_704 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 704 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_704_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 704 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_704_ok : checkLimbsB 32 4294967296 1009 1649 704 0 (spComb 0 case3MRow_704 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_705 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 705 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_705_bind : case3MRow_705 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 705 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_705_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 705 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_705_ok : checkLimbsB 32 4294967296 1009 1649 705 0 (spComb 0 case3MRow_705 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_706 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 706 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_706_bind : case3MRow_706 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 706 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_706_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 706 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_706_ok : checkLimbsB 32 4294967296 1009 1649 706 0 (spComb 0 case3MRow_706 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_707 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 707 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_707_bind : case3MRow_707 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 707 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_707_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 707 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_707_ok : checkLimbsB 32 4294967296 1009 1649 707 0 (spComb 0 case3MRow_707 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_708 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 708 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_708_bind : case3MRow_708 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 708 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_708_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 708 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_708_ok : checkLimbsB 32 4294967296 1009 1649 708 0 (spComb 0 case3MRow_708 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_709 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 709 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_709_bind : case3MRow_709 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 709 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_709_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 709 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_709_ok : checkLimbsB 32 4294967296 1009 1649 709 0 (spComb 0 case3MRow_709 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_710 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 710 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_710_bind : case3MRow_710 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 710 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_710_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 710 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_710_ok : checkLimbsB 32 4294967296 1009 1649 710 0 (spComb 0 case3MRow_710 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_711 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 711 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_711_bind : case3MRow_711 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 711 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_711_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 711 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_711_ok : checkLimbsB 32 4294967296 1009 1649 711 0 (spComb 0 case3MRow_711 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_712 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 712 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_712_bind : case3MRow_712 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 712 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_712_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 712 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_712_ok : checkLimbsB 32 4294967296 1009 1649 712 0 (spComb 0 case3MRow_712 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_713 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 713 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_713_bind : case3MRow_713 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 713 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_713_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 713 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_713_ok : checkLimbsB 32 4294967296 1009 1649 713 0 (spComb 0 case3MRow_713 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_714 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 714 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_714_bind : case3MRow_714 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 714 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_714_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 714 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_714_ok : checkLimbsB 32 4294967296 1009 1649 714 0 (spComb 0 case3MRow_714 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_715 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 715 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_715_bind : case3MRow_715 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 715 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_715_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 715 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_715_ok : checkLimbsB 32 4294967296 1009 1649 715 0 (spComb 0 case3MRow_715 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_716 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 716 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_716_bind : case3MRow_716 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 716 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_716_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 716 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_716_ok : checkLimbsB 32 4294967296 1009 1649 716 0 (spComb 0 case3MRow_716 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_717 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 717 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_717_bind : case3MRow_717 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 717 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_717_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 717 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_717_ok : checkLimbsB 32 4294967296 1009 1649 717 0 (spComb 0 case3MRow_717 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_718 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 718 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_718_bind : case3MRow_718 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 718 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_718_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 718 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_718_ok : checkLimbsB 32 4294967296 1009 1649 718 0 (spComb 0 case3MRow_718 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_719 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 719 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_719_bind : case3MRow_719 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 719 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_719_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 719 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_719_ok : checkLimbsB 32 4294967296 1009 1649 719 0 (spComb 0 case3MRow_719 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_720 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 720 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_720_bind : case3MRow_720 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 720 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_720_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 720 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_720_ok : checkLimbsB 32 4294967296 1009 1649 720 0 (spComb 0 case3MRow_720 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_721 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 721 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_721_bind : case3MRow_721 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 721 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_721_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 721 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_721_ok : checkLimbsB 32 4294967296 1009 1649 721 0 (spComb 0 case3MRow_721 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_722 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 722 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_722_bind : case3MRow_722 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 722 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_722_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 722 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_722_ok : checkLimbsB 32 4294967296 1009 1649 722 0 (spComb 0 case3MRow_722 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_723 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 723 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_723_bind : case3MRow_723 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 723 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_723_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 723 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_723_ok : checkLimbsB 32 4294967296 1009 1649 723 0 (spComb 0 case3MRow_723 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_724 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 724 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_724_bind : case3MRow_724 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 724 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_724_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 724 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_724_ok : checkLimbsB 32 4294967296 1009 1649 724 0 (spComb 0 case3MRow_724 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_725 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 725 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_725_bind : case3MRow_725 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 725 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_725_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 725 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_725_ok : checkLimbsB 32 4294967296 1009 1649 725 0 (spComb 0 case3MRow_725 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_726 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 726 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_726_bind : case3MRow_726 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 726 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_726_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 726 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_726_ok : checkLimbsB 32 4294967296 1009 1649 726 0 (spComb 0 case3MRow_726 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_727 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 727 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_727_bind : case3MRow_727 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 727 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_727_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 727 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_727_ok : checkLimbsB 32 4294967296 1009 1649 727 0 (spComb 0 case3MRow_727 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_728 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 728 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_728_bind : case3MRow_728 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 728 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_728_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 728 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_728_ok : checkLimbsB 32 4294967296 1009 1649 728 0 (spComb 0 case3MRow_728 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_729 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 729 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_729_bind : case3MRow_729 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 729 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_729_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 729 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_729_ok : checkLimbsB 32 4294967296 1009 1649 729 0 (spComb 0 case3MRow_729 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_730 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 730 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_730_bind : case3MRow_730 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 730 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_730_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 730 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_730_ok : checkLimbsB 32 4294967296 1009 1649 730 0 (spComb 0 case3MRow_730 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_731 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 731 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_731_bind : case3MRow_731 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 731 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_731_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 731 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_731_ok : checkLimbsB 32 4294967296 1009 1649 731 0 (spComb 0 case3MRow_731 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_732 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 732 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_732_bind : case3MRow_732 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 732 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_732_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 732 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_732_ok : checkLimbsB 32 4294967296 1009 1649 732 0 (spComb 0 case3MRow_732 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_733 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 733 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_733_bind : case3MRow_733 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 733 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_733_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 733 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_733_ok : checkLimbsB 32 4294967296 1009 1649 733 0 (spComb 0 case3MRow_733 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_734 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 734 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_734_bind : case3MRow_734 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 734 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_734_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 734 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_734_ok : checkLimbsB 32 4294967296 1009 1649 734 0 (spComb 0 case3MRow_734 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_735 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 735 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_735_bind : case3MRow_735 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 735 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_735_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 735 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_735_ok : checkLimbsB 32 4294967296 1009 1649 735 0 (spComb 0 case3MRow_735 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_736 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 736 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_736_bind : case3MRow_736 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 736 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_736_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 736 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_736_ok : checkLimbsB 32 4294967296 1009 1649 736 0 (spComb 0 case3MRow_736 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_20 : List (List ℕ) := [
  case3MRow_700, case3MRow_701, case3MRow_702, case3MRow_703, case3MRow_704, case3MRow_705, case3MRow_706, case3MRow_707,
  case3MRow_708, case3MRow_709, case3MRow_710, case3MRow_711, case3MRow_712, case3MRow_713, case3MRow_714, case3MRow_715,
  case3MRow_716, case3MRow_717, case3MRow_718, case3MRow_719, case3MRow_720, case3MRow_721, case3MRow_722, case3MRow_723,
  case3MRow_724, case3MRow_725, case3MRow_726, case3MRow_727, case3MRow_728, case3MRow_729, case3MRow_730, case3MRow_731,
  case3MRow_732, case3MRow_733, case3MRow_734, case3MRow_735, case3MRow_736
]
theorem case3MRows_20_len : case3MRows_20.length = 37 := by simp only [case3MRows_20, List.length_cons, List.length_nil]

theorem case3NBound_c20 (i : ℕ) (h1 : 700 ≤ i) (h2 : i < 737) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 718
    (Packed53.rangeSplit 709
      (Packed53.rangeSplit 704
        (Packed53.rangeSplit 702
          (Packed53.rangeSplit 701
            (Packed53.rangeOne case3NBound_700_ok)
            (Packed53.rangeOne case3NBound_701_ok))
          (Packed53.rangeSplit 703
            (Packed53.rangeOne case3NBound_702_ok)
            (Packed53.rangeOne case3NBound_703_ok)))
        (Packed53.rangeSplit 706
          (Packed53.rangeSplit 705
            (Packed53.rangeOne case3NBound_704_ok)
            (Packed53.rangeOne case3NBound_705_ok))
          (Packed53.rangeSplit 707
            (Packed53.rangeOne case3NBound_706_ok)
            (Packed53.rangeSplit 708
              (Packed53.rangeOne case3NBound_707_ok)
              (Packed53.rangeOne case3NBound_708_ok)))))
      (Packed53.rangeSplit 713
        (Packed53.rangeSplit 711
          (Packed53.rangeSplit 710
            (Packed53.rangeOne case3NBound_709_ok)
            (Packed53.rangeOne case3NBound_710_ok))
          (Packed53.rangeSplit 712
            (Packed53.rangeOne case3NBound_711_ok)
            (Packed53.rangeOne case3NBound_712_ok)))
        (Packed53.rangeSplit 715
          (Packed53.rangeSplit 714
            (Packed53.rangeOne case3NBound_713_ok)
            (Packed53.rangeOne case3NBound_714_ok))
          (Packed53.rangeSplit 716
            (Packed53.rangeOne case3NBound_715_ok)
            (Packed53.rangeSplit 717
              (Packed53.rangeOne case3NBound_716_ok)
              (Packed53.rangeOne case3NBound_717_ok))))))
    (Packed53.rangeSplit 727
      (Packed53.rangeSplit 722
        (Packed53.rangeSplit 720
          (Packed53.rangeSplit 719
            (Packed53.rangeOne case3NBound_718_ok)
            (Packed53.rangeOne case3NBound_719_ok))
          (Packed53.rangeSplit 721
            (Packed53.rangeOne case3NBound_720_ok)
            (Packed53.rangeOne case3NBound_721_ok)))
        (Packed53.rangeSplit 724
          (Packed53.rangeSplit 723
            (Packed53.rangeOne case3NBound_722_ok)
            (Packed53.rangeOne case3NBound_723_ok))
          (Packed53.rangeSplit 725
            (Packed53.rangeOne case3NBound_724_ok)
            (Packed53.rangeSplit 726
              (Packed53.rangeOne case3NBound_725_ok)
              (Packed53.rangeOne case3NBound_726_ok)))))
      (Packed53.rangeSplit 732
        (Packed53.rangeSplit 729
          (Packed53.rangeSplit 728
            (Packed53.rangeOne case3NBound_727_ok)
            (Packed53.rangeOne case3NBound_728_ok))
          (Packed53.rangeSplit 730
            (Packed53.rangeOne case3NBound_729_ok)
            (Packed53.rangeSplit 731
              (Packed53.rangeOne case3NBound_730_ok)
              (Packed53.rangeOne case3NBound_731_ok))))
        (Packed53.rangeSplit 734
          (Packed53.rangeSplit 733
            (Packed53.rangeOne case3NBound_732_ok)
            (Packed53.rangeOne case3NBound_733_ok))
          (Packed53.rangeSplit 735
            (Packed53.rangeOne case3NBound_734_ok)
            (Packed53.rangeSplit 736
              (Packed53.rangeOne case3NBound_735_ok)
              (Packed53.rangeOne case3NBound_736_ok)))))))

theorem case3MRow_bind_c20 (i : ℕ) (h1 : 700 ≤ i) (h2 : i < 737) :
    case3MRows_20.getD (i - 700) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 718
    (Packed53.rangeSplit 709
      (Packed53.rangeSplit 704
        (Packed53.rangeSplit 702
          (Packed53.rangeSplit 701
            (Packed53.rangeOne case3MRow_700_bind)
            (Packed53.rangeOne case3MRow_701_bind))
          (Packed53.rangeSplit 703
            (Packed53.rangeOne case3MRow_702_bind)
            (Packed53.rangeOne case3MRow_703_bind)))
        (Packed53.rangeSplit 706
          (Packed53.rangeSplit 705
            (Packed53.rangeOne case3MRow_704_bind)
            (Packed53.rangeOne case3MRow_705_bind))
          (Packed53.rangeSplit 707
            (Packed53.rangeOne case3MRow_706_bind)
            (Packed53.rangeSplit 708
              (Packed53.rangeOne case3MRow_707_bind)
              (Packed53.rangeOne case3MRow_708_bind)))))
      (Packed53.rangeSplit 713
        (Packed53.rangeSplit 711
          (Packed53.rangeSplit 710
            (Packed53.rangeOne case3MRow_709_bind)
            (Packed53.rangeOne case3MRow_710_bind))
          (Packed53.rangeSplit 712
            (Packed53.rangeOne case3MRow_711_bind)
            (Packed53.rangeOne case3MRow_712_bind)))
        (Packed53.rangeSplit 715
          (Packed53.rangeSplit 714
            (Packed53.rangeOne case3MRow_713_bind)
            (Packed53.rangeOne case3MRow_714_bind))
          (Packed53.rangeSplit 716
            (Packed53.rangeOne case3MRow_715_bind)
            (Packed53.rangeSplit 717
              (Packed53.rangeOne case3MRow_716_bind)
              (Packed53.rangeOne case3MRow_717_bind))))))
    (Packed53.rangeSplit 727
      (Packed53.rangeSplit 722
        (Packed53.rangeSplit 720
          (Packed53.rangeSplit 719
            (Packed53.rangeOne case3MRow_718_bind)
            (Packed53.rangeOne case3MRow_719_bind))
          (Packed53.rangeSplit 721
            (Packed53.rangeOne case3MRow_720_bind)
            (Packed53.rangeOne case3MRow_721_bind)))
        (Packed53.rangeSplit 724
          (Packed53.rangeSplit 723
            (Packed53.rangeOne case3MRow_722_bind)
            (Packed53.rangeOne case3MRow_723_bind))
          (Packed53.rangeSplit 725
            (Packed53.rangeOne case3MRow_724_bind)
            (Packed53.rangeSplit 726
              (Packed53.rangeOne case3MRow_725_bind)
              (Packed53.rangeOne case3MRow_726_bind)))))
      (Packed53.rangeSplit 732
        (Packed53.rangeSplit 729
          (Packed53.rangeSplit 728
            (Packed53.rangeOne case3MRow_727_bind)
            (Packed53.rangeOne case3MRow_728_bind))
          (Packed53.rangeSplit 730
            (Packed53.rangeOne case3MRow_729_bind)
            (Packed53.rangeSplit 731
              (Packed53.rangeOne case3MRow_730_bind)
              (Packed53.rangeOne case3MRow_731_bind))))
        (Packed53.rangeSplit 734
          (Packed53.rangeSplit 733
            (Packed53.rangeOne case3MRow_732_bind)
            (Packed53.rangeOne case3MRow_733_bind))
          (Packed53.rangeSplit 735
            (Packed53.rangeOne case3MRow_734_bind)
            (Packed53.rangeSplit 736
              (Packed53.rangeOne case3MRow_735_bind)
              (Packed53.rangeOne case3MRow_736_bind)))))))

theorem case3Row_ok_c20 (i : ℕ) (h1 : 700 ≤ i) (h2 : i < 737) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_20.getD (i - 700) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 718
    (Packed53.rangeSplit 709
      (Packed53.rangeSplit 704
        (Packed53.rangeSplit 702
          (Packed53.rangeSplit 701
            (Packed53.rangeOne case3Row_700_ok)
            (Packed53.rangeOne case3Row_701_ok))
          (Packed53.rangeSplit 703
            (Packed53.rangeOne case3Row_702_ok)
            (Packed53.rangeOne case3Row_703_ok)))
        (Packed53.rangeSplit 706
          (Packed53.rangeSplit 705
            (Packed53.rangeOne case3Row_704_ok)
            (Packed53.rangeOne case3Row_705_ok))
          (Packed53.rangeSplit 707
            (Packed53.rangeOne case3Row_706_ok)
            (Packed53.rangeSplit 708
              (Packed53.rangeOne case3Row_707_ok)
              (Packed53.rangeOne case3Row_708_ok)))))
      (Packed53.rangeSplit 713
        (Packed53.rangeSplit 711
          (Packed53.rangeSplit 710
            (Packed53.rangeOne case3Row_709_ok)
            (Packed53.rangeOne case3Row_710_ok))
          (Packed53.rangeSplit 712
            (Packed53.rangeOne case3Row_711_ok)
            (Packed53.rangeOne case3Row_712_ok)))
        (Packed53.rangeSplit 715
          (Packed53.rangeSplit 714
            (Packed53.rangeOne case3Row_713_ok)
            (Packed53.rangeOne case3Row_714_ok))
          (Packed53.rangeSplit 716
            (Packed53.rangeOne case3Row_715_ok)
            (Packed53.rangeSplit 717
              (Packed53.rangeOne case3Row_716_ok)
              (Packed53.rangeOne case3Row_717_ok))))))
    (Packed53.rangeSplit 727
      (Packed53.rangeSplit 722
        (Packed53.rangeSplit 720
          (Packed53.rangeSplit 719
            (Packed53.rangeOne case3Row_718_ok)
            (Packed53.rangeOne case3Row_719_ok))
          (Packed53.rangeSplit 721
            (Packed53.rangeOne case3Row_720_ok)
            (Packed53.rangeOne case3Row_721_ok)))
        (Packed53.rangeSplit 724
          (Packed53.rangeSplit 723
            (Packed53.rangeOne case3Row_722_ok)
            (Packed53.rangeOne case3Row_723_ok))
          (Packed53.rangeSplit 725
            (Packed53.rangeOne case3Row_724_ok)
            (Packed53.rangeSplit 726
              (Packed53.rangeOne case3Row_725_ok)
              (Packed53.rangeOne case3Row_726_ok)))))
      (Packed53.rangeSplit 732
        (Packed53.rangeSplit 729
          (Packed53.rangeSplit 728
            (Packed53.rangeOne case3Row_727_ok)
            (Packed53.rangeOne case3Row_728_ok))
          (Packed53.rangeSplit 730
            (Packed53.rangeOne case3Row_729_ok)
            (Packed53.rangeSplit 731
              (Packed53.rangeOne case3Row_730_ok)
              (Packed53.rangeOne case3Row_731_ok))))
        (Packed53.rangeSplit 734
          (Packed53.rangeSplit 733
            (Packed53.rangeOne case3Row_732_ok)
            (Packed53.rangeOne case3Row_733_ok))
          (Packed53.rangeSplit 735
            (Packed53.rangeOne case3Row_734_ok)
            (Packed53.rangeSplit 736
              (Packed53.rangeOne case3Row_735_ok)
              (Packed53.rangeOne case3Row_736_ok)))))))

end Conjectures.Erdos.P931
