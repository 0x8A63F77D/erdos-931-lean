module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case2.FiveThreeCase2NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case2MRow_700 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 700 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_700_bind : case2MRow_700 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 700 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_700_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 700 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_700_ok : checkLimbsB 32 4294967296 1009 1050 700 0 (spComb 0 case2MRow_700 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_701 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 701 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_701_bind : case2MRow_701 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 701 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_701_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 701 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_701_ok : checkLimbsB 32 4294967296 1009 1050 701 0 (spComb 0 case2MRow_701 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_702 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 702 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_702_bind : case2MRow_702 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 702 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_702_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 702 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_702_ok : checkLimbsB 32 4294967296 1009 1050 702 0 (spComb 0 case2MRow_702 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_703 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 703 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_703_bind : case2MRow_703 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 703 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_703_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 703 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_703_ok : checkLimbsB 32 4294967296 1009 1050 703 0 (spComb 0 case2MRow_703 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_704 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 704 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_704_bind : case2MRow_704 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 704 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_704_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 704 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_704_ok : checkLimbsB 32 4294967296 1009 1050 704 0 (spComb 0 case2MRow_704 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_705 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 705 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_705_bind : case2MRow_705 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 705 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_705_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 705 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_705_ok : checkLimbsB 32 4294967296 1009 1050 705 0 (spComb 0 case2MRow_705 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_706 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 706 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_706_bind : case2MRow_706 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 706 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_706_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 706 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_706_ok : checkLimbsB 32 4294967296 1009 1050 706 0 (spComb 0 case2MRow_706 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_707 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 707 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_707_bind : case2MRow_707 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 707 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_707_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 707 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_707_ok : checkLimbsB 32 4294967296 1009 1050 707 0 (spComb 0 case2MRow_707 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_708 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 708 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_708_bind : case2MRow_708 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 708 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_708_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 708 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_708_ok : checkLimbsB 32 4294967296 1009 1050 708 0 (spComb 0 case2MRow_708 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_709 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 709 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_709_bind : case2MRow_709 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 709 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_709_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 709 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_709_ok : checkLimbsB 32 4294967296 1009 1050 709 0 (spComb 0 case2MRow_709 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_710 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 710 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_710_bind : case2MRow_710 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 710 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_710_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 710 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_710_ok : checkLimbsB 32 4294967296 1009 1050 710 0 (spComb 0 case2MRow_710 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_711 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 711 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_711_bind : case2MRow_711 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 711 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_711_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 711 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_711_ok : checkLimbsB 32 4294967296 1009 1050 711 0 (spComb 0 case2MRow_711 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_712 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 712 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_712_bind : case2MRow_712 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 712 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_712_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 712 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_712_ok : checkLimbsB 32 4294967296 1009 1050 712 0 (spComb 0 case2MRow_712 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_713 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 713 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_713_bind : case2MRow_713 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 713 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_713_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 713 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_713_ok : checkLimbsB 32 4294967296 1009 1050 713 0 (spComb 0 case2MRow_713 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_714 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 714 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_714_bind : case2MRow_714 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 714 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_714_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 714 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_714_ok : checkLimbsB 32 4294967296 1009 1050 714 0 (spComb 0 case2MRow_714 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_715 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 715 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_715_bind : case2MRow_715 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 715 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_715_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 715 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_715_ok : checkLimbsB 32 4294967296 1009 1050 715 0 (spComb 0 case2MRow_715 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_716 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 716 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_716_bind : case2MRow_716 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 716 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_716_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 716 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_716_ok : checkLimbsB 32 4294967296 1009 1050 716 0 (spComb 0 case2MRow_716 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_717 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 717 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_717_bind : case2MRow_717 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 717 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_717_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 717 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_717_ok : checkLimbsB 32 4294967296 1009 1050 717 0 (spComb 0 case2MRow_717 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_718 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 718 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_718_bind : case2MRow_718 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 718 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_718_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 718 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_718_ok : checkLimbsB 32 4294967296 1009 1050 718 0 (spComb 0 case2MRow_718 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_719 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 719 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_719_bind : case2MRow_719 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 719 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_719_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 719 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_719_ok : checkLimbsB 32 4294967296 1009 1050 719 0 (spComb 0 case2MRow_719 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_720 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 720 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_720_bind : case2MRow_720 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 720 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_720_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 720 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_720_ok : checkLimbsB 32 4294967296 1009 1050 720 0 (spComb 0 case2MRow_720 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_721 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 721 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_721_bind : case2MRow_721 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 721 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_721_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 721 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_721_ok : checkLimbsB 32 4294967296 1009 1050 721 0 (spComb 0 case2MRow_721 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_722 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 722 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_722_bind : case2MRow_722 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 722 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_722_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 722 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_722_ok : checkLimbsB 32 4294967296 1009 1050 722 0 (spComb 0 case2MRow_722 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_723 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 723 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_723_bind : case2MRow_723 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 723 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_723_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 723 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_723_ok : checkLimbsB 32 4294967296 1009 1050 723 0 (spComb 0 case2MRow_723 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_724 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 724 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_724_bind : case2MRow_724 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 724 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_724_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 724 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_724_ok : checkLimbsB 32 4294967296 1009 1050 724 0 (spComb 0 case2MRow_724 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_725 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 725 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_725_bind : case2MRow_725 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 725 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_725_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 725 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_725_ok : checkLimbsB 32 4294967296 1009 1050 725 0 (spComb 0 case2MRow_725 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_726 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 726 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_726_bind : case2MRow_726 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 726 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_726_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 726 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_726_ok : checkLimbsB 32 4294967296 1009 1050 726 0 (spComb 0 case2MRow_726 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_727 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 727 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_727_bind : case2MRow_727 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 727 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_727_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 727 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_727_ok : checkLimbsB 32 4294967296 1009 1050 727 0 (spComb 0 case2MRow_727 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_728 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 728 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_728_bind : case2MRow_728 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 728 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_728_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 728 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_728_ok : checkLimbsB 32 4294967296 1009 1050 728 0 (spComb 0 case2MRow_728 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_729 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 729 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_729_bind : case2MRow_729 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 729 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_729_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 729 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_729_ok : checkLimbsB 32 4294967296 1009 1050 729 0 (spComb 0 case2MRow_729 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_730 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 730 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_730_bind : case2MRow_730 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 730 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_730_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 730 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_730_ok : checkLimbsB 32 4294967296 1009 1050 730 0 (spComb 0 case2MRow_730 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_731 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 731 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_731_bind : case2MRow_731 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 731 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_731_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 731 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_731_ok : checkLimbsB 32 4294967296 1009 1050 731 0 (spComb 0 case2MRow_731 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_732 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 732 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_732_bind : case2MRow_732 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 732 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_732_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 732 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_732_ok : checkLimbsB 32 4294967296 1009 1050 732 0 (spComb 0 case2MRow_732 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_733 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 733 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_733_bind : case2MRow_733 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 733 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_733_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 733 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_733_ok : checkLimbsB 32 4294967296 1009 1050 733 0 (spComb 0 case2MRow_733 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_734 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 734 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_734_bind : case2MRow_734 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 734 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_734_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 734 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_734_ok : checkLimbsB 32 4294967296 1009 1050 734 0 (spComb 0 case2MRow_734 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_735 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 735 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_735_bind : case2MRow_735 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 735 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_735_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 735 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_735_ok : checkLimbsB 32 4294967296 1009 1050 735 0 (spComb 0 case2MRow_735 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_736 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 736 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_736_bind : case2MRow_736 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 736 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_736_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 736 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_736_ok : checkLimbsB 32 4294967296 1009 1050 736 0 (spComb 0 case2MRow_736 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_737 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 737 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_737_bind : case2MRow_737 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 737 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_737_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 737 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_737_ok : checkLimbsB 32 4294967296 1009 1050 737 0 (spComb 0 case2MRow_737 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_738 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 738 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_738_bind : case2MRow_738 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 738 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_738_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 738 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_738_ok : checkLimbsB 32 4294967296 1009 1050 738 0 (spComb 0 case2MRow_738 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_739 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 739 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_739_bind : case2MRow_739 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 739 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_739_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 739 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_739_ok : checkLimbsB 32 4294967296 1009 1050 739 0 (spComb 0 case2MRow_739 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_740 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 740 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_740_bind : case2MRow_740 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 740 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_740_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 740 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_740_ok : checkLimbsB 32 4294967296 1009 1050 740 0 (spComb 0 case2MRow_740 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_741 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 741 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_741_bind : case2MRow_741 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 741 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_741_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 741 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_741_ok : checkLimbsB 32 4294967296 1009 1050 741 0 (spComb 0 case2MRow_741 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_742 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 742 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_742_bind : case2MRow_742 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 742 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_742_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 742 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_742_ok : checkLimbsB 32 4294967296 1009 1050 742 0 (spComb 0 case2MRow_742 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_743 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 743 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_743_bind : case2MRow_743 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 743 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_743_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 743 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_743_ok : checkLimbsB 32 4294967296 1009 1050 743 0 (spComb 0 case2MRow_743 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_744 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 744 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_744_bind : case2MRow_744 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 744 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_744_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 744 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_744_ok : checkLimbsB 32 4294967296 1009 1050 744 0 (spComb 0 case2MRow_744 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_745 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 745 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_745_bind : case2MRow_745 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 745 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_745_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 745 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_745_ok : checkLimbsB 32 4294967296 1009 1050 745 0 (spComb 0 case2MRow_745 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_746 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 746 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_746_bind : case2MRow_746 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 746 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_746_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 746 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_746_ok : checkLimbsB 32 4294967296 1009 1050 746 0 (spComb 0 case2MRow_746 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_747 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 747 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_747_bind : case2MRow_747 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 747 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_747_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 747 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_747_ok : checkLimbsB 32 4294967296 1009 1050 747 0 (spComb 0 case2MRow_747 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_748 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 748 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_748_bind : case2MRow_748 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 748 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_748_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 748 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_748_ok : checkLimbsB 32 4294967296 1009 1050 748 0 (spComb 0 case2MRow_748 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_749 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 749 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_749_bind : case2MRow_749 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 749 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_749_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 749 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_749_ok : checkLimbsB 32 4294967296 1009 1050 749 0 (spComb 0 case2MRow_749 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_750 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 750 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_750_bind : case2MRow_750 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 750 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_750_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 750 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_750_ok : checkLimbsB 32 4294967296 1009 1050 750 0 (spComb 0 case2MRow_750 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_751 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 751 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_751_bind : case2MRow_751 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 751 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_751_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 751 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_751_ok : checkLimbsB 32 4294967296 1009 1050 751 0 (spComb 0 case2MRow_751 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_752 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 752 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_752_bind : case2MRow_752 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 752 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_752_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 752 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_752_ok : checkLimbsB 32 4294967296 1009 1050 752 0 (spComb 0 case2MRow_752 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_753 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 753 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_753_bind : case2MRow_753 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 753 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_753_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 753 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_753_ok : checkLimbsB 32 4294967296 1009 1050 753 0 (spComb 0 case2MRow_753 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_754 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 754 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_754_bind : case2MRow_754 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 754 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_754_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 754 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_754_ok : checkLimbsB 32 4294967296 1009 1050 754 0 (spComb 0 case2MRow_754 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_755 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 755 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_755_bind : case2MRow_755 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 755 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_755_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 755 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_755_ok : checkLimbsB 32 4294967296 1009 1050 755 0 (spComb 0 case2MRow_755 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_756 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 756 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_756_bind : case2MRow_756 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 756 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_756_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 756 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_756_ok : checkLimbsB 32 4294967296 1009 1050 756 0 (spComb 0 case2MRow_756 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_757 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 757 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_757_bind : case2MRow_757 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 757 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_757_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 757 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_757_ok : checkLimbsB 32 4294967296 1009 1050 757 0 (spComb 0 case2MRow_757 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_758 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 758 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_758_bind : case2MRow_758 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 758 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_758_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 758 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_758_ok : checkLimbsB 32 4294967296 1009 1050 758 0 (spComb 0 case2MRow_758 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_759 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 759 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_759_bind : case2MRow_759 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 759 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_759_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 759 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_759_ok : checkLimbsB 32 4294967296 1009 1050 759 0 (spComb 0 case2MRow_759 case2NPacked) = true := case2Product (by decide +kernel)

end Conjectures.Erdos.P931
