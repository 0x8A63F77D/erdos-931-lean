module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_618 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 618 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_618_bind : case9MRow_618 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 618 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_618_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 618 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_618_ok : checkLimbsB 32 4294967296 1009 1919 618 0 (spComb 0 case9MRow_618 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_619 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 619 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_619_bind : case9MRow_619 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 619 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_619_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 619 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_619_ok : checkLimbsB 32 4294967296 1009 1919 619 0 (spComb 0 case9MRow_619 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_620 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 620 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_620_bind : case9MRow_620 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 620 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_620_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 620 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_620_ok : checkLimbsB 32 4294967296 1009 1919 620 0 (spComb 0 case9MRow_620 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_621 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 621 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_621_bind : case9MRow_621 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 621 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_621_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 621 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_621_ok : checkLimbsB 32 4294967296 1009 1919 621 0 (spComb 0 case9MRow_621 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_622 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 622 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_622_bind : case9MRow_622 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 622 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_622_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 622 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_622_ok : checkLimbsB 32 4294967296 1009 1919 622 0 (spComb 0 case9MRow_622 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_623 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 623 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_623_bind : case9MRow_623 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 623 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_623_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 623 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_623_ok : checkLimbsB 32 4294967296 1009 1919 623 0 (spComb 0 case9MRow_623 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_624 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 624 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_624_bind : case9MRow_624 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 624 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_624_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 624 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_624_ok : checkLimbsB 32 4294967296 1009 1919 624 0 (spComb 0 case9MRow_624 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_625 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 625 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_625_bind : case9MRow_625 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 625 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_625_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 625 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_625_ok : checkLimbsB 32 4294967296 1009 1919 625 0 (spComb 0 case9MRow_625 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_626 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 626 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_626_bind : case9MRow_626 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 626 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_626_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 626 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_626_ok : checkLimbsB 32 4294967296 1009 1919 626 0 (spComb 0 case9MRow_626 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_627 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 627 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_627_bind : case9MRow_627 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 627 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_627_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 627 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_627_ok : checkLimbsB 32 4294967296 1009 1919 627 0 (spComb 0 case9MRow_627 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_628 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 628 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_628_bind : case9MRow_628 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 628 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_628_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 628 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_628_ok : checkLimbsB 32 4294967296 1009 1919 628 0 (spComb 0 case9MRow_628 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_629 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 629 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_629_bind : case9MRow_629 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 629 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_629_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 629 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_629_ok : checkLimbsB 32 4294967296 1009 1919 629 0 (spComb 0 case9MRow_629 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_630 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 630 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_630_bind : case9MRow_630 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 630 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_630_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 630 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_630_ok : checkLimbsB 32 4294967296 1009 1919 630 0 (spComb 0 case9MRow_630 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_631 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 631 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_631_bind : case9MRow_631 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 631 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_631_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 631 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_631_ok : checkLimbsB 32 4294967296 1009 1919 631 0 (spComb 0 case9MRow_631 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_632 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 632 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_632_bind : case9MRow_632 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 632 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_632_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 632 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_632_ok : checkLimbsB 32 4294967296 1009 1919 632 0 (spComb 0 case9MRow_632 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_633 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 633 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_633_bind : case9MRow_633 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 633 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_633_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 633 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_633_ok : checkLimbsB 32 4294967296 1009 1919 633 0 (spComb 0 case9MRow_633 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_634 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 634 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_634_bind : case9MRow_634 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 634 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_634_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 634 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_634_ok : checkLimbsB 32 4294967296 1009 1919 634 0 (spComb 0 case9MRow_634 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_635 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 635 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_635_bind : case9MRow_635 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 635 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_635_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 635 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_635_ok : checkLimbsB 32 4294967296 1009 1919 635 0 (spComb 0 case9MRow_635 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_636 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 636 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_636_bind : case9MRow_636 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 636 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_636_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 636 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_636_ok : checkLimbsB 32 4294967296 1009 1919 636 0 (spComb 0 case9MRow_636 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_637 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 637 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_637_bind : case9MRow_637 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 637 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_637_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 637 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_637_ok : checkLimbsB 32 4294967296 1009 1919 637 0 (spComb 0 case9MRow_637 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_638 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 638 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_638_bind : case9MRow_638 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 638 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_638_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 638 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_638_ok : checkLimbsB 32 4294967296 1009 1919 638 0 (spComb 0 case9MRow_638 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_639 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 639 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_639_bind : case9MRow_639 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 639 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_639_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 639 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_639_ok : checkLimbsB 32 4294967296 1009 1919 639 0 (spComb 0 case9MRow_639 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_640 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 640 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_640_bind : case9MRow_640 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 640 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_640_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 640 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_640_ok : checkLimbsB 32 4294967296 1009 1919 640 0 (spComb 0 case9MRow_640 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_641 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 641 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_641_bind : case9MRow_641 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 641 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_641_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 641 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_641_ok : checkLimbsB 32 4294967296 1009 1919 641 0 (spComb 0 case9MRow_641 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_642 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 642 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_642_bind : case9MRow_642 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 642 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_642_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 642 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_642_ok : checkLimbsB 32 4294967296 1009 1919 642 0 (spComb 0 case9MRow_642 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_643 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 643 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_643_bind : case9MRow_643 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 643 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_643_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 643 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_643_ok : checkLimbsB 32 4294967296 1009 1919 643 0 (spComb 0 case9MRow_643 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_644 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 644 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_644_bind : case9MRow_644 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 644 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_644_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 644 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_644_ok : checkLimbsB 32 4294967296 1009 1919 644 0 (spComb 0 case9MRow_644 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_645 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 645 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_645_bind : case9MRow_645 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 645 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_645_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 645 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_645_ok : checkLimbsB 32 4294967296 1009 1919 645 0 (spComb 0 case9MRow_645 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_646 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 646 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_646_bind : case9MRow_646 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 646 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_646_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 646 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_646_ok : checkLimbsB 32 4294967296 1009 1919 646 0 (spComb 0 case9MRow_646 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
