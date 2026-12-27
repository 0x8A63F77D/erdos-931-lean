module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_627 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 627 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_627_bind : case7MRow_627 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 627 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_627_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 627 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_627_ok : checkLimbsB 32 4294967296 1009 1601 627 0 (spComb 0 case7MRow_627 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_628 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 628 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_628_bind : case7MRow_628 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 628 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_628_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 628 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_628_ok : checkLimbsB 32 4294967296 1009 1601 628 0 (spComb 0 case7MRow_628 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_629 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 629 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_629_bind : case7MRow_629 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 629 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_629_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 629 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_629_ok : checkLimbsB 32 4294967296 1009 1601 629 0 (spComb 0 case7MRow_629 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_630 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 630 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_630_bind : case7MRow_630 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 630 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_630_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 630 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_630_ok : checkLimbsB 32 4294967296 1009 1601 630 0 (spComb 0 case7MRow_630 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_631 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 631 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_631_bind : case7MRow_631 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 631 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_631_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 631 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_631_ok : checkLimbsB 32 4294967296 1009 1601 631 0 (spComb 0 case7MRow_631 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_632 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 632 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_632_bind : case7MRow_632 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 632 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_632_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 632 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_632_ok : checkLimbsB 32 4294967296 1009 1601 632 0 (spComb 0 case7MRow_632 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_633 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 633 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_633_bind : case7MRow_633 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 633 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_633_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 633 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_633_ok : checkLimbsB 32 4294967296 1009 1601 633 0 (spComb 0 case7MRow_633 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_634 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 634 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_634_bind : case7MRow_634 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 634 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_634_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 634 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_634_ok : checkLimbsB 32 4294967296 1009 1601 634 0 (spComb 0 case7MRow_634 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_635 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 635 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_635_bind : case7MRow_635 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 635 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_635_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 635 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_635_ok : checkLimbsB 32 4294967296 1009 1601 635 0 (spComb 0 case7MRow_635 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_636 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 636 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_636_bind : case7MRow_636 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 636 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_636_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 636 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_636_ok : checkLimbsB 32 4294967296 1009 1601 636 0 (spComb 0 case7MRow_636 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_637 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 637 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_637_bind : case7MRow_637 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 637 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_637_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 637 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_637_ok : checkLimbsB 32 4294967296 1009 1601 637 0 (spComb 0 case7MRow_637 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_638 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 638 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_638_bind : case7MRow_638 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 638 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_638_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 638 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_638_ok : checkLimbsB 32 4294967296 1009 1601 638 0 (spComb 0 case7MRow_638 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_639 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 639 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_639_bind : case7MRow_639 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 639 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_639_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 639 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_639_ok : checkLimbsB 32 4294967296 1009 1601 639 0 (spComb 0 case7MRow_639 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_640 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 640 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_640_bind : case7MRow_640 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 640 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_640_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 640 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_640_ok : checkLimbsB 32 4294967296 1009 1601 640 0 (spComb 0 case7MRow_640 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_641 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 641 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_641_bind : case7MRow_641 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 641 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_641_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 641 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_641_ok : checkLimbsB 32 4294967296 1009 1601 641 0 (spComb 0 case7MRow_641 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_642 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 642 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_642_bind : case7MRow_642 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 642 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_642_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 642 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_642_ok : checkLimbsB 32 4294967296 1009 1601 642 0 (spComb 0 case7MRow_642 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_643 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 643 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_643_bind : case7MRow_643 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 643 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_643_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 643 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_643_ok : checkLimbsB 32 4294967296 1009 1601 643 0 (spComb 0 case7MRow_643 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_644 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 644 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_644_bind : case7MRow_644 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 644 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_644_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 644 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_644_ok : checkLimbsB 32 4294967296 1009 1601 644 0 (spComb 0 case7MRow_644 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_645 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 645 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_645_bind : case7MRow_645 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 645 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_645_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 645 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_645_ok : checkLimbsB 32 4294967296 1009 1601 645 0 (spComb 0 case7MRow_645 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_646 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 646 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_646_bind : case7MRow_646 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 646 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_646_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 646 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_646_ok : checkLimbsB 32 4294967296 1009 1601 646 0 (spComb 0 case7MRow_646 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_647 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 647 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_647_bind : case7MRow_647 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 647 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_647_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 647 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_647_ok : checkLimbsB 32 4294967296 1009 1601 647 0 (spComb 0 case7MRow_647 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_648 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 648 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_648_bind : case7MRow_648 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 648 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_648_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 648 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_648_ok : checkLimbsB 32 4294967296 1009 1601 648 0 (spComb 0 case7MRow_648 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_649 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 649 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_649_bind : case7MRow_649 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 649 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_649_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 649 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_649_ok : checkLimbsB 32 4294967296 1009 1601 649 0 (spComb 0 case7MRow_649 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_16 : List (List ℕ) := [
  case7MRow_627, case7MRow_628, case7MRow_629, case7MRow_630, case7MRow_631, case7MRow_632, case7MRow_633, case7MRow_634,
  case7MRow_635, case7MRow_636, case7MRow_637, case7MRow_638, case7MRow_639, case7MRow_640, case7MRow_641, case7MRow_642,
  case7MRow_643, case7MRow_644, case7MRow_645, case7MRow_646, case7MRow_647, case7MRow_648, case7MRow_649
]
theorem case7MRows_16_len : case7MRows_16.length = 23 := by simp only [case7MRows_16, List.length_cons, List.length_nil]

theorem case7NBound_c16 (i : ℕ) (h1 : 627 ≤ i) (h2 : i < 650) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 638
    (Packed53.rangeSplit 632
      (Packed53.rangeSplit 629
        (Packed53.rangeSplit 628
          (Packed53.rangeOne case7NBound_627_ok)
          (Packed53.rangeOne case7NBound_628_ok))
        (Packed53.rangeSplit 630
          (Packed53.rangeOne case7NBound_629_ok)
          (Packed53.rangeSplit 631
            (Packed53.rangeOne case7NBound_630_ok)
            (Packed53.rangeOne case7NBound_631_ok))))
      (Packed53.rangeSplit 635
        (Packed53.rangeSplit 633
          (Packed53.rangeOne case7NBound_632_ok)
          (Packed53.rangeSplit 634
            (Packed53.rangeOne case7NBound_633_ok)
            (Packed53.rangeOne case7NBound_634_ok)))
        (Packed53.rangeSplit 636
          (Packed53.rangeOne case7NBound_635_ok)
          (Packed53.rangeSplit 637
            (Packed53.rangeOne case7NBound_636_ok)
            (Packed53.rangeOne case7NBound_637_ok)))))
    (Packed53.rangeSplit 644
      (Packed53.rangeSplit 641
        (Packed53.rangeSplit 639
          (Packed53.rangeOne case7NBound_638_ok)
          (Packed53.rangeSplit 640
            (Packed53.rangeOne case7NBound_639_ok)
            (Packed53.rangeOne case7NBound_640_ok)))
        (Packed53.rangeSplit 642
          (Packed53.rangeOne case7NBound_641_ok)
          (Packed53.rangeSplit 643
            (Packed53.rangeOne case7NBound_642_ok)
            (Packed53.rangeOne case7NBound_643_ok))))
      (Packed53.rangeSplit 647
        (Packed53.rangeSplit 645
          (Packed53.rangeOne case7NBound_644_ok)
          (Packed53.rangeSplit 646
            (Packed53.rangeOne case7NBound_645_ok)
            (Packed53.rangeOne case7NBound_646_ok)))
        (Packed53.rangeSplit 648
          (Packed53.rangeOne case7NBound_647_ok)
          (Packed53.rangeSplit 649
            (Packed53.rangeOne case7NBound_648_ok)
            (Packed53.rangeOne case7NBound_649_ok))))))

theorem case7MRow_bind_c16 (i : ℕ) (h1 : 627 ≤ i) (h2 : i < 650) :
    case7MRows_16.getD (i - 627) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 638
    (Packed53.rangeSplit 632
      (Packed53.rangeSplit 629
        (Packed53.rangeSplit 628
          (Packed53.rangeOne case7MRow_627_bind)
          (Packed53.rangeOne case7MRow_628_bind))
        (Packed53.rangeSplit 630
          (Packed53.rangeOne case7MRow_629_bind)
          (Packed53.rangeSplit 631
            (Packed53.rangeOne case7MRow_630_bind)
            (Packed53.rangeOne case7MRow_631_bind))))
      (Packed53.rangeSplit 635
        (Packed53.rangeSplit 633
          (Packed53.rangeOne case7MRow_632_bind)
          (Packed53.rangeSplit 634
            (Packed53.rangeOne case7MRow_633_bind)
            (Packed53.rangeOne case7MRow_634_bind)))
        (Packed53.rangeSplit 636
          (Packed53.rangeOne case7MRow_635_bind)
          (Packed53.rangeSplit 637
            (Packed53.rangeOne case7MRow_636_bind)
            (Packed53.rangeOne case7MRow_637_bind)))))
    (Packed53.rangeSplit 644
      (Packed53.rangeSplit 641
        (Packed53.rangeSplit 639
          (Packed53.rangeOne case7MRow_638_bind)
          (Packed53.rangeSplit 640
            (Packed53.rangeOne case7MRow_639_bind)
            (Packed53.rangeOne case7MRow_640_bind)))
        (Packed53.rangeSplit 642
          (Packed53.rangeOne case7MRow_641_bind)
          (Packed53.rangeSplit 643
            (Packed53.rangeOne case7MRow_642_bind)
            (Packed53.rangeOne case7MRow_643_bind))))
      (Packed53.rangeSplit 647
        (Packed53.rangeSplit 645
          (Packed53.rangeOne case7MRow_644_bind)
          (Packed53.rangeSplit 646
            (Packed53.rangeOne case7MRow_645_bind)
            (Packed53.rangeOne case7MRow_646_bind)))
        (Packed53.rangeSplit 648
          (Packed53.rangeOne case7MRow_647_bind)
          (Packed53.rangeSplit 649
            (Packed53.rangeOne case7MRow_648_bind)
            (Packed53.rangeOne case7MRow_649_bind))))))

theorem case7Row_ok_c16 (i : ℕ) (h1 : 627 ≤ i) (h2 : i < 650) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_16.getD (i - 627) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 638
    (Packed53.rangeSplit 632
      (Packed53.rangeSplit 629
        (Packed53.rangeSplit 628
          (Packed53.rangeOne case7Row_627_ok)
          (Packed53.rangeOne case7Row_628_ok))
        (Packed53.rangeSplit 630
          (Packed53.rangeOne case7Row_629_ok)
          (Packed53.rangeSplit 631
            (Packed53.rangeOne case7Row_630_ok)
            (Packed53.rangeOne case7Row_631_ok))))
      (Packed53.rangeSplit 635
        (Packed53.rangeSplit 633
          (Packed53.rangeOne case7Row_632_ok)
          (Packed53.rangeSplit 634
            (Packed53.rangeOne case7Row_633_ok)
            (Packed53.rangeOne case7Row_634_ok)))
        (Packed53.rangeSplit 636
          (Packed53.rangeOne case7Row_635_ok)
          (Packed53.rangeSplit 637
            (Packed53.rangeOne case7Row_636_ok)
            (Packed53.rangeOne case7Row_637_ok)))))
    (Packed53.rangeSplit 644
      (Packed53.rangeSplit 641
        (Packed53.rangeSplit 639
          (Packed53.rangeOne case7Row_638_ok)
          (Packed53.rangeSplit 640
            (Packed53.rangeOne case7Row_639_ok)
            (Packed53.rangeOne case7Row_640_ok)))
        (Packed53.rangeSplit 642
          (Packed53.rangeOne case7Row_641_ok)
          (Packed53.rangeSplit 643
            (Packed53.rangeOne case7Row_642_ok)
            (Packed53.rangeOne case7Row_643_ok))))
      (Packed53.rangeSplit 647
        (Packed53.rangeSplit 645
          (Packed53.rangeOne case7Row_644_ok)
          (Packed53.rangeSplit 646
            (Packed53.rangeOne case7Row_645_ok)
            (Packed53.rangeOne case7Row_646_ok)))
        (Packed53.rangeSplit 648
          (Packed53.rangeOne case7Row_647_ok)
          (Packed53.rangeSplit 649
            (Packed53.rangeOne case7Row_648_ok)
            (Packed53.rangeOne case7Row_649_ok))))))

end Conjectures.Erdos.P931
