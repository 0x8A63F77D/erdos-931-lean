module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_650 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 650 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_650_bind : case7MRow_650 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 650 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_650_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 650 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_650_ok : checkLimbsB 32 4294967296 1009 1601 650 0 (spComb 0 case7MRow_650 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_651 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 651 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_651_bind : case7MRow_651 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 651 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_651_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 651 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_651_ok : checkLimbsB 32 4294967296 1009 1601 651 0 (spComb 0 case7MRow_651 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_652 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 652 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_652_bind : case7MRow_652 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 652 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_652_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 652 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_652_ok : checkLimbsB 32 4294967296 1009 1601 652 0 (spComb 0 case7MRow_652 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_653 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 653 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_653_bind : case7MRow_653 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 653 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_653_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 653 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_653_ok : checkLimbsB 32 4294967296 1009 1601 653 0 (spComb 0 case7MRow_653 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_654 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 654 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_654_bind : case7MRow_654 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 654 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_654_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 654 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_654_ok : checkLimbsB 32 4294967296 1009 1601 654 0 (spComb 0 case7MRow_654 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_655 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 655 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_655_bind : case7MRow_655 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 655 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_655_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 655 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_655_ok : checkLimbsB 32 4294967296 1009 1601 655 0 (spComb 0 case7MRow_655 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_656 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 656 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_656_bind : case7MRow_656 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 656 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_656_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 656 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_656_ok : checkLimbsB 32 4294967296 1009 1601 656 0 (spComb 0 case7MRow_656 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_657 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 657 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_657_bind : case7MRow_657 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 657 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_657_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 657 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_657_ok : checkLimbsB 32 4294967296 1009 1601 657 0 (spComb 0 case7MRow_657 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_658 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 658 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_658_bind : case7MRow_658 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 658 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_658_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 658 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_658_ok : checkLimbsB 32 4294967296 1009 1601 658 0 (spComb 0 case7MRow_658 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_659 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 659 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_659_bind : case7MRow_659 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 659 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_659_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 659 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_659_ok : checkLimbsB 32 4294967296 1009 1601 659 0 (spComb 0 case7MRow_659 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_660 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 660 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_660_bind : case7MRow_660 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 660 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_660_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 660 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_660_ok : checkLimbsB 32 4294967296 1009 1601 660 0 (spComb 0 case7MRow_660 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_661 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 661 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_661_bind : case7MRow_661 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 661 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_661_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 661 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_661_ok : checkLimbsB 32 4294967296 1009 1601 661 0 (spComb 0 case7MRow_661 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_662 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 662 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_662_bind : case7MRow_662 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 662 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_662_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 662 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_662_ok : checkLimbsB 32 4294967296 1009 1601 662 0 (spComb 0 case7MRow_662 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_663 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 663 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_663_bind : case7MRow_663 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 663 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_663_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 663 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_663_ok : checkLimbsB 32 4294967296 1009 1601 663 0 (spComb 0 case7MRow_663 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_664 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 664 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_664_bind : case7MRow_664 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 664 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_664_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 664 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_664_ok : checkLimbsB 32 4294967296 1009 1601 664 0 (spComb 0 case7MRow_664 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_665 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 665 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_665_bind : case7MRow_665 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 665 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_665_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 665 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_665_ok : checkLimbsB 32 4294967296 1009 1601 665 0 (spComb 0 case7MRow_665 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_666 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 666 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_666_bind : case7MRow_666 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 666 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_666_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 666 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_666_ok : checkLimbsB 32 4294967296 1009 1601 666 0 (spComb 0 case7MRow_666 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_667 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 667 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_667_bind : case7MRow_667 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 667 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_667_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 667 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_667_ok : checkLimbsB 32 4294967296 1009 1601 667 0 (spComb 0 case7MRow_667 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_668 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 668 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_668_bind : case7MRow_668 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 668 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_668_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 668 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_668_ok : checkLimbsB 32 4294967296 1009 1601 668 0 (spComb 0 case7MRow_668 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_669 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 669 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_669_bind : case7MRow_669 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 669 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_669_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 669 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_669_ok : checkLimbsB 32 4294967296 1009 1601 669 0 (spComb 0 case7MRow_669 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_670 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 670 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_670_bind : case7MRow_670 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 670 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_670_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 670 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_670_ok : checkLimbsB 32 4294967296 1009 1601 670 0 (spComb 0 case7MRow_670 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_671 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 671 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_671_bind : case7MRow_671 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 671 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_671_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 671 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_671_ok : checkLimbsB 32 4294967296 1009 1601 671 0 (spComb 0 case7MRow_671 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_17 : List (List ℕ) := [
  case7MRow_650, case7MRow_651, case7MRow_652, case7MRow_653, case7MRow_654, case7MRow_655, case7MRow_656, case7MRow_657,
  case7MRow_658, case7MRow_659, case7MRow_660, case7MRow_661, case7MRow_662, case7MRow_663, case7MRow_664, case7MRow_665,
  case7MRow_666, case7MRow_667, case7MRow_668, case7MRow_669, case7MRow_670, case7MRow_671
]
theorem case7MRows_17_len : case7MRows_17.length = 22 := by simp only [case7MRows_17, List.length_cons, List.length_nil]

theorem case7NBound_c17 (i : ℕ) (h1 : 650 ≤ i) (h2 : i < 672) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 661
    (Packed53.rangeSplit 655
      (Packed53.rangeSplit 652
        (Packed53.rangeSplit 651
          (Packed53.rangeOne case7NBound_650_ok)
          (Packed53.rangeOne case7NBound_651_ok))
        (Packed53.rangeSplit 653
          (Packed53.rangeOne case7NBound_652_ok)
          (Packed53.rangeSplit 654
            (Packed53.rangeOne case7NBound_653_ok)
            (Packed53.rangeOne case7NBound_654_ok))))
      (Packed53.rangeSplit 658
        (Packed53.rangeSplit 656
          (Packed53.rangeOne case7NBound_655_ok)
          (Packed53.rangeSplit 657
            (Packed53.rangeOne case7NBound_656_ok)
            (Packed53.rangeOne case7NBound_657_ok)))
        (Packed53.rangeSplit 659
          (Packed53.rangeOne case7NBound_658_ok)
          (Packed53.rangeSplit 660
            (Packed53.rangeOne case7NBound_659_ok)
            (Packed53.rangeOne case7NBound_660_ok)))))
    (Packed53.rangeSplit 666
      (Packed53.rangeSplit 663
        (Packed53.rangeSplit 662
          (Packed53.rangeOne case7NBound_661_ok)
          (Packed53.rangeOne case7NBound_662_ok))
        (Packed53.rangeSplit 664
          (Packed53.rangeOne case7NBound_663_ok)
          (Packed53.rangeSplit 665
            (Packed53.rangeOne case7NBound_664_ok)
            (Packed53.rangeOne case7NBound_665_ok))))
      (Packed53.rangeSplit 669
        (Packed53.rangeSplit 667
          (Packed53.rangeOne case7NBound_666_ok)
          (Packed53.rangeSplit 668
            (Packed53.rangeOne case7NBound_667_ok)
            (Packed53.rangeOne case7NBound_668_ok)))
        (Packed53.rangeSplit 670
          (Packed53.rangeOne case7NBound_669_ok)
          (Packed53.rangeSplit 671
            (Packed53.rangeOne case7NBound_670_ok)
            (Packed53.rangeOne case7NBound_671_ok))))))

theorem case7MRow_bind_c17 (i : ℕ) (h1 : 650 ≤ i) (h2 : i < 672) :
    case7MRows_17.getD (i - 650) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 661
    (Packed53.rangeSplit 655
      (Packed53.rangeSplit 652
        (Packed53.rangeSplit 651
          (Packed53.rangeOne case7MRow_650_bind)
          (Packed53.rangeOne case7MRow_651_bind))
        (Packed53.rangeSplit 653
          (Packed53.rangeOne case7MRow_652_bind)
          (Packed53.rangeSplit 654
            (Packed53.rangeOne case7MRow_653_bind)
            (Packed53.rangeOne case7MRow_654_bind))))
      (Packed53.rangeSplit 658
        (Packed53.rangeSplit 656
          (Packed53.rangeOne case7MRow_655_bind)
          (Packed53.rangeSplit 657
            (Packed53.rangeOne case7MRow_656_bind)
            (Packed53.rangeOne case7MRow_657_bind)))
        (Packed53.rangeSplit 659
          (Packed53.rangeOne case7MRow_658_bind)
          (Packed53.rangeSplit 660
            (Packed53.rangeOne case7MRow_659_bind)
            (Packed53.rangeOne case7MRow_660_bind)))))
    (Packed53.rangeSplit 666
      (Packed53.rangeSplit 663
        (Packed53.rangeSplit 662
          (Packed53.rangeOne case7MRow_661_bind)
          (Packed53.rangeOne case7MRow_662_bind))
        (Packed53.rangeSplit 664
          (Packed53.rangeOne case7MRow_663_bind)
          (Packed53.rangeSplit 665
            (Packed53.rangeOne case7MRow_664_bind)
            (Packed53.rangeOne case7MRow_665_bind))))
      (Packed53.rangeSplit 669
        (Packed53.rangeSplit 667
          (Packed53.rangeOne case7MRow_666_bind)
          (Packed53.rangeSplit 668
            (Packed53.rangeOne case7MRow_667_bind)
            (Packed53.rangeOne case7MRow_668_bind)))
        (Packed53.rangeSplit 670
          (Packed53.rangeOne case7MRow_669_bind)
          (Packed53.rangeSplit 671
            (Packed53.rangeOne case7MRow_670_bind)
            (Packed53.rangeOne case7MRow_671_bind))))))

theorem case7Row_ok_c17 (i : ℕ) (h1 : 650 ≤ i) (h2 : i < 672) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_17.getD (i - 650) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 661
    (Packed53.rangeSplit 655
      (Packed53.rangeSplit 652
        (Packed53.rangeSplit 651
          (Packed53.rangeOne case7Row_650_ok)
          (Packed53.rangeOne case7Row_651_ok))
        (Packed53.rangeSplit 653
          (Packed53.rangeOne case7Row_652_ok)
          (Packed53.rangeSplit 654
            (Packed53.rangeOne case7Row_653_ok)
            (Packed53.rangeOne case7Row_654_ok))))
      (Packed53.rangeSplit 658
        (Packed53.rangeSplit 656
          (Packed53.rangeOne case7Row_655_ok)
          (Packed53.rangeSplit 657
            (Packed53.rangeOne case7Row_656_ok)
            (Packed53.rangeOne case7Row_657_ok)))
        (Packed53.rangeSplit 659
          (Packed53.rangeOne case7Row_658_ok)
          (Packed53.rangeSplit 660
            (Packed53.rangeOne case7Row_659_ok)
            (Packed53.rangeOne case7Row_660_ok)))))
    (Packed53.rangeSplit 666
      (Packed53.rangeSplit 663
        (Packed53.rangeSplit 662
          (Packed53.rangeOne case7Row_661_ok)
          (Packed53.rangeOne case7Row_662_ok))
        (Packed53.rangeSplit 664
          (Packed53.rangeOne case7Row_663_ok)
          (Packed53.rangeSplit 665
            (Packed53.rangeOne case7Row_664_ok)
            (Packed53.rangeOne case7Row_665_ok))))
      (Packed53.rangeSplit 669
        (Packed53.rangeSplit 667
          (Packed53.rangeOne case7Row_666_ok)
          (Packed53.rangeSplit 668
            (Packed53.rangeOne case7Row_667_ok)
            (Packed53.rangeOne case7Row_668_ok)))
        (Packed53.rangeSplit 670
          (Packed53.rangeOne case7Row_669_ok)
          (Packed53.rangeSplit 671
            (Packed53.rangeOne case7Row_670_ok)
            (Packed53.rangeOne case7Row_671_ok))))))

end Conjectures.Erdos.P931
