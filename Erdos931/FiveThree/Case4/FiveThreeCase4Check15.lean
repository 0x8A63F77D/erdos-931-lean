module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_601 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 601 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_601_bind : case4MRow_601 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 601 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_601_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 601 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_601_ok : checkLimbsB 32 4294967296 1009 1664 601 0 (spComb 0 case4MRow_601 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_602 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 602 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_602_bind : case4MRow_602 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 602 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_602_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 602 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_602_ok : checkLimbsB 32 4294967296 1009 1664 602 0 (spComb 0 case4MRow_602 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_603 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 603 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_603_bind : case4MRow_603 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 603 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_603_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 603 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_603_ok : checkLimbsB 32 4294967296 1009 1664 603 0 (spComb 0 case4MRow_603 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_604 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 604 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_604_bind : case4MRow_604 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 604 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_604_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 604 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_604_ok : checkLimbsB 32 4294967296 1009 1664 604 0 (spComb 0 case4MRow_604 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_605 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 605 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_605_bind : case4MRow_605 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 605 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_605_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 605 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_605_ok : checkLimbsB 32 4294967296 1009 1664 605 0 (spComb 0 case4MRow_605 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_606 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 606 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_606_bind : case4MRow_606 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 606 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_606_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 606 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_606_ok : checkLimbsB 32 4294967296 1009 1664 606 0 (spComb 0 case4MRow_606 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_607 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 607 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_607_bind : case4MRow_607 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 607 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_607_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 607 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_607_ok : checkLimbsB 32 4294967296 1009 1664 607 0 (spComb 0 case4MRow_607 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_608 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 608 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_608_bind : case4MRow_608 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 608 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_608_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 608 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_608_ok : checkLimbsB 32 4294967296 1009 1664 608 0 (spComb 0 case4MRow_608 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_609 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 609 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_609_bind : case4MRow_609 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 609 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_609_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 609 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_609_ok : checkLimbsB 32 4294967296 1009 1664 609 0 (spComb 0 case4MRow_609 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_610 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 610 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_610_bind : case4MRow_610 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 610 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_610_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 610 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_610_ok : checkLimbsB 32 4294967296 1009 1664 610 0 (spComb 0 case4MRow_610 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_611 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 611 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_611_bind : case4MRow_611 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 611 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_611_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 611 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_611_ok : checkLimbsB 32 4294967296 1009 1664 611 0 (spComb 0 case4MRow_611 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_612 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 612 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_612_bind : case4MRow_612 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 612 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_612_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 612 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_612_ok : checkLimbsB 32 4294967296 1009 1664 612 0 (spComb 0 case4MRow_612 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_613 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 613 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_613_bind : case4MRow_613 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 613 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_613_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 613 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_613_ok : checkLimbsB 32 4294967296 1009 1664 613 0 (spComb 0 case4MRow_613 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_614 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 614 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_614_bind : case4MRow_614 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 614 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_614_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 614 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_614_ok : checkLimbsB 32 4294967296 1009 1664 614 0 (spComb 0 case4MRow_614 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_615 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 615 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_615_bind : case4MRow_615 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 615 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_615_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 615 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_615_ok : checkLimbsB 32 4294967296 1009 1664 615 0 (spComb 0 case4MRow_615 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_616 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 616 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_616_bind : case4MRow_616 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 616 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_616_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 616 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_616_ok : checkLimbsB 32 4294967296 1009 1664 616 0 (spComb 0 case4MRow_616 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_617 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 617 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_617_bind : case4MRow_617 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 617 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_617_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 617 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_617_ok : checkLimbsB 32 4294967296 1009 1664 617 0 (spComb 0 case4MRow_617 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_618 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 618 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_618_bind : case4MRow_618 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 618 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_618_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 618 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_618_ok : checkLimbsB 32 4294967296 1009 1664 618 0 (spComb 0 case4MRow_618 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_619 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 619 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_619_bind : case4MRow_619 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 619 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_619_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 619 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_619_ok : checkLimbsB 32 4294967296 1009 1664 619 0 (spComb 0 case4MRow_619 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_620 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 620 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_620_bind : case4MRow_620 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 620 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_620_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 620 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_620_ok : checkLimbsB 32 4294967296 1009 1664 620 0 (spComb 0 case4MRow_620 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_621 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 621 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_621_bind : case4MRow_621 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 621 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_621_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 621 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_621_ok : checkLimbsB 32 4294967296 1009 1664 621 0 (spComb 0 case4MRow_621 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_622 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 622 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_622_bind : case4MRow_622 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 622 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_622_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 622 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_622_ok : checkLimbsB 32 4294967296 1009 1664 622 0 (spComb 0 case4MRow_622 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_623 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 623 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_623_bind : case4MRow_623 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 623 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_623_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 623 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_623_ok : checkLimbsB 32 4294967296 1009 1664 623 0 (spComb 0 case4MRow_623 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_15 : List (List ℕ) := [
  case4MRow_601, case4MRow_602, case4MRow_603, case4MRow_604, case4MRow_605, case4MRow_606, case4MRow_607, case4MRow_608,
  case4MRow_609, case4MRow_610, case4MRow_611, case4MRow_612, case4MRow_613, case4MRow_614, case4MRow_615, case4MRow_616,
  case4MRow_617, case4MRow_618, case4MRow_619, case4MRow_620, case4MRow_621, case4MRow_622, case4MRow_623
]
theorem case4MRows_15_len : case4MRows_15.length = 23 := by simp only [case4MRows_15, List.length_cons, List.length_nil]

theorem case4NBound_c15 (i : ℕ) (h1 : 601 ≤ i) (h2 : i < 624) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 612
    (Packed53.rangeSplit 606
      (Packed53.rangeSplit 603
        (Packed53.rangeSplit 602
          (Packed53.rangeOne case4NBound_601_ok)
          (Packed53.rangeOne case4NBound_602_ok))
        (Packed53.rangeSplit 604
          (Packed53.rangeOne case4NBound_603_ok)
          (Packed53.rangeSplit 605
            (Packed53.rangeOne case4NBound_604_ok)
            (Packed53.rangeOne case4NBound_605_ok))))
      (Packed53.rangeSplit 609
        (Packed53.rangeSplit 607
          (Packed53.rangeOne case4NBound_606_ok)
          (Packed53.rangeSplit 608
            (Packed53.rangeOne case4NBound_607_ok)
            (Packed53.rangeOne case4NBound_608_ok)))
        (Packed53.rangeSplit 610
          (Packed53.rangeOne case4NBound_609_ok)
          (Packed53.rangeSplit 611
            (Packed53.rangeOne case4NBound_610_ok)
            (Packed53.rangeOne case4NBound_611_ok)))))
    (Packed53.rangeSplit 618
      (Packed53.rangeSplit 615
        (Packed53.rangeSplit 613
          (Packed53.rangeOne case4NBound_612_ok)
          (Packed53.rangeSplit 614
            (Packed53.rangeOne case4NBound_613_ok)
            (Packed53.rangeOne case4NBound_614_ok)))
        (Packed53.rangeSplit 616
          (Packed53.rangeOne case4NBound_615_ok)
          (Packed53.rangeSplit 617
            (Packed53.rangeOne case4NBound_616_ok)
            (Packed53.rangeOne case4NBound_617_ok))))
      (Packed53.rangeSplit 621
        (Packed53.rangeSplit 619
          (Packed53.rangeOne case4NBound_618_ok)
          (Packed53.rangeSplit 620
            (Packed53.rangeOne case4NBound_619_ok)
            (Packed53.rangeOne case4NBound_620_ok)))
        (Packed53.rangeSplit 622
          (Packed53.rangeOne case4NBound_621_ok)
          (Packed53.rangeSplit 623
            (Packed53.rangeOne case4NBound_622_ok)
            (Packed53.rangeOne case4NBound_623_ok))))))

theorem case4MRow_bind_c15 (i : ℕ) (h1 : 601 ≤ i) (h2 : i < 624) :
    case4MRows_15.getD (i - 601) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 612
    (Packed53.rangeSplit 606
      (Packed53.rangeSplit 603
        (Packed53.rangeSplit 602
          (Packed53.rangeOne case4MRow_601_bind)
          (Packed53.rangeOne case4MRow_602_bind))
        (Packed53.rangeSplit 604
          (Packed53.rangeOne case4MRow_603_bind)
          (Packed53.rangeSplit 605
            (Packed53.rangeOne case4MRow_604_bind)
            (Packed53.rangeOne case4MRow_605_bind))))
      (Packed53.rangeSplit 609
        (Packed53.rangeSplit 607
          (Packed53.rangeOne case4MRow_606_bind)
          (Packed53.rangeSplit 608
            (Packed53.rangeOne case4MRow_607_bind)
            (Packed53.rangeOne case4MRow_608_bind)))
        (Packed53.rangeSplit 610
          (Packed53.rangeOne case4MRow_609_bind)
          (Packed53.rangeSplit 611
            (Packed53.rangeOne case4MRow_610_bind)
            (Packed53.rangeOne case4MRow_611_bind)))))
    (Packed53.rangeSplit 618
      (Packed53.rangeSplit 615
        (Packed53.rangeSplit 613
          (Packed53.rangeOne case4MRow_612_bind)
          (Packed53.rangeSplit 614
            (Packed53.rangeOne case4MRow_613_bind)
            (Packed53.rangeOne case4MRow_614_bind)))
        (Packed53.rangeSplit 616
          (Packed53.rangeOne case4MRow_615_bind)
          (Packed53.rangeSplit 617
            (Packed53.rangeOne case4MRow_616_bind)
            (Packed53.rangeOne case4MRow_617_bind))))
      (Packed53.rangeSplit 621
        (Packed53.rangeSplit 619
          (Packed53.rangeOne case4MRow_618_bind)
          (Packed53.rangeSplit 620
            (Packed53.rangeOne case4MRow_619_bind)
            (Packed53.rangeOne case4MRow_620_bind)))
        (Packed53.rangeSplit 622
          (Packed53.rangeOne case4MRow_621_bind)
          (Packed53.rangeSplit 623
            (Packed53.rangeOne case4MRow_622_bind)
            (Packed53.rangeOne case4MRow_623_bind))))))

theorem case4Row_ok_c15 (i : ℕ) (h1 : 601 ≤ i) (h2 : i < 624) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_15.getD (i - 601) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 612
    (Packed53.rangeSplit 606
      (Packed53.rangeSplit 603
        (Packed53.rangeSplit 602
          (Packed53.rangeOne case4Row_601_ok)
          (Packed53.rangeOne case4Row_602_ok))
        (Packed53.rangeSplit 604
          (Packed53.rangeOne case4Row_603_ok)
          (Packed53.rangeSplit 605
            (Packed53.rangeOne case4Row_604_ok)
            (Packed53.rangeOne case4Row_605_ok))))
      (Packed53.rangeSplit 609
        (Packed53.rangeSplit 607
          (Packed53.rangeOne case4Row_606_ok)
          (Packed53.rangeSplit 608
            (Packed53.rangeOne case4Row_607_ok)
            (Packed53.rangeOne case4Row_608_ok)))
        (Packed53.rangeSplit 610
          (Packed53.rangeOne case4Row_609_ok)
          (Packed53.rangeSplit 611
            (Packed53.rangeOne case4Row_610_ok)
            (Packed53.rangeOne case4Row_611_ok)))))
    (Packed53.rangeSplit 618
      (Packed53.rangeSplit 615
        (Packed53.rangeSplit 613
          (Packed53.rangeOne case4Row_612_ok)
          (Packed53.rangeSplit 614
            (Packed53.rangeOne case4Row_613_ok)
            (Packed53.rangeOne case4Row_614_ok)))
        (Packed53.rangeSplit 616
          (Packed53.rangeOne case4Row_615_ok)
          (Packed53.rangeSplit 617
            (Packed53.rangeOne case4Row_616_ok)
            (Packed53.rangeOne case4Row_617_ok))))
      (Packed53.rangeSplit 621
        (Packed53.rangeSplit 619
          (Packed53.rangeOne case4Row_618_ok)
          (Packed53.rangeSplit 620
            (Packed53.rangeOne case4Row_619_ok)
            (Packed53.rangeOne case4Row_620_ok)))
        (Packed53.rangeSplit 622
          (Packed53.rangeOne case4Row_621_ok)
          (Packed53.rangeSplit 623
            (Packed53.rangeOne case4Row_622_ok)
            (Packed53.rangeOne case4Row_623_ok))))))

end Conjectures.Erdos.P931
