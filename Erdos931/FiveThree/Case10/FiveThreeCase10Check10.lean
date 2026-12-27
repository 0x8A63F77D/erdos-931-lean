module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case10.FiveThreeCase10NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case10MRow_600 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 600 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_600_bind : case10MRow_600 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 600 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_600_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 600 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_600_ok : checkLimbsB 32 4294967296 1009 1017 600 0 (spComb 0 case10MRow_600 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_601 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 601 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_601_bind : case10MRow_601 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 601 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_601_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 601 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_601_ok : checkLimbsB 32 4294967296 1009 1017 601 0 (spComb 0 case10MRow_601 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_602 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 602 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_602_bind : case10MRow_602 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 602 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_602_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 602 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_602_ok : checkLimbsB 32 4294967296 1009 1017 602 0 (spComb 0 case10MRow_602 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_603 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 603 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_603_bind : case10MRow_603 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 603 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_603_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 603 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_603_ok : checkLimbsB 32 4294967296 1009 1017 603 0 (spComb 0 case10MRow_603 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_604 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 604 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_604_bind : case10MRow_604 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 604 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_604_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 604 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_604_ok : checkLimbsB 32 4294967296 1009 1017 604 0 (spComb 0 case10MRow_604 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_605 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 605 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_605_bind : case10MRow_605 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 605 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_605_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 605 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_605_ok : checkLimbsB 32 4294967296 1009 1017 605 0 (spComb 0 case10MRow_605 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_606 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 606 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_606_bind : case10MRow_606 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 606 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_606_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 606 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_606_ok : checkLimbsB 32 4294967296 1009 1017 606 0 (spComb 0 case10MRow_606 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_607 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 607 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_607_bind : case10MRow_607 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 607 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_607_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 607 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_607_ok : checkLimbsB 32 4294967296 1009 1017 607 0 (spComb 0 case10MRow_607 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_608 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 608 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_608_bind : case10MRow_608 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 608 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_608_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 608 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_608_ok : checkLimbsB 32 4294967296 1009 1017 608 0 (spComb 0 case10MRow_608 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_609 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 609 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_609_bind : case10MRow_609 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 609 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_609_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 609 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_609_ok : checkLimbsB 32 4294967296 1009 1017 609 0 (spComb 0 case10MRow_609 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_610 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 610 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_610_bind : case10MRow_610 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 610 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_610_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 610 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_610_ok : checkLimbsB 32 4294967296 1009 1017 610 0 (spComb 0 case10MRow_610 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_611 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 611 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_611_bind : case10MRow_611 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 611 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_611_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 611 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_611_ok : checkLimbsB 32 4294967296 1009 1017 611 0 (spComb 0 case10MRow_611 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_612 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 612 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_612_bind : case10MRow_612 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 612 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_612_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 612 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_612_ok : checkLimbsB 32 4294967296 1009 1017 612 0 (spComb 0 case10MRow_612 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_613 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 613 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_613_bind : case10MRow_613 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 613 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_613_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 613 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_613_ok : checkLimbsB 32 4294967296 1009 1017 613 0 (spComb 0 case10MRow_613 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_614 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 614 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_614_bind : case10MRow_614 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 614 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_614_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 614 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_614_ok : checkLimbsB 32 4294967296 1009 1017 614 0 (spComb 0 case10MRow_614 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_615 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 615 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_615_bind : case10MRow_615 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 615 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_615_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 615 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_615_ok : checkLimbsB 32 4294967296 1009 1017 615 0 (spComb 0 case10MRow_615 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_616 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 616 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_616_bind : case10MRow_616 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 616 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_616_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 616 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_616_ok : checkLimbsB 32 4294967296 1009 1017 616 0 (spComb 0 case10MRow_616 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_617 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 617 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_617_bind : case10MRow_617 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 617 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_617_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 617 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_617_ok : checkLimbsB 32 4294967296 1009 1017 617 0 (spComb 0 case10MRow_617 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_618 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 618 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_618_bind : case10MRow_618 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 618 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_618_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 618 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_618_ok : checkLimbsB 32 4294967296 1009 1017 618 0 (spComb 0 case10MRow_618 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_619 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 619 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_619_bind : case10MRow_619 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 619 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_619_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 619 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_619_ok : checkLimbsB 32 4294967296 1009 1017 619 0 (spComb 0 case10MRow_619 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_620 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 620 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_620_bind : case10MRow_620 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 620 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_620_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 620 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_620_ok : checkLimbsB 32 4294967296 1009 1017 620 0 (spComb 0 case10MRow_620 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_621 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 621 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_621_bind : case10MRow_621 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 621 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_621_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 621 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_621_ok : checkLimbsB 32 4294967296 1009 1017 621 0 (spComb 0 case10MRow_621 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_622 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 622 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_622_bind : case10MRow_622 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 622 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_622_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 622 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_622_ok : checkLimbsB 32 4294967296 1009 1017 622 0 (spComb 0 case10MRow_622 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_623 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 623 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_623_bind : case10MRow_623 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 623 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_623_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 623 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_623_ok : checkLimbsB 32 4294967296 1009 1017 623 0 (spComb 0 case10MRow_623 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_624 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 624 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_624_bind : case10MRow_624 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 624 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_624_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 624 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_624_ok : checkLimbsB 32 4294967296 1009 1017 624 0 (spComb 0 case10MRow_624 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_625 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 625 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_625_bind : case10MRow_625 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 625 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_625_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 625 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_625_ok : checkLimbsB 32 4294967296 1009 1017 625 0 (spComb 0 case10MRow_625 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_626 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 626 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_626_bind : case10MRow_626 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 626 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_626_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 626 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_626_ok : checkLimbsB 32 4294967296 1009 1017 626 0 (spComb 0 case10MRow_626 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_627 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 627 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_627_bind : case10MRow_627 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 627 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_627_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 627 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_627_ok : checkLimbsB 32 4294967296 1009 1017 627 0 (spComb 0 case10MRow_627 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_628 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 628 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_628_bind : case10MRow_628 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 628 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_628_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 628 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_628_ok : checkLimbsB 32 4294967296 1009 1017 628 0 (spComb 0 case10MRow_628 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_629 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 629 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_629_bind : case10MRow_629 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 629 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_629_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 629 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_629_ok : checkLimbsB 32 4294967296 1009 1017 629 0 (spComb 0 case10MRow_629 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_630 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 630 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_630_bind : case10MRow_630 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 630 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_630_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 630 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_630_ok : checkLimbsB 32 4294967296 1009 1017 630 0 (spComb 0 case10MRow_630 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_631 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 631 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_631_bind : case10MRow_631 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 631 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_631_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 631 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_631_ok : checkLimbsB 32 4294967296 1009 1017 631 0 (spComb 0 case10MRow_631 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_632 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 632 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_632_bind : case10MRow_632 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 632 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_632_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 632 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_632_ok : checkLimbsB 32 4294967296 1009 1017 632 0 (spComb 0 case10MRow_632 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_633 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 633 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_633_bind : case10MRow_633 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 633 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_633_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 633 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_633_ok : checkLimbsB 32 4294967296 1009 1017 633 0 (spComb 0 case10MRow_633 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_634 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 634 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_634_bind : case10MRow_634 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 634 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_634_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 634 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_634_ok : checkLimbsB 32 4294967296 1009 1017 634 0 (spComb 0 case10MRow_634 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_635 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 635 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_635_bind : case10MRow_635 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 635 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_635_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 635 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_635_ok : checkLimbsB 32 4294967296 1009 1017 635 0 (spComb 0 case10MRow_635 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_636 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 636 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_636_bind : case10MRow_636 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 636 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_636_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 636 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_636_ok : checkLimbsB 32 4294967296 1009 1017 636 0 (spComb 0 case10MRow_636 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_637 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 637 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_637_bind : case10MRow_637 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 637 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_637_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 637 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_637_ok : checkLimbsB 32 4294967296 1009 1017 637 0 (spComb 0 case10MRow_637 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_638 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 638 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_638_bind : case10MRow_638 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 638 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_638_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 638 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_638_ok : checkLimbsB 32 4294967296 1009 1017 638 0 (spComb 0 case10MRow_638 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_639 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 639 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_639_bind : case10MRow_639 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 639 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_639_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 639 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_639_ok : checkLimbsB 32 4294967296 1009 1017 639 0 (spComb 0 case10MRow_639 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_640 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 640 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_640_bind : case10MRow_640 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 640 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_640_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 640 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_640_ok : checkLimbsB 32 4294967296 1009 1017 640 0 (spComb 0 case10MRow_640 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_641 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 641 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_641_bind : case10MRow_641 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 641 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_641_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 641 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_641_ok : checkLimbsB 32 4294967296 1009 1017 641 0 (spComb 0 case10MRow_641 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_642 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 642 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_642_bind : case10MRow_642 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 642 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_642_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 642 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_642_ok : checkLimbsB 32 4294967296 1009 1017 642 0 (spComb 0 case10MRow_642 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_643 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 643 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_643_bind : case10MRow_643 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 643 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_643_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 643 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_643_ok : checkLimbsB 32 4294967296 1009 1017 643 0 (spComb 0 case10MRow_643 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_644 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 644 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_644_bind : case10MRow_644 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 644 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_644_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 644 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_644_ok : checkLimbsB 32 4294967296 1009 1017 644 0 (spComb 0 case10MRow_644 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_645 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 645 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_645_bind : case10MRow_645 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 645 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_645_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 645 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_645_ok : checkLimbsB 32 4294967296 1009 1017 645 0 (spComb 0 case10MRow_645 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_646 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 646 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_646_bind : case10MRow_646 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 646 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_646_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 646 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_646_ok : checkLimbsB 32 4294967296 1009 1017 646 0 (spComb 0 case10MRow_646 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_647 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 647 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_647_bind : case10MRow_647 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 647 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_647_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 647 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_647_ok : checkLimbsB 32 4294967296 1009 1017 647 0 (spComb 0 case10MRow_647 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_648 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 648 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_648_bind : case10MRow_648 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 648 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_648_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 648 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_648_ok : checkLimbsB 32 4294967296 1009 1017 648 0 (spComb 0 case10MRow_648 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_649 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 649 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_649_bind : case10MRow_649 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 649 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_649_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 649 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_649_ok : checkLimbsB 32 4294967296 1009 1017 649 0 (spComb 0 case10MRow_649 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_650 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 650 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_650_bind : case10MRow_650 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 650 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_650_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 650 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_650_ok : checkLimbsB 32 4294967296 1009 1017 650 0 (spComb 0 case10MRow_650 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_651 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 651 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_651_bind : case10MRow_651 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 651 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_651_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 651 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_651_ok : checkLimbsB 32 4294967296 1009 1017 651 0 (spComb 0 case10MRow_651 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_652 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 652 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_652_bind : case10MRow_652 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 652 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_652_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 652 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_652_ok : checkLimbsB 32 4294967296 1009 1017 652 0 (spComb 0 case10MRow_652 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_653 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 653 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_653_bind : case10MRow_653 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 653 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_653_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 653 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_653_ok : checkLimbsB 32 4294967296 1009 1017 653 0 (spComb 0 case10MRow_653 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_654 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 654 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_654_bind : case10MRow_654 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 654 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_654_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 654 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_654_ok : checkLimbsB 32 4294967296 1009 1017 654 0 (spComb 0 case10MRow_654 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_655 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 655 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_655_bind : case10MRow_655 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 655 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_655_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 655 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_655_ok : checkLimbsB 32 4294967296 1009 1017 655 0 (spComb 0 case10MRow_655 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_656 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 656 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_656_bind : case10MRow_656 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 656 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_656_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 656 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_656_ok : checkLimbsB 32 4294967296 1009 1017 656 0 (spComb 0 case10MRow_656 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_657 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 657 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_657_bind : case10MRow_657 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 657 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_657_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 657 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_657_ok : checkLimbsB 32 4294967296 1009 1017 657 0 (spComb 0 case10MRow_657 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_658 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 658 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_658_bind : case10MRow_658 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 658 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_658_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 658 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_658_ok : checkLimbsB 32 4294967296 1009 1017 658 0 (spComb 0 case10MRow_658 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_659 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 659 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_659_bind : case10MRow_659 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 659 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_659_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 659 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_659_ok : checkLimbsB 32 4294967296 1009 1017 659 0 (spComb 0 case10MRow_659 case10NPacked) = true := case10Product (by decide +kernel)

end Conjectures.Erdos.P931
