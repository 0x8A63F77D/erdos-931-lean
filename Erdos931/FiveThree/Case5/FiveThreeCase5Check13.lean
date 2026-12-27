module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case5.FiveThreeCase5NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case5MRow_601 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 601 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_601_bind : case5MRow_601 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 601 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_601_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 601 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_601_ok : checkLimbsB 32 4294967296 1009 1397 601 0 (spComb 0 case5MRow_601 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_602 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 602 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_602_bind : case5MRow_602 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 602 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_602_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 602 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_602_ok : checkLimbsB 32 4294967296 1009 1397 602 0 (spComb 0 case5MRow_602 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_603 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 603 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_603_bind : case5MRow_603 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 603 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_603_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 603 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_603_ok : checkLimbsB 32 4294967296 1009 1397 603 0 (spComb 0 case5MRow_603 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_604 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 604 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_604_bind : case5MRow_604 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 604 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_604_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 604 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_604_ok : checkLimbsB 32 4294967296 1009 1397 604 0 (spComb 0 case5MRow_604 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_605 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 605 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_605_bind : case5MRow_605 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 605 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_605_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 605 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_605_ok : checkLimbsB 32 4294967296 1009 1397 605 0 (spComb 0 case5MRow_605 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_606 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 606 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_606_bind : case5MRow_606 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 606 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_606_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 606 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_606_ok : checkLimbsB 32 4294967296 1009 1397 606 0 (spComb 0 case5MRow_606 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_607 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 607 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_607_bind : case5MRow_607 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 607 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_607_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 607 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_607_ok : checkLimbsB 32 4294967296 1009 1397 607 0 (spComb 0 case5MRow_607 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_608 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 608 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_608_bind : case5MRow_608 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 608 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_608_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 608 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_608_ok : checkLimbsB 32 4294967296 1009 1397 608 0 (spComb 0 case5MRow_608 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_609 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 609 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_609_bind : case5MRow_609 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 609 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_609_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 609 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_609_ok : checkLimbsB 32 4294967296 1009 1397 609 0 (spComb 0 case5MRow_609 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_610 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 610 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_610_bind : case5MRow_610 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 610 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_610_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 610 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_610_ok : checkLimbsB 32 4294967296 1009 1397 610 0 (spComb 0 case5MRow_610 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_611 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 611 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_611_bind : case5MRow_611 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 611 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_611_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 611 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_611_ok : checkLimbsB 32 4294967296 1009 1397 611 0 (spComb 0 case5MRow_611 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_612 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 612 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_612_bind : case5MRow_612 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 612 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_612_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 612 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_612_ok : checkLimbsB 32 4294967296 1009 1397 612 0 (spComb 0 case5MRow_612 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_613 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 613 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_613_bind : case5MRow_613 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 613 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_613_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 613 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_613_ok : checkLimbsB 32 4294967296 1009 1397 613 0 (spComb 0 case5MRow_613 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_614 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 614 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_614_bind : case5MRow_614 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 614 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_614_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 614 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_614_ok : checkLimbsB 32 4294967296 1009 1397 614 0 (spComb 0 case5MRow_614 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_615 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 615 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_615_bind : case5MRow_615 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 615 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_615_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 615 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_615_ok : checkLimbsB 32 4294967296 1009 1397 615 0 (spComb 0 case5MRow_615 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_616 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 616 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_616_bind : case5MRow_616 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 616 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_616_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 616 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_616_ok : checkLimbsB 32 4294967296 1009 1397 616 0 (spComb 0 case5MRow_616 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_617 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 617 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_617_bind : case5MRow_617 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 617 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_617_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 617 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_617_ok : checkLimbsB 32 4294967296 1009 1397 617 0 (spComb 0 case5MRow_617 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_618 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 618 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_618_bind : case5MRow_618 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 618 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_618_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 618 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_618_ok : checkLimbsB 32 4294967296 1009 1397 618 0 (spComb 0 case5MRow_618 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_619 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 619 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_619_bind : case5MRow_619 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 619 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_619_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 619 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_619_ok : checkLimbsB 32 4294967296 1009 1397 619 0 (spComb 0 case5MRow_619 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_620 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 620 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_620_bind : case5MRow_620 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 620 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_620_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 620 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_620_ok : checkLimbsB 32 4294967296 1009 1397 620 0 (spComb 0 case5MRow_620 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_621 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 621 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_621_bind : case5MRow_621 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 621 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_621_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 621 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_621_ok : checkLimbsB 32 4294967296 1009 1397 621 0 (spComb 0 case5MRow_621 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_622 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 622 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_622_bind : case5MRow_622 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 622 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_622_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 622 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_622_ok : checkLimbsB 32 4294967296 1009 1397 622 0 (spComb 0 case5MRow_622 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_623 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 623 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_623_bind : case5MRow_623 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 623 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_623_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 623 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_623_ok : checkLimbsB 32 4294967296 1009 1397 623 0 (spComb 0 case5MRow_623 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_624 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 624 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_624_bind : case5MRow_624 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 624 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_624_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 624 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_624_ok : checkLimbsB 32 4294967296 1009 1397 624 0 (spComb 0 case5MRow_624 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_625 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 625 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_625_bind : case5MRow_625 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 625 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_625_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 625 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_625_ok : checkLimbsB 32 4294967296 1009 1397 625 0 (spComb 0 case5MRow_625 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_626 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 626 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_626_bind : case5MRow_626 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 626 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_626_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 626 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_626_ok : checkLimbsB 32 4294967296 1009 1397 626 0 (spComb 0 case5MRow_626 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_627 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 627 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_627_bind : case5MRow_627 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 627 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_627_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 627 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_627_ok : checkLimbsB 32 4294967296 1009 1397 627 0 (spComb 0 case5MRow_627 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_628 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 628 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_628_bind : case5MRow_628 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 628 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_628_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 628 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_628_ok : checkLimbsB 32 4294967296 1009 1397 628 0 (spComb 0 case5MRow_628 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_629 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 629 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_629_bind : case5MRow_629 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 629 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_629_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 629 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_629_ok : checkLimbsB 32 4294967296 1009 1397 629 0 (spComb 0 case5MRow_629 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_630 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 630 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_630_bind : case5MRow_630 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 630 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_630_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 630 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_630_ok : checkLimbsB 32 4294967296 1009 1397 630 0 (spComb 0 case5MRow_630 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_631 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 631 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_631_bind : case5MRow_631 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 631 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_631_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 631 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_631_ok : checkLimbsB 32 4294967296 1009 1397 631 0 (spComb 0 case5MRow_631 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_632 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 632 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_632_bind : case5MRow_632 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 632 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_632_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 632 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_632_ok : checkLimbsB 32 4294967296 1009 1397 632 0 (spComb 0 case5MRow_632 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_633 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 633 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_633_bind : case5MRow_633 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 633 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_633_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 633 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_633_ok : checkLimbsB 32 4294967296 1009 1397 633 0 (spComb 0 case5MRow_633 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRow_634 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 634 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_634_bind : case5MRow_634 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 634 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_634_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 634 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_634_ok : checkLimbsB 32 4294967296 1009 1397 634 0 (spComb 0 case5MRow_634 case5NPacked) = true := case5Product (by decide +kernel)

def case5MRows_13 : List (List ℕ) := [
  case5MRow_601, case5MRow_602, case5MRow_603, case5MRow_604, case5MRow_605, case5MRow_606, case5MRow_607, case5MRow_608,
  case5MRow_609, case5MRow_610, case5MRow_611, case5MRow_612, case5MRow_613, case5MRow_614, case5MRow_615, case5MRow_616,
  case5MRow_617, case5MRow_618, case5MRow_619, case5MRow_620, case5MRow_621, case5MRow_622, case5MRow_623, case5MRow_624,
  case5MRow_625, case5MRow_626, case5MRow_627, case5MRow_628, case5MRow_629, case5MRow_630, case5MRow_631, case5MRow_632,
  case5MRow_633, case5MRow_634
]
theorem case5MRows_13_len : case5MRows_13.length = 34 := by simp only [case5MRows_13, List.length_cons, List.length_nil]

theorem case5NBound_c13 (i : ℕ) (h1 : 601 ≤ i) (h2 : i < 635) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 618
    (Packed53.rangeSplit 609
      (Packed53.rangeSplit 605
        (Packed53.rangeSplit 603
          (Packed53.rangeSplit 602
            (Packed53.rangeOne case5NBound_601_ok)
            (Packed53.rangeOne case5NBound_602_ok))
          (Packed53.rangeSplit 604
            (Packed53.rangeOne case5NBound_603_ok)
            (Packed53.rangeOne case5NBound_604_ok)))
        (Packed53.rangeSplit 607
          (Packed53.rangeSplit 606
            (Packed53.rangeOne case5NBound_605_ok)
            (Packed53.rangeOne case5NBound_606_ok))
          (Packed53.rangeSplit 608
            (Packed53.rangeOne case5NBound_607_ok)
            (Packed53.rangeOne case5NBound_608_ok))))
      (Packed53.rangeSplit 613
        (Packed53.rangeSplit 611
          (Packed53.rangeSplit 610
            (Packed53.rangeOne case5NBound_609_ok)
            (Packed53.rangeOne case5NBound_610_ok))
          (Packed53.rangeSplit 612
            (Packed53.rangeOne case5NBound_611_ok)
            (Packed53.rangeOne case5NBound_612_ok)))
        (Packed53.rangeSplit 615
          (Packed53.rangeSplit 614
            (Packed53.rangeOne case5NBound_613_ok)
            (Packed53.rangeOne case5NBound_614_ok))
          (Packed53.rangeSplit 616
            (Packed53.rangeOne case5NBound_615_ok)
            (Packed53.rangeSplit 617
              (Packed53.rangeOne case5NBound_616_ok)
              (Packed53.rangeOne case5NBound_617_ok))))))
    (Packed53.rangeSplit 626
      (Packed53.rangeSplit 622
        (Packed53.rangeSplit 620
          (Packed53.rangeSplit 619
            (Packed53.rangeOne case5NBound_618_ok)
            (Packed53.rangeOne case5NBound_619_ok))
          (Packed53.rangeSplit 621
            (Packed53.rangeOne case5NBound_620_ok)
            (Packed53.rangeOne case5NBound_621_ok)))
        (Packed53.rangeSplit 624
          (Packed53.rangeSplit 623
            (Packed53.rangeOne case5NBound_622_ok)
            (Packed53.rangeOne case5NBound_623_ok))
          (Packed53.rangeSplit 625
            (Packed53.rangeOne case5NBound_624_ok)
            (Packed53.rangeOne case5NBound_625_ok))))
      (Packed53.rangeSplit 630
        (Packed53.rangeSplit 628
          (Packed53.rangeSplit 627
            (Packed53.rangeOne case5NBound_626_ok)
            (Packed53.rangeOne case5NBound_627_ok))
          (Packed53.rangeSplit 629
            (Packed53.rangeOne case5NBound_628_ok)
            (Packed53.rangeOne case5NBound_629_ok)))
        (Packed53.rangeSplit 632
          (Packed53.rangeSplit 631
            (Packed53.rangeOne case5NBound_630_ok)
            (Packed53.rangeOne case5NBound_631_ok))
          (Packed53.rangeSplit 633
            (Packed53.rangeOne case5NBound_632_ok)
            (Packed53.rangeSplit 634
              (Packed53.rangeOne case5NBound_633_ok)
              (Packed53.rangeOne case5NBound_634_ok)))))))

theorem case5MRow_bind_c13 (i : ℕ) (h1 : 601 ≤ i) (h2 : i < 635) :
    case5MRows_13.getD (i - 601) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 618
    (Packed53.rangeSplit 609
      (Packed53.rangeSplit 605
        (Packed53.rangeSplit 603
          (Packed53.rangeSplit 602
            (Packed53.rangeOne case5MRow_601_bind)
            (Packed53.rangeOne case5MRow_602_bind))
          (Packed53.rangeSplit 604
            (Packed53.rangeOne case5MRow_603_bind)
            (Packed53.rangeOne case5MRow_604_bind)))
        (Packed53.rangeSplit 607
          (Packed53.rangeSplit 606
            (Packed53.rangeOne case5MRow_605_bind)
            (Packed53.rangeOne case5MRow_606_bind))
          (Packed53.rangeSplit 608
            (Packed53.rangeOne case5MRow_607_bind)
            (Packed53.rangeOne case5MRow_608_bind))))
      (Packed53.rangeSplit 613
        (Packed53.rangeSplit 611
          (Packed53.rangeSplit 610
            (Packed53.rangeOne case5MRow_609_bind)
            (Packed53.rangeOne case5MRow_610_bind))
          (Packed53.rangeSplit 612
            (Packed53.rangeOne case5MRow_611_bind)
            (Packed53.rangeOne case5MRow_612_bind)))
        (Packed53.rangeSplit 615
          (Packed53.rangeSplit 614
            (Packed53.rangeOne case5MRow_613_bind)
            (Packed53.rangeOne case5MRow_614_bind))
          (Packed53.rangeSplit 616
            (Packed53.rangeOne case5MRow_615_bind)
            (Packed53.rangeSplit 617
              (Packed53.rangeOne case5MRow_616_bind)
              (Packed53.rangeOne case5MRow_617_bind))))))
    (Packed53.rangeSplit 626
      (Packed53.rangeSplit 622
        (Packed53.rangeSplit 620
          (Packed53.rangeSplit 619
            (Packed53.rangeOne case5MRow_618_bind)
            (Packed53.rangeOne case5MRow_619_bind))
          (Packed53.rangeSplit 621
            (Packed53.rangeOne case5MRow_620_bind)
            (Packed53.rangeOne case5MRow_621_bind)))
        (Packed53.rangeSplit 624
          (Packed53.rangeSplit 623
            (Packed53.rangeOne case5MRow_622_bind)
            (Packed53.rangeOne case5MRow_623_bind))
          (Packed53.rangeSplit 625
            (Packed53.rangeOne case5MRow_624_bind)
            (Packed53.rangeOne case5MRow_625_bind))))
      (Packed53.rangeSplit 630
        (Packed53.rangeSplit 628
          (Packed53.rangeSplit 627
            (Packed53.rangeOne case5MRow_626_bind)
            (Packed53.rangeOne case5MRow_627_bind))
          (Packed53.rangeSplit 629
            (Packed53.rangeOne case5MRow_628_bind)
            (Packed53.rangeOne case5MRow_629_bind)))
        (Packed53.rangeSplit 632
          (Packed53.rangeSplit 631
            (Packed53.rangeOne case5MRow_630_bind)
            (Packed53.rangeOne case5MRow_631_bind))
          (Packed53.rangeSplit 633
            (Packed53.rangeOne case5MRow_632_bind)
            (Packed53.rangeSplit 634
              (Packed53.rangeOne case5MRow_633_bind)
              (Packed53.rangeOne case5MRow_634_bind)))))))

theorem case5Row_ok_c13 (i : ℕ) (h1 : 601 ≤ i) (h2 : i < 635) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MRows_13.getD (i - 601) []) case5NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 618
    (Packed53.rangeSplit 609
      (Packed53.rangeSplit 605
        (Packed53.rangeSplit 603
          (Packed53.rangeSplit 602
            (Packed53.rangeOne case5Row_601_ok)
            (Packed53.rangeOne case5Row_602_ok))
          (Packed53.rangeSplit 604
            (Packed53.rangeOne case5Row_603_ok)
            (Packed53.rangeOne case5Row_604_ok)))
        (Packed53.rangeSplit 607
          (Packed53.rangeSplit 606
            (Packed53.rangeOne case5Row_605_ok)
            (Packed53.rangeOne case5Row_606_ok))
          (Packed53.rangeSplit 608
            (Packed53.rangeOne case5Row_607_ok)
            (Packed53.rangeOne case5Row_608_ok))))
      (Packed53.rangeSplit 613
        (Packed53.rangeSplit 611
          (Packed53.rangeSplit 610
            (Packed53.rangeOne case5Row_609_ok)
            (Packed53.rangeOne case5Row_610_ok))
          (Packed53.rangeSplit 612
            (Packed53.rangeOne case5Row_611_ok)
            (Packed53.rangeOne case5Row_612_ok)))
        (Packed53.rangeSplit 615
          (Packed53.rangeSplit 614
            (Packed53.rangeOne case5Row_613_ok)
            (Packed53.rangeOne case5Row_614_ok))
          (Packed53.rangeSplit 616
            (Packed53.rangeOne case5Row_615_ok)
            (Packed53.rangeSplit 617
              (Packed53.rangeOne case5Row_616_ok)
              (Packed53.rangeOne case5Row_617_ok))))))
    (Packed53.rangeSplit 626
      (Packed53.rangeSplit 622
        (Packed53.rangeSplit 620
          (Packed53.rangeSplit 619
            (Packed53.rangeOne case5Row_618_ok)
            (Packed53.rangeOne case5Row_619_ok))
          (Packed53.rangeSplit 621
            (Packed53.rangeOne case5Row_620_ok)
            (Packed53.rangeOne case5Row_621_ok)))
        (Packed53.rangeSplit 624
          (Packed53.rangeSplit 623
            (Packed53.rangeOne case5Row_622_ok)
            (Packed53.rangeOne case5Row_623_ok))
          (Packed53.rangeSplit 625
            (Packed53.rangeOne case5Row_624_ok)
            (Packed53.rangeOne case5Row_625_ok))))
      (Packed53.rangeSplit 630
        (Packed53.rangeSplit 628
          (Packed53.rangeSplit 627
            (Packed53.rangeOne case5Row_626_ok)
            (Packed53.rangeOne case5Row_627_ok))
          (Packed53.rangeSplit 629
            (Packed53.rangeOne case5Row_628_ok)
            (Packed53.rangeOne case5Row_629_ok)))
        (Packed53.rangeSplit 632
          (Packed53.rangeSplit 631
            (Packed53.rangeOne case5Row_630_ok)
            (Packed53.rangeOne case5Row_631_ok))
          (Packed53.rangeSplit 633
            (Packed53.rangeOne case5Row_632_ok)
            (Packed53.rangeSplit 634
              (Packed53.rangeOne case5Row_633_ok)
              (Packed53.rangeOne case5Row_634_ok)))))))

end Conjectures.Erdos.P931
