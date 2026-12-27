module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_510 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 510 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_510_bind : case9MRow_510 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 510 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_510_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 510 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_510_ok : checkLimbsB 32 4294967296 1009 1919 510 0 (spComb 0 case9MRow_510 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_511 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 511 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_511_bind : case9MRow_511 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 511 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_511_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 511 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_511_ok : checkLimbsB 32 4294967296 1009 1919 511 0 (spComb 0 case9MRow_511 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_512 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 512 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_512_bind : case9MRow_512 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 512 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_512_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 512 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_512_ok : checkLimbsB 32 4294967296 1009 1919 512 0 (spComb 0 case9MRow_512 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_513 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 513 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_513_bind : case9MRow_513 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 513 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_513_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 513 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_513_ok : checkLimbsB 32 4294967296 1009 1919 513 0 (spComb 0 case9MRow_513 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_514 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 514 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_514_bind : case9MRow_514 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 514 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_514_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 514 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_514_ok : checkLimbsB 32 4294967296 1009 1919 514 0 (spComb 0 case9MRow_514 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_515 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 515 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_515_bind : case9MRow_515 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 515 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_515_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 515 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_515_ok : checkLimbsB 32 4294967296 1009 1919 515 0 (spComb 0 case9MRow_515 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_516 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 516 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_516_bind : case9MRow_516 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 516 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_516_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 516 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_516_ok : checkLimbsB 32 4294967296 1009 1919 516 0 (spComb 0 case9MRow_516 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_517 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 517 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_517_bind : case9MRow_517 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 517 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_517_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 517 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_517_ok : checkLimbsB 32 4294967296 1009 1919 517 0 (spComb 0 case9MRow_517 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_518 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 518 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_518_bind : case9MRow_518 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 518 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_518_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 518 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_518_ok : checkLimbsB 32 4294967296 1009 1919 518 0 (spComb 0 case9MRow_518 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_519 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 519 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_519_bind : case9MRow_519 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 519 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_519_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 519 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_519_ok : checkLimbsB 32 4294967296 1009 1919 519 0 (spComb 0 case9MRow_519 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_520 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 520 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_520_bind : case9MRow_520 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 520 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_520_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 520 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_520_ok : checkLimbsB 32 4294967296 1009 1919 520 0 (spComb 0 case9MRow_520 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_521 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 521 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_521_bind : case9MRow_521 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 521 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_521_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 521 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_521_ok : checkLimbsB 32 4294967296 1009 1919 521 0 (spComb 0 case9MRow_521 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_522 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 522 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_522_bind : case9MRow_522 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 522 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_522_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 522 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_522_ok : checkLimbsB 32 4294967296 1009 1919 522 0 (spComb 0 case9MRow_522 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_523 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 523 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_523_bind : case9MRow_523 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 523 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_523_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 523 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_523_ok : checkLimbsB 32 4294967296 1009 1919 523 0 (spComb 0 case9MRow_523 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_524 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 524 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_524_bind : case9MRow_524 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 524 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_524_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 524 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_524_ok : checkLimbsB 32 4294967296 1009 1919 524 0 (spComb 0 case9MRow_524 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_525 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 525 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_525_bind : case9MRow_525 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 525 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_525_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 525 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_525_ok : checkLimbsB 32 4294967296 1009 1919 525 0 (spComb 0 case9MRow_525 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_526 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 526 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_526_bind : case9MRow_526 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 526 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_526_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 526 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_526_ok : checkLimbsB 32 4294967296 1009 1919 526 0 (spComb 0 case9MRow_526 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_527 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 527 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_527_bind : case9MRow_527 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 527 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_527_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 527 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_527_ok : checkLimbsB 32 4294967296 1009 1919 527 0 (spComb 0 case9MRow_527 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
