module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_1447 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1447 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1447_bind : case7MRow_1447 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1447 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1447_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1447 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1447_ok : checkLimbsB 32 4294967296 1009 1601 1447 0 (spComb 0 case7MRow_1447 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1448 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1448 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1448_bind : case7MRow_1448 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1448 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1448_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1448 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1448_ok : checkLimbsB 32 4294967296 1009 1601 1448 0 (spComb 0 case7MRow_1448 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1449 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1449 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1449_bind : case7MRow_1449 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1449 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1449_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1449 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1449_ok : checkLimbsB 32 4294967296 1009 1601 1449 0 (spComb 0 case7MRow_1449 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1450 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1450 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1450_bind : case7MRow_1450 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1450 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1450_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1450 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1450_ok : checkLimbsB 32 4294967296 1009 1601 1450 0 (spComb 0 case7MRow_1450 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1451 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1451 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1451_bind : case7MRow_1451 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1451 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1451_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1451 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1451_ok : checkLimbsB 32 4294967296 1009 1601 1451 0 (spComb 0 case7MRow_1451 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1452 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1452 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1452_bind : case7MRow_1452 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1452 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1452_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1452 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1452_ok : checkLimbsB 32 4294967296 1009 1601 1452 0 (spComb 0 case7MRow_1452 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1453 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1453 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1453_bind : case7MRow_1453 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1453 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1453_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1453 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1453_ok : checkLimbsB 32 4294967296 1009 1601 1453 0 (spComb 0 case7MRow_1453 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1454 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1454 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1454_bind : case7MRow_1454 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1454 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1454_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1454 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1454_ok : checkLimbsB 32 4294967296 1009 1601 1454 0 (spComb 0 case7MRow_1454 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1455 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1455 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1455_bind : case7MRow_1455 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1455 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1455_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1455 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1455_ok : checkLimbsB 32 4294967296 1009 1601 1455 0 (spComb 0 case7MRow_1455 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1456 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1456 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1456_bind : case7MRow_1456 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1456 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1456_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1456 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1456_ok : checkLimbsB 32 4294967296 1009 1601 1456 0 (spComb 0 case7MRow_1456 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1457 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1457 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1457_bind : case7MRow_1457 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1457 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1457_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1457 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1457_ok : checkLimbsB 32 4294967296 1009 1601 1457 0 (spComb 0 case7MRow_1457 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1458 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1458 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1458_bind : case7MRow_1458 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1458 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1458_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1458 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1458_ok : checkLimbsB 32 4294967296 1009 1601 1458 0 (spComb 0 case7MRow_1458 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1459 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1459 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1459_bind : case7MRow_1459 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1459 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1459_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1459 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1459_ok : checkLimbsB 32 4294967296 1009 1601 1459 0 (spComb 0 case7MRow_1459 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1460 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1460 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1460_bind : case7MRow_1460 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1460 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1460_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1460 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1460_ok : checkLimbsB 32 4294967296 1009 1601 1460 0 (spComb 0 case7MRow_1460 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1461 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1461 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1461_bind : case7MRow_1461 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1461 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1461_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1461 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1461_ok : checkLimbsB 32 4294967296 1009 1601 1461 0 (spComb 0 case7MRow_1461 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1462 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1462 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1462_bind : case7MRow_1462 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1462 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1462_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1462 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1462_ok : checkLimbsB 32 4294967296 1009 1601 1462 0 (spComb 0 case7MRow_1462 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1463 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1463 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1463_bind : case7MRow_1463 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1463 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1463_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1463 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1463_ok : checkLimbsB 32 4294967296 1009 1601 1463 0 (spComb 0 case7MRow_1463 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1464 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1464 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1464_bind : case7MRow_1464 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1464 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1464_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1464 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1464_ok : checkLimbsB 32 4294967296 1009 1601 1464 0 (spComb 0 case7MRow_1464 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1465 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1465 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1465_bind : case7MRow_1465 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1465 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1465_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1465 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1465_ok : checkLimbsB 32 4294967296 1009 1601 1465 0 (spComb 0 case7MRow_1465 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1466 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1466 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1466_bind : case7MRow_1466 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1466 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1466_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1466 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1466_ok : checkLimbsB 32 4294967296 1009 1601 1466 0 (spComb 0 case7MRow_1466 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1467 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1467 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1467_bind : case7MRow_1467 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1467 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1467_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1467 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1467_ok : checkLimbsB 32 4294967296 1009 1601 1467 0 (spComb 0 case7MRow_1467 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1468 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1468 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1468_bind : case7MRow_1468 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1468 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1468_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1468 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1468_ok : checkLimbsB 32 4294967296 1009 1601 1468 0 (spComb 0 case7MRow_1468 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1469 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1469 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1469_bind : case7MRow_1469 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1469 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1469_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1469 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1469_ok : checkLimbsB 32 4294967296 1009 1601 1469 0 (spComb 0 case7MRow_1469 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1470 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1470 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1470_bind : case7MRow_1470 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1470 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1470_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1470 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1470_ok : checkLimbsB 32 4294967296 1009 1601 1470 0 (spComb 0 case7MRow_1470 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1471 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1471 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1471_bind : case7MRow_1471 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1471 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1471_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1471 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1471_ok : checkLimbsB 32 4294967296 1009 1601 1471 0 (spComb 0 case7MRow_1471 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_42 : List (List ℕ) := [
  case7MRow_1447, case7MRow_1448, case7MRow_1449, case7MRow_1450, case7MRow_1451, case7MRow_1452, case7MRow_1453, case7MRow_1454,
  case7MRow_1455, case7MRow_1456, case7MRow_1457, case7MRow_1458, case7MRow_1459, case7MRow_1460, case7MRow_1461, case7MRow_1462,
  case7MRow_1463, case7MRow_1464, case7MRow_1465, case7MRow_1466, case7MRow_1467, case7MRow_1468, case7MRow_1469, case7MRow_1470,
  case7MRow_1471
]
theorem case7MRows_42_len : case7MRows_42.length = 25 := by simp only [case7MRows_42, List.length_cons, List.length_nil]

theorem case7NBound_c42 (i : ℕ) (h1 : 1447 ≤ i) (h2 : i < 1472) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1459
    (Packed53.rangeSplit 1453
      (Packed53.rangeSplit 1450
        (Packed53.rangeSplit 1448
          (Packed53.rangeOne case7NBound_1447_ok)
          (Packed53.rangeSplit 1449
            (Packed53.rangeOne case7NBound_1448_ok)
            (Packed53.rangeOne case7NBound_1449_ok)))
        (Packed53.rangeSplit 1451
          (Packed53.rangeOne case7NBound_1450_ok)
          (Packed53.rangeSplit 1452
            (Packed53.rangeOne case7NBound_1451_ok)
            (Packed53.rangeOne case7NBound_1452_ok))))
      (Packed53.rangeSplit 1456
        (Packed53.rangeSplit 1454
          (Packed53.rangeOne case7NBound_1453_ok)
          (Packed53.rangeSplit 1455
            (Packed53.rangeOne case7NBound_1454_ok)
            (Packed53.rangeOne case7NBound_1455_ok)))
        (Packed53.rangeSplit 1457
          (Packed53.rangeOne case7NBound_1456_ok)
          (Packed53.rangeSplit 1458
            (Packed53.rangeOne case7NBound_1457_ok)
            (Packed53.rangeOne case7NBound_1458_ok)))))
    (Packed53.rangeSplit 1465
      (Packed53.rangeSplit 1462
        (Packed53.rangeSplit 1460
          (Packed53.rangeOne case7NBound_1459_ok)
          (Packed53.rangeSplit 1461
            (Packed53.rangeOne case7NBound_1460_ok)
            (Packed53.rangeOne case7NBound_1461_ok)))
        (Packed53.rangeSplit 1463
          (Packed53.rangeOne case7NBound_1462_ok)
          (Packed53.rangeSplit 1464
            (Packed53.rangeOne case7NBound_1463_ok)
            (Packed53.rangeOne case7NBound_1464_ok))))
      (Packed53.rangeSplit 1468
        (Packed53.rangeSplit 1466
          (Packed53.rangeOne case7NBound_1465_ok)
          (Packed53.rangeSplit 1467
            (Packed53.rangeOne case7NBound_1466_ok)
            (Packed53.rangeOne case7NBound_1467_ok)))
        (Packed53.rangeSplit 1470
          (Packed53.rangeSplit 1469
            (Packed53.rangeOne case7NBound_1468_ok)
            (Packed53.rangeOne case7NBound_1469_ok))
          (Packed53.rangeSplit 1471
            (Packed53.rangeOne case7NBound_1470_ok)
            (Packed53.rangeOne case7NBound_1471_ok))))))

theorem case7MRow_bind_c42 (i : ℕ) (h1 : 1447 ≤ i) (h2 : i < 1472) :
    case7MRows_42.getD (i - 1447) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1459
    (Packed53.rangeSplit 1453
      (Packed53.rangeSplit 1450
        (Packed53.rangeSplit 1448
          (Packed53.rangeOne case7MRow_1447_bind)
          (Packed53.rangeSplit 1449
            (Packed53.rangeOne case7MRow_1448_bind)
            (Packed53.rangeOne case7MRow_1449_bind)))
        (Packed53.rangeSplit 1451
          (Packed53.rangeOne case7MRow_1450_bind)
          (Packed53.rangeSplit 1452
            (Packed53.rangeOne case7MRow_1451_bind)
            (Packed53.rangeOne case7MRow_1452_bind))))
      (Packed53.rangeSplit 1456
        (Packed53.rangeSplit 1454
          (Packed53.rangeOne case7MRow_1453_bind)
          (Packed53.rangeSplit 1455
            (Packed53.rangeOne case7MRow_1454_bind)
            (Packed53.rangeOne case7MRow_1455_bind)))
        (Packed53.rangeSplit 1457
          (Packed53.rangeOne case7MRow_1456_bind)
          (Packed53.rangeSplit 1458
            (Packed53.rangeOne case7MRow_1457_bind)
            (Packed53.rangeOne case7MRow_1458_bind)))))
    (Packed53.rangeSplit 1465
      (Packed53.rangeSplit 1462
        (Packed53.rangeSplit 1460
          (Packed53.rangeOne case7MRow_1459_bind)
          (Packed53.rangeSplit 1461
            (Packed53.rangeOne case7MRow_1460_bind)
            (Packed53.rangeOne case7MRow_1461_bind)))
        (Packed53.rangeSplit 1463
          (Packed53.rangeOne case7MRow_1462_bind)
          (Packed53.rangeSplit 1464
            (Packed53.rangeOne case7MRow_1463_bind)
            (Packed53.rangeOne case7MRow_1464_bind))))
      (Packed53.rangeSplit 1468
        (Packed53.rangeSplit 1466
          (Packed53.rangeOne case7MRow_1465_bind)
          (Packed53.rangeSplit 1467
            (Packed53.rangeOne case7MRow_1466_bind)
            (Packed53.rangeOne case7MRow_1467_bind)))
        (Packed53.rangeSplit 1470
          (Packed53.rangeSplit 1469
            (Packed53.rangeOne case7MRow_1468_bind)
            (Packed53.rangeOne case7MRow_1469_bind))
          (Packed53.rangeSplit 1471
            (Packed53.rangeOne case7MRow_1470_bind)
            (Packed53.rangeOne case7MRow_1471_bind))))))

theorem case7Row_ok_c42 (i : ℕ) (h1 : 1447 ≤ i) (h2 : i < 1472) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_42.getD (i - 1447) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1459
    (Packed53.rangeSplit 1453
      (Packed53.rangeSplit 1450
        (Packed53.rangeSplit 1448
          (Packed53.rangeOne case7Row_1447_ok)
          (Packed53.rangeSplit 1449
            (Packed53.rangeOne case7Row_1448_ok)
            (Packed53.rangeOne case7Row_1449_ok)))
        (Packed53.rangeSplit 1451
          (Packed53.rangeOne case7Row_1450_ok)
          (Packed53.rangeSplit 1452
            (Packed53.rangeOne case7Row_1451_ok)
            (Packed53.rangeOne case7Row_1452_ok))))
      (Packed53.rangeSplit 1456
        (Packed53.rangeSplit 1454
          (Packed53.rangeOne case7Row_1453_ok)
          (Packed53.rangeSplit 1455
            (Packed53.rangeOne case7Row_1454_ok)
            (Packed53.rangeOne case7Row_1455_ok)))
        (Packed53.rangeSplit 1457
          (Packed53.rangeOne case7Row_1456_ok)
          (Packed53.rangeSplit 1458
            (Packed53.rangeOne case7Row_1457_ok)
            (Packed53.rangeOne case7Row_1458_ok)))))
    (Packed53.rangeSplit 1465
      (Packed53.rangeSplit 1462
        (Packed53.rangeSplit 1460
          (Packed53.rangeOne case7Row_1459_ok)
          (Packed53.rangeSplit 1461
            (Packed53.rangeOne case7Row_1460_ok)
            (Packed53.rangeOne case7Row_1461_ok)))
        (Packed53.rangeSplit 1463
          (Packed53.rangeOne case7Row_1462_ok)
          (Packed53.rangeSplit 1464
            (Packed53.rangeOne case7Row_1463_ok)
            (Packed53.rangeOne case7Row_1464_ok))))
      (Packed53.rangeSplit 1468
        (Packed53.rangeSplit 1466
          (Packed53.rangeOne case7Row_1465_ok)
          (Packed53.rangeSplit 1467
            (Packed53.rangeOne case7Row_1466_ok)
            (Packed53.rangeOne case7Row_1467_ok)))
        (Packed53.rangeSplit 1470
          (Packed53.rangeSplit 1469
            (Packed53.rangeOne case7Row_1468_ok)
            (Packed53.rangeOne case7Row_1469_ok))
          (Packed53.rangeSplit 1471
            (Packed53.rangeOne case7Row_1470_ok)
            (Packed53.rangeOne case7Row_1471_ok))))))

end Conjectures.Erdos.P931
