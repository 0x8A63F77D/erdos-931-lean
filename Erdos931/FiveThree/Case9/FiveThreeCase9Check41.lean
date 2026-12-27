module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_1397 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1397 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1397_bind : case9MRow_1397 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1397 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1397_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1397 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1397_ok : checkLimbsB 32 4294967296 1009 1919 1397 0 (spComb 0 case9MRow_1397 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1398 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1398 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1398_bind : case9MRow_1398 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1398 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1398_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1398 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1398_ok : checkLimbsB 32 4294967296 1009 1919 1398 0 (spComb 0 case9MRow_1398 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1399 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1399 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1399_bind : case9MRow_1399 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1399 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1399_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1399 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1399_ok : checkLimbsB 32 4294967296 1009 1919 1399 0 (spComb 0 case9MRow_1399 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1400 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1400 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1400_bind : case9MRow_1400 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1400 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1400_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1400 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1400_ok : checkLimbsB 32 4294967296 1009 1919 1400 0 (spComb 0 case9MRow_1400 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1401 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1401 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1401_bind : case9MRow_1401 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1401 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1401_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1401 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1401_ok : checkLimbsB 32 4294967296 1009 1919 1401 0 (spComb 0 case9MRow_1401 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1402 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1402 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1402_bind : case9MRow_1402 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1402 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1402_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1402 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1402_ok : checkLimbsB 32 4294967296 1009 1919 1402 0 (spComb 0 case9MRow_1402 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1403 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1403 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1403_bind : case9MRow_1403 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1403 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1403_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1403 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1403_ok : checkLimbsB 32 4294967296 1009 1919 1403 0 (spComb 0 case9MRow_1403 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1404 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1404 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1404_bind : case9MRow_1404 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1404 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1404_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1404 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1404_ok : checkLimbsB 32 4294967296 1009 1919 1404 0 (spComb 0 case9MRow_1404 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1405 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1405 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1405_bind : case9MRow_1405 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1405 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1405_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1405 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1405_ok : checkLimbsB 32 4294967296 1009 1919 1405 0 (spComb 0 case9MRow_1405 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1406 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1406 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1406_bind : case9MRow_1406 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1406 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1406_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1406 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1406_ok : checkLimbsB 32 4294967296 1009 1919 1406 0 (spComb 0 case9MRow_1406 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1407 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1407 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1407_bind : case9MRow_1407 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1407 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1407_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1407 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1407_ok : checkLimbsB 32 4294967296 1009 1919 1407 0 (spComb 0 case9MRow_1407 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1408 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1408 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1408_bind : case9MRow_1408 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1408 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1408_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1408 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1408_ok : checkLimbsB 32 4294967296 1009 1919 1408 0 (spComb 0 case9MRow_1408 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1409 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1409 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1409_bind : case9MRow_1409 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1409 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1409_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1409 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1409_ok : checkLimbsB 32 4294967296 1009 1919 1409 0 (spComb 0 case9MRow_1409 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1410 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1410 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1410_bind : case9MRow_1410 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1410 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1410_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1410 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1410_ok : checkLimbsB 32 4294967296 1009 1919 1410 0 (spComb 0 case9MRow_1410 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1411 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1411 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1411_bind : case9MRow_1411 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1411 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1411_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1411 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1411_ok : checkLimbsB 32 4294967296 1009 1919 1411 0 (spComb 0 case9MRow_1411 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1412 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1412 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1412_bind : case9MRow_1412 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1412 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1412_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1412 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1412_ok : checkLimbsB 32 4294967296 1009 1919 1412 0 (spComb 0 case9MRow_1412 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1413 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1413 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1413_bind : case9MRow_1413 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1413 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1413_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1413 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1413_ok : checkLimbsB 32 4294967296 1009 1919 1413 0 (spComb 0 case9MRow_1413 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1414 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1414 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1414_bind : case9MRow_1414 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1414 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1414_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1414 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1414_ok : checkLimbsB 32 4294967296 1009 1919 1414 0 (spComb 0 case9MRow_1414 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1415 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1415 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1415_bind : case9MRow_1415 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1415 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1415_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1415 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1415_ok : checkLimbsB 32 4294967296 1009 1919 1415 0 (spComb 0 case9MRow_1415 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_1416 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1416 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1416_bind : case9MRow_1416 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1416 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1416_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1416 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1416_ok : checkLimbsB 32 4294967296 1009 1919 1416 0 (spComb 0 case9MRow_1416 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
