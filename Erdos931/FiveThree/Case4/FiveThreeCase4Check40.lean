module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_1404 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1404 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1404_bind : case4MRow_1404 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1404 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1404_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1404 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1404_ok : checkLimbsB 32 4294967296 1009 1664 1404 0 (spComb 0 case4MRow_1404 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1405 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1405 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1405_bind : case4MRow_1405 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1405 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1405_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1405 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1405_ok : checkLimbsB 32 4294967296 1009 1664 1405 0 (spComb 0 case4MRow_1405 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1406 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1406 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1406_bind : case4MRow_1406 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1406 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1406_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1406 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1406_ok : checkLimbsB 32 4294967296 1009 1664 1406 0 (spComb 0 case4MRow_1406 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1407 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1407 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1407_bind : case4MRow_1407 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1407 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1407_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1407 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1407_ok : checkLimbsB 32 4294967296 1009 1664 1407 0 (spComb 0 case4MRow_1407 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1408 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1408 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1408_bind : case4MRow_1408 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1408 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1408_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1408 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1408_ok : checkLimbsB 32 4294967296 1009 1664 1408 0 (spComb 0 case4MRow_1408 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1409 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1409 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1409_bind : case4MRow_1409 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1409 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1409_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1409 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1409_ok : checkLimbsB 32 4294967296 1009 1664 1409 0 (spComb 0 case4MRow_1409 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1410 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1410 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1410_bind : case4MRow_1410 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1410 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1410_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1410 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1410_ok : checkLimbsB 32 4294967296 1009 1664 1410 0 (spComb 0 case4MRow_1410 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1411 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1411 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1411_bind : case4MRow_1411 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1411 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1411_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1411 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1411_ok : checkLimbsB 32 4294967296 1009 1664 1411 0 (spComb 0 case4MRow_1411 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1412 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1412 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1412_bind : case4MRow_1412 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1412 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1412_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1412 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1412_ok : checkLimbsB 32 4294967296 1009 1664 1412 0 (spComb 0 case4MRow_1412 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1413 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1413 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1413_bind : case4MRow_1413 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1413 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1413_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1413 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1413_ok : checkLimbsB 32 4294967296 1009 1664 1413 0 (spComb 0 case4MRow_1413 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1414 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1414 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1414_bind : case4MRow_1414 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1414 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1414_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1414 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1414_ok : checkLimbsB 32 4294967296 1009 1664 1414 0 (spComb 0 case4MRow_1414 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1415 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1415 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1415_bind : case4MRow_1415 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1415 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1415_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1415 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1415_ok : checkLimbsB 32 4294967296 1009 1664 1415 0 (spComb 0 case4MRow_1415 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1416 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1416 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1416_bind : case4MRow_1416 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1416 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1416_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1416 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1416_ok : checkLimbsB 32 4294967296 1009 1664 1416 0 (spComb 0 case4MRow_1416 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1417 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1417 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1417_bind : case4MRow_1417 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1417 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1417_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1417 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1417_ok : checkLimbsB 32 4294967296 1009 1664 1417 0 (spComb 0 case4MRow_1417 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1418 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1418 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1418_bind : case4MRow_1418 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1418 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1418_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1418 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1418_ok : checkLimbsB 32 4294967296 1009 1664 1418 0 (spComb 0 case4MRow_1418 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1419 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1419 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1419_bind : case4MRow_1419 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1419 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1419_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1419 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1419_ok : checkLimbsB 32 4294967296 1009 1664 1419 0 (spComb 0 case4MRow_1419 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1420 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1420 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1420_bind : case4MRow_1420 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1420 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1420_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1420 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1420_ok : checkLimbsB 32 4294967296 1009 1664 1420 0 (spComb 0 case4MRow_1420 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1421 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1421 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1421_bind : case4MRow_1421 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1421 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1421_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1421 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1421_ok : checkLimbsB 32 4294967296 1009 1664 1421 0 (spComb 0 case4MRow_1421 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1422 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1422 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1422_bind : case4MRow_1422 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1422 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1422_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1422 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1422_ok : checkLimbsB 32 4294967296 1009 1664 1422 0 (spComb 0 case4MRow_1422 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1423 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1423 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1423_bind : case4MRow_1423 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1423 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1423_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1423 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1423_ok : checkLimbsB 32 4294967296 1009 1664 1423 0 (spComb 0 case4MRow_1423 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1424 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1424 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1424_bind : case4MRow_1424 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1424 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1424_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1424 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1424_ok : checkLimbsB 32 4294967296 1009 1664 1424 0 (spComb 0 case4MRow_1424 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1425 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1425 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1425_bind : case4MRow_1425 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1425 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1425_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1425 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1425_ok : checkLimbsB 32 4294967296 1009 1664 1425 0 (spComb 0 case4MRow_1425 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1426 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1426 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1426_bind : case4MRow_1426 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1426 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1426_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1426 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1426_ok : checkLimbsB 32 4294967296 1009 1664 1426 0 (spComb 0 case4MRow_1426 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1427 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1427 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1427_bind : case4MRow_1427 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1427 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1427_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1427 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1427_ok : checkLimbsB 32 4294967296 1009 1664 1427 0 (spComb 0 case4MRow_1427 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1428 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1428 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1428_bind : case4MRow_1428 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1428 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1428_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1428 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1428_ok : checkLimbsB 32 4294967296 1009 1664 1428 0 (spComb 0 case4MRow_1428 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1429 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1429 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1429_bind : case4MRow_1429 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1429 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1429_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1429 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1429_ok : checkLimbsB 32 4294967296 1009 1664 1429 0 (spComb 0 case4MRow_1429 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1430 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1430 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1430_bind : case4MRow_1430 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1430 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1430_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1430 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1430_ok : checkLimbsB 32 4294967296 1009 1664 1430 0 (spComb 0 case4MRow_1430 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1431 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1431 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1431_bind : case4MRow_1431 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1431 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1431_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1431 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1431_ok : checkLimbsB 32 4294967296 1009 1664 1431 0 (spComb 0 case4MRow_1431 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1432 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1432 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1432_bind : case4MRow_1432 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1432 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1432_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1432 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1432_ok : checkLimbsB 32 4294967296 1009 1664 1432 0 (spComb 0 case4MRow_1432 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1433 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1433 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1433_bind : case4MRow_1433 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1433 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1433_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1433 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1433_ok : checkLimbsB 32 4294967296 1009 1664 1433 0 (spComb 0 case4MRow_1433 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1434 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1434 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1434_bind : case4MRow_1434 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1434 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1434_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1434 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1434_ok : checkLimbsB 32 4294967296 1009 1664 1434 0 (spComb 0 case4MRow_1434 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1435 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1435 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1435_bind : case4MRow_1435 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1435 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1435_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1435 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1435_ok : checkLimbsB 32 4294967296 1009 1664 1435 0 (spComb 0 case4MRow_1435 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1436 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1436 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1436_bind : case4MRow_1436 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1436 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1436_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1436 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1436_ok : checkLimbsB 32 4294967296 1009 1664 1436 0 (spComb 0 case4MRow_1436 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1437 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1437 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1437_bind : case4MRow_1437 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1437 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1437_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1437 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1437_ok : checkLimbsB 32 4294967296 1009 1664 1437 0 (spComb 0 case4MRow_1437 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1438 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1438 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1438_bind : case4MRow_1438 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1438 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1438_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1438 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1438_ok : checkLimbsB 32 4294967296 1009 1664 1438 0 (spComb 0 case4MRow_1438 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1439 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1439 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1439_bind : case4MRow_1439 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1439 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1439_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1439 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1439_ok : checkLimbsB 32 4294967296 1009 1664 1439 0 (spComb 0 case4MRow_1439 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1440 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1440 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1440_bind : case4MRow_1440 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1440 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1440_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1440 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1440_ok : checkLimbsB 32 4294967296 1009 1664 1440 0 (spComb 0 case4MRow_1440 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1441 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1441 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1441_bind : case4MRow_1441 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1441 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1441_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1441 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1441_ok : checkLimbsB 32 4294967296 1009 1664 1441 0 (spComb 0 case4MRow_1441 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_40 : List (List ℕ) := [
  case4MRow_1404, case4MRow_1405, case4MRow_1406, case4MRow_1407, case4MRow_1408, case4MRow_1409, case4MRow_1410, case4MRow_1411,
  case4MRow_1412, case4MRow_1413, case4MRow_1414, case4MRow_1415, case4MRow_1416, case4MRow_1417, case4MRow_1418, case4MRow_1419,
  case4MRow_1420, case4MRow_1421, case4MRow_1422, case4MRow_1423, case4MRow_1424, case4MRow_1425, case4MRow_1426, case4MRow_1427,
  case4MRow_1428, case4MRow_1429, case4MRow_1430, case4MRow_1431, case4MRow_1432, case4MRow_1433, case4MRow_1434, case4MRow_1435,
  case4MRow_1436, case4MRow_1437, case4MRow_1438, case4MRow_1439, case4MRow_1440, case4MRow_1441
]
theorem case4MRows_40_len : case4MRows_40.length = 38 := by simp only [case4MRows_40, List.length_cons, List.length_nil]

theorem case4NBound_c40 (i : ℕ) (h1 : 1404 ≤ i) (h2 : i < 1442) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1423
    (Packed53.rangeSplit 1413
      (Packed53.rangeSplit 1408
        (Packed53.rangeSplit 1406
          (Packed53.rangeSplit 1405
            (Packed53.rangeOne case4NBound_1404_ok)
            (Packed53.rangeOne case4NBound_1405_ok))
          (Packed53.rangeSplit 1407
            (Packed53.rangeOne case4NBound_1406_ok)
            (Packed53.rangeOne case4NBound_1407_ok)))
        (Packed53.rangeSplit 1410
          (Packed53.rangeSplit 1409
            (Packed53.rangeOne case4NBound_1408_ok)
            (Packed53.rangeOne case4NBound_1409_ok))
          (Packed53.rangeSplit 1411
            (Packed53.rangeOne case4NBound_1410_ok)
            (Packed53.rangeSplit 1412
              (Packed53.rangeOne case4NBound_1411_ok)
              (Packed53.rangeOne case4NBound_1412_ok)))))
      (Packed53.rangeSplit 1418
        (Packed53.rangeSplit 1415
          (Packed53.rangeSplit 1414
            (Packed53.rangeOne case4NBound_1413_ok)
            (Packed53.rangeOne case4NBound_1414_ok))
          (Packed53.rangeSplit 1416
            (Packed53.rangeOne case4NBound_1415_ok)
            (Packed53.rangeSplit 1417
              (Packed53.rangeOne case4NBound_1416_ok)
              (Packed53.rangeOne case4NBound_1417_ok))))
        (Packed53.rangeSplit 1420
          (Packed53.rangeSplit 1419
            (Packed53.rangeOne case4NBound_1418_ok)
            (Packed53.rangeOne case4NBound_1419_ok))
          (Packed53.rangeSplit 1421
            (Packed53.rangeOne case4NBound_1420_ok)
            (Packed53.rangeSplit 1422
              (Packed53.rangeOne case4NBound_1421_ok)
              (Packed53.rangeOne case4NBound_1422_ok))))))
    (Packed53.rangeSplit 1432
      (Packed53.rangeSplit 1427
        (Packed53.rangeSplit 1425
          (Packed53.rangeSplit 1424
            (Packed53.rangeOne case4NBound_1423_ok)
            (Packed53.rangeOne case4NBound_1424_ok))
          (Packed53.rangeSplit 1426
            (Packed53.rangeOne case4NBound_1425_ok)
            (Packed53.rangeOne case4NBound_1426_ok)))
        (Packed53.rangeSplit 1429
          (Packed53.rangeSplit 1428
            (Packed53.rangeOne case4NBound_1427_ok)
            (Packed53.rangeOne case4NBound_1428_ok))
          (Packed53.rangeSplit 1430
            (Packed53.rangeOne case4NBound_1429_ok)
            (Packed53.rangeSplit 1431
              (Packed53.rangeOne case4NBound_1430_ok)
              (Packed53.rangeOne case4NBound_1431_ok)))))
      (Packed53.rangeSplit 1437
        (Packed53.rangeSplit 1434
          (Packed53.rangeSplit 1433
            (Packed53.rangeOne case4NBound_1432_ok)
            (Packed53.rangeOne case4NBound_1433_ok))
          (Packed53.rangeSplit 1435
            (Packed53.rangeOne case4NBound_1434_ok)
            (Packed53.rangeSplit 1436
              (Packed53.rangeOne case4NBound_1435_ok)
              (Packed53.rangeOne case4NBound_1436_ok))))
        (Packed53.rangeSplit 1439
          (Packed53.rangeSplit 1438
            (Packed53.rangeOne case4NBound_1437_ok)
            (Packed53.rangeOne case4NBound_1438_ok))
          (Packed53.rangeSplit 1440
            (Packed53.rangeOne case4NBound_1439_ok)
            (Packed53.rangeSplit 1441
              (Packed53.rangeOne case4NBound_1440_ok)
              (Packed53.rangeOne case4NBound_1441_ok)))))))

theorem case4MRow_bind_c40 (i : ℕ) (h1 : 1404 ≤ i) (h2 : i < 1442) :
    case4MRows_40.getD (i - 1404) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1423
    (Packed53.rangeSplit 1413
      (Packed53.rangeSplit 1408
        (Packed53.rangeSplit 1406
          (Packed53.rangeSplit 1405
            (Packed53.rangeOne case4MRow_1404_bind)
            (Packed53.rangeOne case4MRow_1405_bind))
          (Packed53.rangeSplit 1407
            (Packed53.rangeOne case4MRow_1406_bind)
            (Packed53.rangeOne case4MRow_1407_bind)))
        (Packed53.rangeSplit 1410
          (Packed53.rangeSplit 1409
            (Packed53.rangeOne case4MRow_1408_bind)
            (Packed53.rangeOne case4MRow_1409_bind))
          (Packed53.rangeSplit 1411
            (Packed53.rangeOne case4MRow_1410_bind)
            (Packed53.rangeSplit 1412
              (Packed53.rangeOne case4MRow_1411_bind)
              (Packed53.rangeOne case4MRow_1412_bind)))))
      (Packed53.rangeSplit 1418
        (Packed53.rangeSplit 1415
          (Packed53.rangeSplit 1414
            (Packed53.rangeOne case4MRow_1413_bind)
            (Packed53.rangeOne case4MRow_1414_bind))
          (Packed53.rangeSplit 1416
            (Packed53.rangeOne case4MRow_1415_bind)
            (Packed53.rangeSplit 1417
              (Packed53.rangeOne case4MRow_1416_bind)
              (Packed53.rangeOne case4MRow_1417_bind))))
        (Packed53.rangeSplit 1420
          (Packed53.rangeSplit 1419
            (Packed53.rangeOne case4MRow_1418_bind)
            (Packed53.rangeOne case4MRow_1419_bind))
          (Packed53.rangeSplit 1421
            (Packed53.rangeOne case4MRow_1420_bind)
            (Packed53.rangeSplit 1422
              (Packed53.rangeOne case4MRow_1421_bind)
              (Packed53.rangeOne case4MRow_1422_bind))))))
    (Packed53.rangeSplit 1432
      (Packed53.rangeSplit 1427
        (Packed53.rangeSplit 1425
          (Packed53.rangeSplit 1424
            (Packed53.rangeOne case4MRow_1423_bind)
            (Packed53.rangeOne case4MRow_1424_bind))
          (Packed53.rangeSplit 1426
            (Packed53.rangeOne case4MRow_1425_bind)
            (Packed53.rangeOne case4MRow_1426_bind)))
        (Packed53.rangeSplit 1429
          (Packed53.rangeSplit 1428
            (Packed53.rangeOne case4MRow_1427_bind)
            (Packed53.rangeOne case4MRow_1428_bind))
          (Packed53.rangeSplit 1430
            (Packed53.rangeOne case4MRow_1429_bind)
            (Packed53.rangeSplit 1431
              (Packed53.rangeOne case4MRow_1430_bind)
              (Packed53.rangeOne case4MRow_1431_bind)))))
      (Packed53.rangeSplit 1437
        (Packed53.rangeSplit 1434
          (Packed53.rangeSplit 1433
            (Packed53.rangeOne case4MRow_1432_bind)
            (Packed53.rangeOne case4MRow_1433_bind))
          (Packed53.rangeSplit 1435
            (Packed53.rangeOne case4MRow_1434_bind)
            (Packed53.rangeSplit 1436
              (Packed53.rangeOne case4MRow_1435_bind)
              (Packed53.rangeOne case4MRow_1436_bind))))
        (Packed53.rangeSplit 1439
          (Packed53.rangeSplit 1438
            (Packed53.rangeOne case4MRow_1437_bind)
            (Packed53.rangeOne case4MRow_1438_bind))
          (Packed53.rangeSplit 1440
            (Packed53.rangeOne case4MRow_1439_bind)
            (Packed53.rangeSplit 1441
              (Packed53.rangeOne case4MRow_1440_bind)
              (Packed53.rangeOne case4MRow_1441_bind)))))))

theorem case4Row_ok_c40 (i : ℕ) (h1 : 1404 ≤ i) (h2 : i < 1442) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_40.getD (i - 1404) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1423
    (Packed53.rangeSplit 1413
      (Packed53.rangeSplit 1408
        (Packed53.rangeSplit 1406
          (Packed53.rangeSplit 1405
            (Packed53.rangeOne case4Row_1404_ok)
            (Packed53.rangeOne case4Row_1405_ok))
          (Packed53.rangeSplit 1407
            (Packed53.rangeOne case4Row_1406_ok)
            (Packed53.rangeOne case4Row_1407_ok)))
        (Packed53.rangeSplit 1410
          (Packed53.rangeSplit 1409
            (Packed53.rangeOne case4Row_1408_ok)
            (Packed53.rangeOne case4Row_1409_ok))
          (Packed53.rangeSplit 1411
            (Packed53.rangeOne case4Row_1410_ok)
            (Packed53.rangeSplit 1412
              (Packed53.rangeOne case4Row_1411_ok)
              (Packed53.rangeOne case4Row_1412_ok)))))
      (Packed53.rangeSplit 1418
        (Packed53.rangeSplit 1415
          (Packed53.rangeSplit 1414
            (Packed53.rangeOne case4Row_1413_ok)
            (Packed53.rangeOne case4Row_1414_ok))
          (Packed53.rangeSplit 1416
            (Packed53.rangeOne case4Row_1415_ok)
            (Packed53.rangeSplit 1417
              (Packed53.rangeOne case4Row_1416_ok)
              (Packed53.rangeOne case4Row_1417_ok))))
        (Packed53.rangeSplit 1420
          (Packed53.rangeSplit 1419
            (Packed53.rangeOne case4Row_1418_ok)
            (Packed53.rangeOne case4Row_1419_ok))
          (Packed53.rangeSplit 1421
            (Packed53.rangeOne case4Row_1420_ok)
            (Packed53.rangeSplit 1422
              (Packed53.rangeOne case4Row_1421_ok)
              (Packed53.rangeOne case4Row_1422_ok))))))
    (Packed53.rangeSplit 1432
      (Packed53.rangeSplit 1427
        (Packed53.rangeSplit 1425
          (Packed53.rangeSplit 1424
            (Packed53.rangeOne case4Row_1423_ok)
            (Packed53.rangeOne case4Row_1424_ok))
          (Packed53.rangeSplit 1426
            (Packed53.rangeOne case4Row_1425_ok)
            (Packed53.rangeOne case4Row_1426_ok)))
        (Packed53.rangeSplit 1429
          (Packed53.rangeSplit 1428
            (Packed53.rangeOne case4Row_1427_ok)
            (Packed53.rangeOne case4Row_1428_ok))
          (Packed53.rangeSplit 1430
            (Packed53.rangeOne case4Row_1429_ok)
            (Packed53.rangeSplit 1431
              (Packed53.rangeOne case4Row_1430_ok)
              (Packed53.rangeOne case4Row_1431_ok)))))
      (Packed53.rangeSplit 1437
        (Packed53.rangeSplit 1434
          (Packed53.rangeSplit 1433
            (Packed53.rangeOne case4Row_1432_ok)
            (Packed53.rangeOne case4Row_1433_ok))
          (Packed53.rangeSplit 1435
            (Packed53.rangeOne case4Row_1434_ok)
            (Packed53.rangeSplit 1436
              (Packed53.rangeOne case4Row_1435_ok)
              (Packed53.rangeOne case4Row_1436_ok))))
        (Packed53.rangeSplit 1439
          (Packed53.rangeSplit 1438
            (Packed53.rangeOne case4Row_1437_ok)
            (Packed53.rangeOne case4Row_1438_ok))
          (Packed53.rangeSplit 1440
            (Packed53.rangeOne case4Row_1439_ok)
            (Packed53.rangeSplit 1441
              (Packed53.rangeOne case4Row_1440_ok)
              (Packed53.rangeOne case4Row_1441_ok)))))))

end Conjectures.Erdos.P931
