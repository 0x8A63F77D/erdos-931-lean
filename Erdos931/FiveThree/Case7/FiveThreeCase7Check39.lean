module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_1363 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1363_bind : case7MRow_1363 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1363_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1363 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1363_ok : checkLimbsB 32 4294967296 1009 1601 1363 0 (spComb 0 case7MRow_1363 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1364 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1364_bind : case7MRow_1364 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1364_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1364 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1364_ok : checkLimbsB 32 4294967296 1009 1601 1364 0 (spComb 0 case7MRow_1364 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1365 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1365_bind : case7MRow_1365 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1365_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1365 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1365_ok : checkLimbsB 32 4294967296 1009 1601 1365 0 (spComb 0 case7MRow_1365 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1366 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1366_bind : case7MRow_1366 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1366_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1366 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1366_ok : checkLimbsB 32 4294967296 1009 1601 1366 0 (spComb 0 case7MRow_1366 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1367 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1367_bind : case7MRow_1367 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1367_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1367 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1367_ok : checkLimbsB 32 4294967296 1009 1601 1367 0 (spComb 0 case7MRow_1367 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1368 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1368_bind : case7MRow_1368 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1368_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1368 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1368_ok : checkLimbsB 32 4294967296 1009 1601 1368 0 (spComb 0 case7MRow_1368 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1369 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1369_bind : case7MRow_1369 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1369_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1369 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1369_ok : checkLimbsB 32 4294967296 1009 1601 1369 0 (spComb 0 case7MRow_1369 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1370 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1370_bind : case7MRow_1370 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1370_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1370 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1370_ok : checkLimbsB 32 4294967296 1009 1601 1370 0 (spComb 0 case7MRow_1370 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1371 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1371_bind : case7MRow_1371 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1371_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1371 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1371_ok : checkLimbsB 32 4294967296 1009 1601 1371 0 (spComb 0 case7MRow_1371 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1372 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1372 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1372_bind : case7MRow_1372 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1372 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1372_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1372 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1372_ok : checkLimbsB 32 4294967296 1009 1601 1372 0 (spComb 0 case7MRow_1372 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1373 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1373 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1373_bind : case7MRow_1373 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1373 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1373_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1373 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1373_ok : checkLimbsB 32 4294967296 1009 1601 1373 0 (spComb 0 case7MRow_1373 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1374 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1374 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1374_bind : case7MRow_1374 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1374 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1374_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1374 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1374_ok : checkLimbsB 32 4294967296 1009 1601 1374 0 (spComb 0 case7MRow_1374 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1375 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1375 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1375_bind : case7MRow_1375 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1375 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1375_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1375 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1375_ok : checkLimbsB 32 4294967296 1009 1601 1375 0 (spComb 0 case7MRow_1375 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1376 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1376 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1376_bind : case7MRow_1376 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1376 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1376_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1376 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1376_ok : checkLimbsB 32 4294967296 1009 1601 1376 0 (spComb 0 case7MRow_1376 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1377 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1377 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1377_bind : case7MRow_1377 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1377 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1377_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1377 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1377_ok : checkLimbsB 32 4294967296 1009 1601 1377 0 (spComb 0 case7MRow_1377 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1378 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1378 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1378_bind : case7MRow_1378 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1378 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1378_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1378 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1378_ok : checkLimbsB 32 4294967296 1009 1601 1378 0 (spComb 0 case7MRow_1378 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1379 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1379 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1379_bind : case7MRow_1379 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1379 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1379_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1379 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1379_ok : checkLimbsB 32 4294967296 1009 1601 1379 0 (spComb 0 case7MRow_1379 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1380 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1380 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1380_bind : case7MRow_1380 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1380 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1380_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1380 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1380_ok : checkLimbsB 32 4294967296 1009 1601 1380 0 (spComb 0 case7MRow_1380 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1381 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1381 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1381_bind : case7MRow_1381 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1381 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1381_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1381 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1381_ok : checkLimbsB 32 4294967296 1009 1601 1381 0 (spComb 0 case7MRow_1381 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1382 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1382 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1382_bind : case7MRow_1382 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1382 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1382_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1382 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1382_ok : checkLimbsB 32 4294967296 1009 1601 1382 0 (spComb 0 case7MRow_1382 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1383 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1383 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1383_bind : case7MRow_1383 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1383 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1383_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1383 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1383_ok : checkLimbsB 32 4294967296 1009 1601 1383 0 (spComb 0 case7MRow_1383 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1384 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1384 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1384_bind : case7MRow_1384 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1384 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1384_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1384 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1384_ok : checkLimbsB 32 4294967296 1009 1601 1384 0 (spComb 0 case7MRow_1384 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1385 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1385 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1385_bind : case7MRow_1385 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1385 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1385_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1385 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1385_ok : checkLimbsB 32 4294967296 1009 1601 1385 0 (spComb 0 case7MRow_1385 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1386 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1386 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1386_bind : case7MRow_1386 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1386 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1386_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1386 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1386_ok : checkLimbsB 32 4294967296 1009 1601 1386 0 (spComb 0 case7MRow_1386 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1387 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1387 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1387_bind : case7MRow_1387 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1387 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1387_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1387 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1387_ok : checkLimbsB 32 4294967296 1009 1601 1387 0 (spComb 0 case7MRow_1387 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_39 : List (List ℕ) := [
  case7MRow_1363, case7MRow_1364, case7MRow_1365, case7MRow_1366, case7MRow_1367, case7MRow_1368, case7MRow_1369, case7MRow_1370,
  case7MRow_1371, case7MRow_1372, case7MRow_1373, case7MRow_1374, case7MRow_1375, case7MRow_1376, case7MRow_1377, case7MRow_1378,
  case7MRow_1379, case7MRow_1380, case7MRow_1381, case7MRow_1382, case7MRow_1383, case7MRow_1384, case7MRow_1385, case7MRow_1386,
  case7MRow_1387
]
theorem case7MRows_39_len : case7MRows_39.length = 25 := by simp only [case7MRows_39, List.length_cons, List.length_nil]

theorem case7NBound_c39 (i : ℕ) (h1 : 1363 ≤ i) (h2 : i < 1388) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1375
    (Packed53.rangeSplit 1369
      (Packed53.rangeSplit 1366
        (Packed53.rangeSplit 1364
          (Packed53.rangeOne case7NBound_1363_ok)
          (Packed53.rangeSplit 1365
            (Packed53.rangeOne case7NBound_1364_ok)
            (Packed53.rangeOne case7NBound_1365_ok)))
        (Packed53.rangeSplit 1367
          (Packed53.rangeOne case7NBound_1366_ok)
          (Packed53.rangeSplit 1368
            (Packed53.rangeOne case7NBound_1367_ok)
            (Packed53.rangeOne case7NBound_1368_ok))))
      (Packed53.rangeSplit 1372
        (Packed53.rangeSplit 1370
          (Packed53.rangeOne case7NBound_1369_ok)
          (Packed53.rangeSplit 1371
            (Packed53.rangeOne case7NBound_1370_ok)
            (Packed53.rangeOne case7NBound_1371_ok)))
        (Packed53.rangeSplit 1373
          (Packed53.rangeOne case7NBound_1372_ok)
          (Packed53.rangeSplit 1374
            (Packed53.rangeOne case7NBound_1373_ok)
            (Packed53.rangeOne case7NBound_1374_ok)))))
    (Packed53.rangeSplit 1381
      (Packed53.rangeSplit 1378
        (Packed53.rangeSplit 1376
          (Packed53.rangeOne case7NBound_1375_ok)
          (Packed53.rangeSplit 1377
            (Packed53.rangeOne case7NBound_1376_ok)
            (Packed53.rangeOne case7NBound_1377_ok)))
        (Packed53.rangeSplit 1379
          (Packed53.rangeOne case7NBound_1378_ok)
          (Packed53.rangeSplit 1380
            (Packed53.rangeOne case7NBound_1379_ok)
            (Packed53.rangeOne case7NBound_1380_ok))))
      (Packed53.rangeSplit 1384
        (Packed53.rangeSplit 1382
          (Packed53.rangeOne case7NBound_1381_ok)
          (Packed53.rangeSplit 1383
            (Packed53.rangeOne case7NBound_1382_ok)
            (Packed53.rangeOne case7NBound_1383_ok)))
        (Packed53.rangeSplit 1386
          (Packed53.rangeSplit 1385
            (Packed53.rangeOne case7NBound_1384_ok)
            (Packed53.rangeOne case7NBound_1385_ok))
          (Packed53.rangeSplit 1387
            (Packed53.rangeOne case7NBound_1386_ok)
            (Packed53.rangeOne case7NBound_1387_ok))))))

theorem case7MRow_bind_c39 (i : ℕ) (h1 : 1363 ≤ i) (h2 : i < 1388) :
    case7MRows_39.getD (i - 1363) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1375
    (Packed53.rangeSplit 1369
      (Packed53.rangeSplit 1366
        (Packed53.rangeSplit 1364
          (Packed53.rangeOne case7MRow_1363_bind)
          (Packed53.rangeSplit 1365
            (Packed53.rangeOne case7MRow_1364_bind)
            (Packed53.rangeOne case7MRow_1365_bind)))
        (Packed53.rangeSplit 1367
          (Packed53.rangeOne case7MRow_1366_bind)
          (Packed53.rangeSplit 1368
            (Packed53.rangeOne case7MRow_1367_bind)
            (Packed53.rangeOne case7MRow_1368_bind))))
      (Packed53.rangeSplit 1372
        (Packed53.rangeSplit 1370
          (Packed53.rangeOne case7MRow_1369_bind)
          (Packed53.rangeSplit 1371
            (Packed53.rangeOne case7MRow_1370_bind)
            (Packed53.rangeOne case7MRow_1371_bind)))
        (Packed53.rangeSplit 1373
          (Packed53.rangeOne case7MRow_1372_bind)
          (Packed53.rangeSplit 1374
            (Packed53.rangeOne case7MRow_1373_bind)
            (Packed53.rangeOne case7MRow_1374_bind)))))
    (Packed53.rangeSplit 1381
      (Packed53.rangeSplit 1378
        (Packed53.rangeSplit 1376
          (Packed53.rangeOne case7MRow_1375_bind)
          (Packed53.rangeSplit 1377
            (Packed53.rangeOne case7MRow_1376_bind)
            (Packed53.rangeOne case7MRow_1377_bind)))
        (Packed53.rangeSplit 1379
          (Packed53.rangeOne case7MRow_1378_bind)
          (Packed53.rangeSplit 1380
            (Packed53.rangeOne case7MRow_1379_bind)
            (Packed53.rangeOne case7MRow_1380_bind))))
      (Packed53.rangeSplit 1384
        (Packed53.rangeSplit 1382
          (Packed53.rangeOne case7MRow_1381_bind)
          (Packed53.rangeSplit 1383
            (Packed53.rangeOne case7MRow_1382_bind)
            (Packed53.rangeOne case7MRow_1383_bind)))
        (Packed53.rangeSplit 1386
          (Packed53.rangeSplit 1385
            (Packed53.rangeOne case7MRow_1384_bind)
            (Packed53.rangeOne case7MRow_1385_bind))
          (Packed53.rangeSplit 1387
            (Packed53.rangeOne case7MRow_1386_bind)
            (Packed53.rangeOne case7MRow_1387_bind))))))

theorem case7Row_ok_c39 (i : ℕ) (h1 : 1363 ≤ i) (h2 : i < 1388) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_39.getD (i - 1363) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1375
    (Packed53.rangeSplit 1369
      (Packed53.rangeSplit 1366
        (Packed53.rangeSplit 1364
          (Packed53.rangeOne case7Row_1363_ok)
          (Packed53.rangeSplit 1365
            (Packed53.rangeOne case7Row_1364_ok)
            (Packed53.rangeOne case7Row_1365_ok)))
        (Packed53.rangeSplit 1367
          (Packed53.rangeOne case7Row_1366_ok)
          (Packed53.rangeSplit 1368
            (Packed53.rangeOne case7Row_1367_ok)
            (Packed53.rangeOne case7Row_1368_ok))))
      (Packed53.rangeSplit 1372
        (Packed53.rangeSplit 1370
          (Packed53.rangeOne case7Row_1369_ok)
          (Packed53.rangeSplit 1371
            (Packed53.rangeOne case7Row_1370_ok)
            (Packed53.rangeOne case7Row_1371_ok)))
        (Packed53.rangeSplit 1373
          (Packed53.rangeOne case7Row_1372_ok)
          (Packed53.rangeSplit 1374
            (Packed53.rangeOne case7Row_1373_ok)
            (Packed53.rangeOne case7Row_1374_ok)))))
    (Packed53.rangeSplit 1381
      (Packed53.rangeSplit 1378
        (Packed53.rangeSplit 1376
          (Packed53.rangeOne case7Row_1375_ok)
          (Packed53.rangeSplit 1377
            (Packed53.rangeOne case7Row_1376_ok)
            (Packed53.rangeOne case7Row_1377_ok)))
        (Packed53.rangeSplit 1379
          (Packed53.rangeOne case7Row_1378_ok)
          (Packed53.rangeSplit 1380
            (Packed53.rangeOne case7Row_1379_ok)
            (Packed53.rangeOne case7Row_1380_ok))))
      (Packed53.rangeSplit 1384
        (Packed53.rangeSplit 1382
          (Packed53.rangeOne case7Row_1381_ok)
          (Packed53.rangeSplit 1383
            (Packed53.rangeOne case7Row_1382_ok)
            (Packed53.rangeOne case7Row_1383_ok)))
        (Packed53.rangeSplit 1386
          (Packed53.rangeSplit 1385
            (Packed53.rangeOne case7Row_1384_ok)
            (Packed53.rangeOne case7Row_1385_ok))
          (Packed53.rangeSplit 1387
            (Packed53.rangeOne case7Row_1386_ok)
            (Packed53.rangeOne case7Row_1387_ok))))))

end Conjectures.Erdos.P931
