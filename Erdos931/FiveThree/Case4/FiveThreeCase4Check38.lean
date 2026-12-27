module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_1359 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1359_bind : case4MRow_1359 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1359_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1359 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1359_ok : checkLimbsB 32 4294967296 1009 1664 1359 0 (spComb 0 case4MRow_1359 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1360 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1360_bind : case4MRow_1360 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1360_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1360 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1360_ok : checkLimbsB 32 4294967296 1009 1664 1360 0 (spComb 0 case4MRow_1360 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1361 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1361_bind : case4MRow_1361 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1361_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1361 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1361_ok : checkLimbsB 32 4294967296 1009 1664 1361 0 (spComb 0 case4MRow_1361 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1362 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1362_bind : case4MRow_1362 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1362_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1362 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1362_ok : checkLimbsB 32 4294967296 1009 1664 1362 0 (spComb 0 case4MRow_1362 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1363 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1363_bind : case4MRow_1363 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1363_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1363 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1363_ok : checkLimbsB 32 4294967296 1009 1664 1363 0 (spComb 0 case4MRow_1363 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1364 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1364_bind : case4MRow_1364 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1364_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1364 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1364_ok : checkLimbsB 32 4294967296 1009 1664 1364 0 (spComb 0 case4MRow_1364 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1365 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1365_bind : case4MRow_1365 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1365_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1365 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1365_ok : checkLimbsB 32 4294967296 1009 1664 1365 0 (spComb 0 case4MRow_1365 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1366 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1366_bind : case4MRow_1366 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1366_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1366 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1366_ok : checkLimbsB 32 4294967296 1009 1664 1366 0 (spComb 0 case4MRow_1366 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1367 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1367_bind : case4MRow_1367 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1367_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1367 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1367_ok : checkLimbsB 32 4294967296 1009 1664 1367 0 (spComb 0 case4MRow_1367 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1368 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1368_bind : case4MRow_1368 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1368_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1368 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1368_ok : checkLimbsB 32 4294967296 1009 1664 1368 0 (spComb 0 case4MRow_1368 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1369 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1369_bind : case4MRow_1369 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1369_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1369 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1369_ok : checkLimbsB 32 4294967296 1009 1664 1369 0 (spComb 0 case4MRow_1369 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1370 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1370_bind : case4MRow_1370 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1370_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1370 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1370_ok : checkLimbsB 32 4294967296 1009 1664 1370 0 (spComb 0 case4MRow_1370 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1371 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1371_bind : case4MRow_1371 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1371_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1371 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1371_ok : checkLimbsB 32 4294967296 1009 1664 1371 0 (spComb 0 case4MRow_1371 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1372 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1372 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1372_bind : case4MRow_1372 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1372 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1372_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1372 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1372_ok : checkLimbsB 32 4294967296 1009 1664 1372 0 (spComb 0 case4MRow_1372 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1373 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1373 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1373_bind : case4MRow_1373 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1373 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1373_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1373 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1373_ok : checkLimbsB 32 4294967296 1009 1664 1373 0 (spComb 0 case4MRow_1373 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1374 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1374 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1374_bind : case4MRow_1374 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1374 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1374_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1374 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1374_ok : checkLimbsB 32 4294967296 1009 1664 1374 0 (spComb 0 case4MRow_1374 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1375 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1375 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1375_bind : case4MRow_1375 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1375 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1375_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1375 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1375_ok : checkLimbsB 32 4294967296 1009 1664 1375 0 (spComb 0 case4MRow_1375 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1376 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1376 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1376_bind : case4MRow_1376 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1376 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1376_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1376 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1376_ok : checkLimbsB 32 4294967296 1009 1664 1376 0 (spComb 0 case4MRow_1376 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1377 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1377 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1377_bind : case4MRow_1377 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1377 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1377_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1377 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1377_ok : checkLimbsB 32 4294967296 1009 1664 1377 0 (spComb 0 case4MRow_1377 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1378 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1378 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1378_bind : case4MRow_1378 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1378 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1378_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1378 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1378_ok : checkLimbsB 32 4294967296 1009 1664 1378 0 (spComb 0 case4MRow_1378 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1379 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1379 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1379_bind : case4MRow_1379 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1379 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1379_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1379 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1379_ok : checkLimbsB 32 4294967296 1009 1664 1379 0 (spComb 0 case4MRow_1379 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1380 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1380 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1380_bind : case4MRow_1380 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1380 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1380_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1380 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1380_ok : checkLimbsB 32 4294967296 1009 1664 1380 0 (spComb 0 case4MRow_1380 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1381 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1381 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1381_bind : case4MRow_1381 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1381 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1381_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1381 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1381_ok : checkLimbsB 32 4294967296 1009 1664 1381 0 (spComb 0 case4MRow_1381 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_38 : List (List ℕ) := [
  case4MRow_1359, case4MRow_1360, case4MRow_1361, case4MRow_1362, case4MRow_1363, case4MRow_1364, case4MRow_1365, case4MRow_1366,
  case4MRow_1367, case4MRow_1368, case4MRow_1369, case4MRow_1370, case4MRow_1371, case4MRow_1372, case4MRow_1373, case4MRow_1374,
  case4MRow_1375, case4MRow_1376, case4MRow_1377, case4MRow_1378, case4MRow_1379, case4MRow_1380, case4MRow_1381
]
theorem case4MRows_38_len : case4MRows_38.length = 23 := by simp only [case4MRows_38, List.length_cons, List.length_nil]

theorem case4NBound_c38 (i : ℕ) (h1 : 1359 ≤ i) (h2 : i < 1382) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1370
    (Packed53.rangeSplit 1364
      (Packed53.rangeSplit 1361
        (Packed53.rangeSplit 1360
          (Packed53.rangeOne case4NBound_1359_ok)
          (Packed53.rangeOne case4NBound_1360_ok))
        (Packed53.rangeSplit 1362
          (Packed53.rangeOne case4NBound_1361_ok)
          (Packed53.rangeSplit 1363
            (Packed53.rangeOne case4NBound_1362_ok)
            (Packed53.rangeOne case4NBound_1363_ok))))
      (Packed53.rangeSplit 1367
        (Packed53.rangeSplit 1365
          (Packed53.rangeOne case4NBound_1364_ok)
          (Packed53.rangeSplit 1366
            (Packed53.rangeOne case4NBound_1365_ok)
            (Packed53.rangeOne case4NBound_1366_ok)))
        (Packed53.rangeSplit 1368
          (Packed53.rangeOne case4NBound_1367_ok)
          (Packed53.rangeSplit 1369
            (Packed53.rangeOne case4NBound_1368_ok)
            (Packed53.rangeOne case4NBound_1369_ok)))))
    (Packed53.rangeSplit 1376
      (Packed53.rangeSplit 1373
        (Packed53.rangeSplit 1371
          (Packed53.rangeOne case4NBound_1370_ok)
          (Packed53.rangeSplit 1372
            (Packed53.rangeOne case4NBound_1371_ok)
            (Packed53.rangeOne case4NBound_1372_ok)))
        (Packed53.rangeSplit 1374
          (Packed53.rangeOne case4NBound_1373_ok)
          (Packed53.rangeSplit 1375
            (Packed53.rangeOne case4NBound_1374_ok)
            (Packed53.rangeOne case4NBound_1375_ok))))
      (Packed53.rangeSplit 1379
        (Packed53.rangeSplit 1377
          (Packed53.rangeOne case4NBound_1376_ok)
          (Packed53.rangeSplit 1378
            (Packed53.rangeOne case4NBound_1377_ok)
            (Packed53.rangeOne case4NBound_1378_ok)))
        (Packed53.rangeSplit 1380
          (Packed53.rangeOne case4NBound_1379_ok)
          (Packed53.rangeSplit 1381
            (Packed53.rangeOne case4NBound_1380_ok)
            (Packed53.rangeOne case4NBound_1381_ok))))))

theorem case4MRow_bind_c38 (i : ℕ) (h1 : 1359 ≤ i) (h2 : i < 1382) :
    case4MRows_38.getD (i - 1359) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1370
    (Packed53.rangeSplit 1364
      (Packed53.rangeSplit 1361
        (Packed53.rangeSplit 1360
          (Packed53.rangeOne case4MRow_1359_bind)
          (Packed53.rangeOne case4MRow_1360_bind))
        (Packed53.rangeSplit 1362
          (Packed53.rangeOne case4MRow_1361_bind)
          (Packed53.rangeSplit 1363
            (Packed53.rangeOne case4MRow_1362_bind)
            (Packed53.rangeOne case4MRow_1363_bind))))
      (Packed53.rangeSplit 1367
        (Packed53.rangeSplit 1365
          (Packed53.rangeOne case4MRow_1364_bind)
          (Packed53.rangeSplit 1366
            (Packed53.rangeOne case4MRow_1365_bind)
            (Packed53.rangeOne case4MRow_1366_bind)))
        (Packed53.rangeSplit 1368
          (Packed53.rangeOne case4MRow_1367_bind)
          (Packed53.rangeSplit 1369
            (Packed53.rangeOne case4MRow_1368_bind)
            (Packed53.rangeOne case4MRow_1369_bind)))))
    (Packed53.rangeSplit 1376
      (Packed53.rangeSplit 1373
        (Packed53.rangeSplit 1371
          (Packed53.rangeOne case4MRow_1370_bind)
          (Packed53.rangeSplit 1372
            (Packed53.rangeOne case4MRow_1371_bind)
            (Packed53.rangeOne case4MRow_1372_bind)))
        (Packed53.rangeSplit 1374
          (Packed53.rangeOne case4MRow_1373_bind)
          (Packed53.rangeSplit 1375
            (Packed53.rangeOne case4MRow_1374_bind)
            (Packed53.rangeOne case4MRow_1375_bind))))
      (Packed53.rangeSplit 1379
        (Packed53.rangeSplit 1377
          (Packed53.rangeOne case4MRow_1376_bind)
          (Packed53.rangeSplit 1378
            (Packed53.rangeOne case4MRow_1377_bind)
            (Packed53.rangeOne case4MRow_1378_bind)))
        (Packed53.rangeSplit 1380
          (Packed53.rangeOne case4MRow_1379_bind)
          (Packed53.rangeSplit 1381
            (Packed53.rangeOne case4MRow_1380_bind)
            (Packed53.rangeOne case4MRow_1381_bind))))))

theorem case4Row_ok_c38 (i : ℕ) (h1 : 1359 ≤ i) (h2 : i < 1382) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_38.getD (i - 1359) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1370
    (Packed53.rangeSplit 1364
      (Packed53.rangeSplit 1361
        (Packed53.rangeSplit 1360
          (Packed53.rangeOne case4Row_1359_ok)
          (Packed53.rangeOne case4Row_1360_ok))
        (Packed53.rangeSplit 1362
          (Packed53.rangeOne case4Row_1361_ok)
          (Packed53.rangeSplit 1363
            (Packed53.rangeOne case4Row_1362_ok)
            (Packed53.rangeOne case4Row_1363_ok))))
      (Packed53.rangeSplit 1367
        (Packed53.rangeSplit 1365
          (Packed53.rangeOne case4Row_1364_ok)
          (Packed53.rangeSplit 1366
            (Packed53.rangeOne case4Row_1365_ok)
            (Packed53.rangeOne case4Row_1366_ok)))
        (Packed53.rangeSplit 1368
          (Packed53.rangeOne case4Row_1367_ok)
          (Packed53.rangeSplit 1369
            (Packed53.rangeOne case4Row_1368_ok)
            (Packed53.rangeOne case4Row_1369_ok)))))
    (Packed53.rangeSplit 1376
      (Packed53.rangeSplit 1373
        (Packed53.rangeSplit 1371
          (Packed53.rangeOne case4Row_1370_ok)
          (Packed53.rangeSplit 1372
            (Packed53.rangeOne case4Row_1371_ok)
            (Packed53.rangeOne case4Row_1372_ok)))
        (Packed53.rangeSplit 1374
          (Packed53.rangeOne case4Row_1373_ok)
          (Packed53.rangeSplit 1375
            (Packed53.rangeOne case4Row_1374_ok)
            (Packed53.rangeOne case4Row_1375_ok))))
      (Packed53.rangeSplit 1379
        (Packed53.rangeSplit 1377
          (Packed53.rangeOne case4Row_1376_ok)
          (Packed53.rangeSplit 1378
            (Packed53.rangeOne case4Row_1377_ok)
            (Packed53.rangeOne case4Row_1378_ok)))
        (Packed53.rangeSplit 1380
          (Packed53.rangeOne case4Row_1379_ok)
          (Packed53.rangeSplit 1381
            (Packed53.rangeOne case4Row_1380_ok)
            (Packed53.rangeOne case4Row_1381_ok))))))

end Conjectures.Erdos.P931
