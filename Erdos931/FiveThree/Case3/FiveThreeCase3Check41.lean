module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_1358 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1358_bind : case3MRow_1358 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1358_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1358 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1358_ok : checkLimbsB 32 4294967296 1009 1649 1358 0 (spComb 0 case3MRow_1358 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1359 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1359_bind : case3MRow_1359 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1359_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1359 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1359_ok : checkLimbsB 32 4294967296 1009 1649 1359 0 (spComb 0 case3MRow_1359 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1360 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1360_bind : case3MRow_1360 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1360_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1360 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1360_ok : checkLimbsB 32 4294967296 1009 1649 1360 0 (spComb 0 case3MRow_1360 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1361 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1361_bind : case3MRow_1361 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1361_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1361 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1361_ok : checkLimbsB 32 4294967296 1009 1649 1361 0 (spComb 0 case3MRow_1361 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1362 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1362_bind : case3MRow_1362 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1362_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1362 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1362_ok : checkLimbsB 32 4294967296 1009 1649 1362 0 (spComb 0 case3MRow_1362 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1363 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1363_bind : case3MRow_1363 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1363_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1363 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1363_ok : checkLimbsB 32 4294967296 1009 1649 1363 0 (spComb 0 case3MRow_1363 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1364 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1364_bind : case3MRow_1364 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1364_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1364 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1364_ok : checkLimbsB 32 4294967296 1009 1649 1364 0 (spComb 0 case3MRow_1364 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1365 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1365_bind : case3MRow_1365 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1365_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1365 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1365_ok : checkLimbsB 32 4294967296 1009 1649 1365 0 (spComb 0 case3MRow_1365 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1366 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1366_bind : case3MRow_1366 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1366_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1366 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1366_ok : checkLimbsB 32 4294967296 1009 1649 1366 0 (spComb 0 case3MRow_1366 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1367 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1367_bind : case3MRow_1367 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1367_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1367 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1367_ok : checkLimbsB 32 4294967296 1009 1649 1367 0 (spComb 0 case3MRow_1367 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1368 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1368_bind : case3MRow_1368 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1368_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1368 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1368_ok : checkLimbsB 32 4294967296 1009 1649 1368 0 (spComb 0 case3MRow_1368 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1369 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1369_bind : case3MRow_1369 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1369_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1369 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1369_ok : checkLimbsB 32 4294967296 1009 1649 1369 0 (spComb 0 case3MRow_1369 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1370 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1370_bind : case3MRow_1370 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1370_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1370 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1370_ok : checkLimbsB 32 4294967296 1009 1649 1370 0 (spComb 0 case3MRow_1370 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1371 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1371_bind : case3MRow_1371 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1371_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1371 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1371_ok : checkLimbsB 32 4294967296 1009 1649 1371 0 (spComb 0 case3MRow_1371 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1372 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1372 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1372_bind : case3MRow_1372 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1372 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1372_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1372 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1372_ok : checkLimbsB 32 4294967296 1009 1649 1372 0 (spComb 0 case3MRow_1372 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1373 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1373 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1373_bind : case3MRow_1373 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1373 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1373_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1373 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1373_ok : checkLimbsB 32 4294967296 1009 1649 1373 0 (spComb 0 case3MRow_1373 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1374 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1374 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1374_bind : case3MRow_1374 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1374 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1374_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1374 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1374_ok : checkLimbsB 32 4294967296 1009 1649 1374 0 (spComb 0 case3MRow_1374 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1375 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1375 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1375_bind : case3MRow_1375 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1375 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1375_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1375 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1375_ok : checkLimbsB 32 4294967296 1009 1649 1375 0 (spComb 0 case3MRow_1375 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1376 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1376 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1376_bind : case3MRow_1376 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1376 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1376_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1376 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1376_ok : checkLimbsB 32 4294967296 1009 1649 1376 0 (spComb 0 case3MRow_1376 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1377 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1377 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1377_bind : case3MRow_1377 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1377 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1377_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1377 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1377_ok : checkLimbsB 32 4294967296 1009 1649 1377 0 (spComb 0 case3MRow_1377 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1378 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1378 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1378_bind : case3MRow_1378 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1378 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1378_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1378 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1378_ok : checkLimbsB 32 4294967296 1009 1649 1378 0 (spComb 0 case3MRow_1378 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_41 : List (List ℕ) := [
  case3MRow_1358, case3MRow_1359, case3MRow_1360, case3MRow_1361, case3MRow_1362, case3MRow_1363, case3MRow_1364, case3MRow_1365,
  case3MRow_1366, case3MRow_1367, case3MRow_1368, case3MRow_1369, case3MRow_1370, case3MRow_1371, case3MRow_1372, case3MRow_1373,
  case3MRow_1374, case3MRow_1375, case3MRow_1376, case3MRow_1377, case3MRow_1378
]
theorem case3MRows_41_len : case3MRows_41.length = 21 := by simp only [case3MRows_41, List.length_cons, List.length_nil]

theorem case3NBound_c41 (i : ℕ) (h1 : 1358 ≤ i) (h2 : i < 1379) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1368
    (Packed53.rangeSplit 1363
      (Packed53.rangeSplit 1360
        (Packed53.rangeSplit 1359
          (Packed53.rangeOne case3NBound_1358_ok)
          (Packed53.rangeOne case3NBound_1359_ok))
        (Packed53.rangeSplit 1361
          (Packed53.rangeOne case3NBound_1360_ok)
          (Packed53.rangeSplit 1362
            (Packed53.rangeOne case3NBound_1361_ok)
            (Packed53.rangeOne case3NBound_1362_ok))))
      (Packed53.rangeSplit 1365
        (Packed53.rangeSplit 1364
          (Packed53.rangeOne case3NBound_1363_ok)
          (Packed53.rangeOne case3NBound_1364_ok))
        (Packed53.rangeSplit 1366
          (Packed53.rangeOne case3NBound_1365_ok)
          (Packed53.rangeSplit 1367
            (Packed53.rangeOne case3NBound_1366_ok)
            (Packed53.rangeOne case3NBound_1367_ok)))))
    (Packed53.rangeSplit 1373
      (Packed53.rangeSplit 1370
        (Packed53.rangeSplit 1369
          (Packed53.rangeOne case3NBound_1368_ok)
          (Packed53.rangeOne case3NBound_1369_ok))
        (Packed53.rangeSplit 1371
          (Packed53.rangeOne case3NBound_1370_ok)
          (Packed53.rangeSplit 1372
            (Packed53.rangeOne case3NBound_1371_ok)
            (Packed53.rangeOne case3NBound_1372_ok))))
      (Packed53.rangeSplit 1376
        (Packed53.rangeSplit 1374
          (Packed53.rangeOne case3NBound_1373_ok)
          (Packed53.rangeSplit 1375
            (Packed53.rangeOne case3NBound_1374_ok)
            (Packed53.rangeOne case3NBound_1375_ok)))
        (Packed53.rangeSplit 1377
          (Packed53.rangeOne case3NBound_1376_ok)
          (Packed53.rangeSplit 1378
            (Packed53.rangeOne case3NBound_1377_ok)
            (Packed53.rangeOne case3NBound_1378_ok))))))

theorem case3MRow_bind_c41 (i : ℕ) (h1 : 1358 ≤ i) (h2 : i < 1379) :
    case3MRows_41.getD (i - 1358) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1368
    (Packed53.rangeSplit 1363
      (Packed53.rangeSplit 1360
        (Packed53.rangeSplit 1359
          (Packed53.rangeOne case3MRow_1358_bind)
          (Packed53.rangeOne case3MRow_1359_bind))
        (Packed53.rangeSplit 1361
          (Packed53.rangeOne case3MRow_1360_bind)
          (Packed53.rangeSplit 1362
            (Packed53.rangeOne case3MRow_1361_bind)
            (Packed53.rangeOne case3MRow_1362_bind))))
      (Packed53.rangeSplit 1365
        (Packed53.rangeSplit 1364
          (Packed53.rangeOne case3MRow_1363_bind)
          (Packed53.rangeOne case3MRow_1364_bind))
        (Packed53.rangeSplit 1366
          (Packed53.rangeOne case3MRow_1365_bind)
          (Packed53.rangeSplit 1367
            (Packed53.rangeOne case3MRow_1366_bind)
            (Packed53.rangeOne case3MRow_1367_bind)))))
    (Packed53.rangeSplit 1373
      (Packed53.rangeSplit 1370
        (Packed53.rangeSplit 1369
          (Packed53.rangeOne case3MRow_1368_bind)
          (Packed53.rangeOne case3MRow_1369_bind))
        (Packed53.rangeSplit 1371
          (Packed53.rangeOne case3MRow_1370_bind)
          (Packed53.rangeSplit 1372
            (Packed53.rangeOne case3MRow_1371_bind)
            (Packed53.rangeOne case3MRow_1372_bind))))
      (Packed53.rangeSplit 1376
        (Packed53.rangeSplit 1374
          (Packed53.rangeOne case3MRow_1373_bind)
          (Packed53.rangeSplit 1375
            (Packed53.rangeOne case3MRow_1374_bind)
            (Packed53.rangeOne case3MRow_1375_bind)))
        (Packed53.rangeSplit 1377
          (Packed53.rangeOne case3MRow_1376_bind)
          (Packed53.rangeSplit 1378
            (Packed53.rangeOne case3MRow_1377_bind)
            (Packed53.rangeOne case3MRow_1378_bind))))))

theorem case3Row_ok_c41 (i : ℕ) (h1 : 1358 ≤ i) (h2 : i < 1379) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_41.getD (i - 1358) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1368
    (Packed53.rangeSplit 1363
      (Packed53.rangeSplit 1360
        (Packed53.rangeSplit 1359
          (Packed53.rangeOne case3Row_1358_ok)
          (Packed53.rangeOne case3Row_1359_ok))
        (Packed53.rangeSplit 1361
          (Packed53.rangeOne case3Row_1360_ok)
          (Packed53.rangeSplit 1362
            (Packed53.rangeOne case3Row_1361_ok)
            (Packed53.rangeOne case3Row_1362_ok))))
      (Packed53.rangeSplit 1365
        (Packed53.rangeSplit 1364
          (Packed53.rangeOne case3Row_1363_ok)
          (Packed53.rangeOne case3Row_1364_ok))
        (Packed53.rangeSplit 1366
          (Packed53.rangeOne case3Row_1365_ok)
          (Packed53.rangeSplit 1367
            (Packed53.rangeOne case3Row_1366_ok)
            (Packed53.rangeOne case3Row_1367_ok)))))
    (Packed53.rangeSplit 1373
      (Packed53.rangeSplit 1370
        (Packed53.rangeSplit 1369
          (Packed53.rangeOne case3Row_1368_ok)
          (Packed53.rangeOne case3Row_1369_ok))
        (Packed53.rangeSplit 1371
          (Packed53.rangeOne case3Row_1370_ok)
          (Packed53.rangeSplit 1372
            (Packed53.rangeOne case3Row_1371_ok)
            (Packed53.rangeOne case3Row_1372_ok))))
      (Packed53.rangeSplit 1376
        (Packed53.rangeSplit 1374
          (Packed53.rangeOne case3Row_1373_ok)
          (Packed53.rangeSplit 1375
            (Packed53.rangeOne case3Row_1374_ok)
            (Packed53.rangeOne case3Row_1375_ok)))
        (Packed53.rangeSplit 1377
          (Packed53.rangeOne case3Row_1376_ok)
          (Packed53.rangeSplit 1378
            (Packed53.rangeOne case3Row_1377_ok)
            (Packed53.rangeOne case3Row_1378_ok))))))

end Conjectures.Erdos.P931
