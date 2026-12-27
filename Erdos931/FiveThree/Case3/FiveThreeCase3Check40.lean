module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_1335 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1335_bind : case3MRow_1335 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1335_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1335 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1335_ok : checkLimbsB 32 4294967296 1009 1649 1335 0 (spComb 0 case3MRow_1335 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1336 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1336_bind : case3MRow_1336 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1336_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1336 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1336_ok : checkLimbsB 32 4294967296 1009 1649 1336 0 (spComb 0 case3MRow_1336 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1337 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1337_bind : case3MRow_1337 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1337_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1337 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1337_ok : checkLimbsB 32 4294967296 1009 1649 1337 0 (spComb 0 case3MRow_1337 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1338 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1338_bind : case3MRow_1338 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1338_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1338 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1338_ok : checkLimbsB 32 4294967296 1009 1649 1338 0 (spComb 0 case3MRow_1338 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1339 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1339_bind : case3MRow_1339 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1339_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1339 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1339_ok : checkLimbsB 32 4294967296 1009 1649 1339 0 (spComb 0 case3MRow_1339 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1340 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1340_bind : case3MRow_1340 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1340_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1340 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1340_ok : checkLimbsB 32 4294967296 1009 1649 1340 0 (spComb 0 case3MRow_1340 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1341 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1341_bind : case3MRow_1341 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1341_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1341 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1341_ok : checkLimbsB 32 4294967296 1009 1649 1341 0 (spComb 0 case3MRow_1341 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1342 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1342_bind : case3MRow_1342 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1342_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1342 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1342_ok : checkLimbsB 32 4294967296 1009 1649 1342 0 (spComb 0 case3MRow_1342 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1343 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1343_bind : case3MRow_1343 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1343_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1343 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1343_ok : checkLimbsB 32 4294967296 1009 1649 1343 0 (spComb 0 case3MRow_1343 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1344 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1344_bind : case3MRow_1344 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1344_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1344 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1344_ok : checkLimbsB 32 4294967296 1009 1649 1344 0 (spComb 0 case3MRow_1344 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1345 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1345_bind : case3MRow_1345 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1345_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1345 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1345_ok : checkLimbsB 32 4294967296 1009 1649 1345 0 (spComb 0 case3MRow_1345 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1346 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1346_bind : case3MRow_1346 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1346_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1346 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1346_ok : checkLimbsB 32 4294967296 1009 1649 1346 0 (spComb 0 case3MRow_1346 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1347 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1347_bind : case3MRow_1347 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1347_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1347 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1347_ok : checkLimbsB 32 4294967296 1009 1649 1347 0 (spComb 0 case3MRow_1347 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1348 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1348_bind : case3MRow_1348 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1348_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1348 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1348_ok : checkLimbsB 32 4294967296 1009 1649 1348 0 (spComb 0 case3MRow_1348 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1349 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1349_bind : case3MRow_1349 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1349_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1349 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1349_ok : checkLimbsB 32 4294967296 1009 1649 1349 0 (spComb 0 case3MRow_1349 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1350 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1350_bind : case3MRow_1350 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1350_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1350 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1350_ok : checkLimbsB 32 4294967296 1009 1649 1350 0 (spComb 0 case3MRow_1350 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1351 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1351_bind : case3MRow_1351 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1351_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1351 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1351_ok : checkLimbsB 32 4294967296 1009 1649 1351 0 (spComb 0 case3MRow_1351 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1352 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1352_bind : case3MRow_1352 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1352_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1352 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1352_ok : checkLimbsB 32 4294967296 1009 1649 1352 0 (spComb 0 case3MRow_1352 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1353 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1353_bind : case3MRow_1353 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1353_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1353 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1353_ok : checkLimbsB 32 4294967296 1009 1649 1353 0 (spComb 0 case3MRow_1353 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1354 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1354_bind : case3MRow_1354 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1354_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1354 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1354_ok : checkLimbsB 32 4294967296 1009 1649 1354 0 (spComb 0 case3MRow_1354 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1355 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1355_bind : case3MRow_1355 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1355_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1355 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1355_ok : checkLimbsB 32 4294967296 1009 1649 1355 0 (spComb 0 case3MRow_1355 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1356 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1356_bind : case3MRow_1356 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1356_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1356 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1356_ok : checkLimbsB 32 4294967296 1009 1649 1356 0 (spComb 0 case3MRow_1356 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1357 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1357_bind : case3MRow_1357 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1357_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1357 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1357_ok : checkLimbsB 32 4294967296 1009 1649 1357 0 (spComb 0 case3MRow_1357 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_40 : List (List ℕ) := [
  case3MRow_1335, case3MRow_1336, case3MRow_1337, case3MRow_1338, case3MRow_1339, case3MRow_1340, case3MRow_1341, case3MRow_1342,
  case3MRow_1343, case3MRow_1344, case3MRow_1345, case3MRow_1346, case3MRow_1347, case3MRow_1348, case3MRow_1349, case3MRow_1350,
  case3MRow_1351, case3MRow_1352, case3MRow_1353, case3MRow_1354, case3MRow_1355, case3MRow_1356, case3MRow_1357
]
theorem case3MRows_40_len : case3MRows_40.length = 23 := by simp only [case3MRows_40, List.length_cons, List.length_nil]

theorem case3NBound_c40 (i : ℕ) (h1 : 1335 ≤ i) (h2 : i < 1358) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1346
    (Packed53.rangeSplit 1340
      (Packed53.rangeSplit 1337
        (Packed53.rangeSplit 1336
          (Packed53.rangeOne case3NBound_1335_ok)
          (Packed53.rangeOne case3NBound_1336_ok))
        (Packed53.rangeSplit 1338
          (Packed53.rangeOne case3NBound_1337_ok)
          (Packed53.rangeSplit 1339
            (Packed53.rangeOne case3NBound_1338_ok)
            (Packed53.rangeOne case3NBound_1339_ok))))
      (Packed53.rangeSplit 1343
        (Packed53.rangeSplit 1341
          (Packed53.rangeOne case3NBound_1340_ok)
          (Packed53.rangeSplit 1342
            (Packed53.rangeOne case3NBound_1341_ok)
            (Packed53.rangeOne case3NBound_1342_ok)))
        (Packed53.rangeSplit 1344
          (Packed53.rangeOne case3NBound_1343_ok)
          (Packed53.rangeSplit 1345
            (Packed53.rangeOne case3NBound_1344_ok)
            (Packed53.rangeOne case3NBound_1345_ok)))))
    (Packed53.rangeSplit 1352
      (Packed53.rangeSplit 1349
        (Packed53.rangeSplit 1347
          (Packed53.rangeOne case3NBound_1346_ok)
          (Packed53.rangeSplit 1348
            (Packed53.rangeOne case3NBound_1347_ok)
            (Packed53.rangeOne case3NBound_1348_ok)))
        (Packed53.rangeSplit 1350
          (Packed53.rangeOne case3NBound_1349_ok)
          (Packed53.rangeSplit 1351
            (Packed53.rangeOne case3NBound_1350_ok)
            (Packed53.rangeOne case3NBound_1351_ok))))
      (Packed53.rangeSplit 1355
        (Packed53.rangeSplit 1353
          (Packed53.rangeOne case3NBound_1352_ok)
          (Packed53.rangeSplit 1354
            (Packed53.rangeOne case3NBound_1353_ok)
            (Packed53.rangeOne case3NBound_1354_ok)))
        (Packed53.rangeSplit 1356
          (Packed53.rangeOne case3NBound_1355_ok)
          (Packed53.rangeSplit 1357
            (Packed53.rangeOne case3NBound_1356_ok)
            (Packed53.rangeOne case3NBound_1357_ok))))))

theorem case3MRow_bind_c40 (i : ℕ) (h1 : 1335 ≤ i) (h2 : i < 1358) :
    case3MRows_40.getD (i - 1335) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1346
    (Packed53.rangeSplit 1340
      (Packed53.rangeSplit 1337
        (Packed53.rangeSplit 1336
          (Packed53.rangeOne case3MRow_1335_bind)
          (Packed53.rangeOne case3MRow_1336_bind))
        (Packed53.rangeSplit 1338
          (Packed53.rangeOne case3MRow_1337_bind)
          (Packed53.rangeSplit 1339
            (Packed53.rangeOne case3MRow_1338_bind)
            (Packed53.rangeOne case3MRow_1339_bind))))
      (Packed53.rangeSplit 1343
        (Packed53.rangeSplit 1341
          (Packed53.rangeOne case3MRow_1340_bind)
          (Packed53.rangeSplit 1342
            (Packed53.rangeOne case3MRow_1341_bind)
            (Packed53.rangeOne case3MRow_1342_bind)))
        (Packed53.rangeSplit 1344
          (Packed53.rangeOne case3MRow_1343_bind)
          (Packed53.rangeSplit 1345
            (Packed53.rangeOne case3MRow_1344_bind)
            (Packed53.rangeOne case3MRow_1345_bind)))))
    (Packed53.rangeSplit 1352
      (Packed53.rangeSplit 1349
        (Packed53.rangeSplit 1347
          (Packed53.rangeOne case3MRow_1346_bind)
          (Packed53.rangeSplit 1348
            (Packed53.rangeOne case3MRow_1347_bind)
            (Packed53.rangeOne case3MRow_1348_bind)))
        (Packed53.rangeSplit 1350
          (Packed53.rangeOne case3MRow_1349_bind)
          (Packed53.rangeSplit 1351
            (Packed53.rangeOne case3MRow_1350_bind)
            (Packed53.rangeOne case3MRow_1351_bind))))
      (Packed53.rangeSplit 1355
        (Packed53.rangeSplit 1353
          (Packed53.rangeOne case3MRow_1352_bind)
          (Packed53.rangeSplit 1354
            (Packed53.rangeOne case3MRow_1353_bind)
            (Packed53.rangeOne case3MRow_1354_bind)))
        (Packed53.rangeSplit 1356
          (Packed53.rangeOne case3MRow_1355_bind)
          (Packed53.rangeSplit 1357
            (Packed53.rangeOne case3MRow_1356_bind)
            (Packed53.rangeOne case3MRow_1357_bind))))))

theorem case3Row_ok_c40 (i : ℕ) (h1 : 1335 ≤ i) (h2 : i < 1358) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_40.getD (i - 1335) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1346
    (Packed53.rangeSplit 1340
      (Packed53.rangeSplit 1337
        (Packed53.rangeSplit 1336
          (Packed53.rangeOne case3Row_1335_ok)
          (Packed53.rangeOne case3Row_1336_ok))
        (Packed53.rangeSplit 1338
          (Packed53.rangeOne case3Row_1337_ok)
          (Packed53.rangeSplit 1339
            (Packed53.rangeOne case3Row_1338_ok)
            (Packed53.rangeOne case3Row_1339_ok))))
      (Packed53.rangeSplit 1343
        (Packed53.rangeSplit 1341
          (Packed53.rangeOne case3Row_1340_ok)
          (Packed53.rangeSplit 1342
            (Packed53.rangeOne case3Row_1341_ok)
            (Packed53.rangeOne case3Row_1342_ok)))
        (Packed53.rangeSplit 1344
          (Packed53.rangeOne case3Row_1343_ok)
          (Packed53.rangeSplit 1345
            (Packed53.rangeOne case3Row_1344_ok)
            (Packed53.rangeOne case3Row_1345_ok)))))
    (Packed53.rangeSplit 1352
      (Packed53.rangeSplit 1349
        (Packed53.rangeSplit 1347
          (Packed53.rangeOne case3Row_1346_ok)
          (Packed53.rangeSplit 1348
            (Packed53.rangeOne case3Row_1347_ok)
            (Packed53.rangeOne case3Row_1348_ok)))
        (Packed53.rangeSplit 1350
          (Packed53.rangeOne case3Row_1349_ok)
          (Packed53.rangeSplit 1351
            (Packed53.rangeOne case3Row_1350_ok)
            (Packed53.rangeOne case3Row_1351_ok))))
      (Packed53.rangeSplit 1355
        (Packed53.rangeSplit 1353
          (Packed53.rangeOne case3Row_1352_ok)
          (Packed53.rangeSplit 1354
            (Packed53.rangeOne case3Row_1353_ok)
            (Packed53.rangeOne case3Row_1354_ok)))
        (Packed53.rangeSplit 1356
          (Packed53.rangeOne case3Row_1355_ok)
          (Packed53.rangeSplit 1357
            (Packed53.rangeOne case3Row_1356_ok)
            (Packed53.rangeOne case3Row_1357_ok))))))

end Conjectures.Erdos.P931
