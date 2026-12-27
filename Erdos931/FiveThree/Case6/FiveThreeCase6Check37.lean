module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_1306 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1306_bind : case6MRow_1306 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1306_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1306 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1306_ok : checkLimbsB 32 4294967296 1009 1601 1306 0 (spComb 0 case6MRow_1306 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1307 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1307_bind : case6MRow_1307 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1307_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1307 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1307_ok : checkLimbsB 32 4294967296 1009 1601 1307 0 (spComb 0 case6MRow_1307 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1308 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1308_bind : case6MRow_1308 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1308_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1308 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1308_ok : checkLimbsB 32 4294967296 1009 1601 1308 0 (spComb 0 case6MRow_1308 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1309 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1309_bind : case6MRow_1309 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1309_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1309 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1309_ok : checkLimbsB 32 4294967296 1009 1601 1309 0 (spComb 0 case6MRow_1309 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1310 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1310_bind : case6MRow_1310 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1310_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1310 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1310_ok : checkLimbsB 32 4294967296 1009 1601 1310 0 (spComb 0 case6MRow_1310 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1311 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1311_bind : case6MRow_1311 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1311_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1311 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1311_ok : checkLimbsB 32 4294967296 1009 1601 1311 0 (spComb 0 case6MRow_1311 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1312 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1312_bind : case6MRow_1312 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1312_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1312 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1312_ok : checkLimbsB 32 4294967296 1009 1601 1312 0 (spComb 0 case6MRow_1312 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1313 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1313_bind : case6MRow_1313 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1313_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1313 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1313_ok : checkLimbsB 32 4294967296 1009 1601 1313 0 (spComb 0 case6MRow_1313 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1314 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1314_bind : case6MRow_1314 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1314_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1314 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1314_ok : checkLimbsB 32 4294967296 1009 1601 1314 0 (spComb 0 case6MRow_1314 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1315 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1315_bind : case6MRow_1315 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1315_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1315 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1315_ok : checkLimbsB 32 4294967296 1009 1601 1315 0 (spComb 0 case6MRow_1315 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1316 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1316_bind : case6MRow_1316 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1316_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1316 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1316_ok : checkLimbsB 32 4294967296 1009 1601 1316 0 (spComb 0 case6MRow_1316 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1317 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1317_bind : case6MRow_1317 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1317_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1317 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1317_ok : checkLimbsB 32 4294967296 1009 1601 1317 0 (spComb 0 case6MRow_1317 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1318 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1318_bind : case6MRow_1318 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1318_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1318 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1318_ok : checkLimbsB 32 4294967296 1009 1601 1318 0 (spComb 0 case6MRow_1318 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1319 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1319_bind : case6MRow_1319 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1319_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1319 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1319_ok : checkLimbsB 32 4294967296 1009 1601 1319 0 (spComb 0 case6MRow_1319 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1320 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1320_bind : case6MRow_1320 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1320_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1320 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1320_ok : checkLimbsB 32 4294967296 1009 1601 1320 0 (spComb 0 case6MRow_1320 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1321 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1321_bind : case6MRow_1321 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1321_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1321 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1321_ok : checkLimbsB 32 4294967296 1009 1601 1321 0 (spComb 0 case6MRow_1321 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1322 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1322_bind : case6MRow_1322 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1322_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1322 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1322_ok : checkLimbsB 32 4294967296 1009 1601 1322 0 (spComb 0 case6MRow_1322 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1323 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1323_bind : case6MRow_1323 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1323_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1323 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1323_ok : checkLimbsB 32 4294967296 1009 1601 1323 0 (spComb 0 case6MRow_1323 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1324 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1324_bind : case6MRow_1324 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1324_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1324 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1324_ok : checkLimbsB 32 4294967296 1009 1601 1324 0 (spComb 0 case6MRow_1324 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1325 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1325_bind : case6MRow_1325 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1325_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1325 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1325_ok : checkLimbsB 32 4294967296 1009 1601 1325 0 (spComb 0 case6MRow_1325 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1326 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1326_bind : case6MRow_1326 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1326_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1326 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1326_ok : checkLimbsB 32 4294967296 1009 1601 1326 0 (spComb 0 case6MRow_1326 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1327 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1327_bind : case6MRow_1327 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1327_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1327 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1327_ok : checkLimbsB 32 4294967296 1009 1601 1327 0 (spComb 0 case6MRow_1327 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1328 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1328_bind : case6MRow_1328 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1328_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1328 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1328_ok : checkLimbsB 32 4294967296 1009 1601 1328 0 (spComb 0 case6MRow_1328 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_37 : List (List ℕ) := [
  case6MRow_1306, case6MRow_1307, case6MRow_1308, case6MRow_1309, case6MRow_1310, case6MRow_1311, case6MRow_1312, case6MRow_1313,
  case6MRow_1314, case6MRow_1315, case6MRow_1316, case6MRow_1317, case6MRow_1318, case6MRow_1319, case6MRow_1320, case6MRow_1321,
  case6MRow_1322, case6MRow_1323, case6MRow_1324, case6MRow_1325, case6MRow_1326, case6MRow_1327, case6MRow_1328
]
theorem case6MRows_37_len : case6MRows_37.length = 23 := by simp only [case6MRows_37, List.length_cons, List.length_nil]

theorem case6NBound_c37 (i : ℕ) (h1 : 1306 ≤ i) (h2 : i < 1329) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1317
    (Packed53.rangeSplit 1311
      (Packed53.rangeSplit 1308
        (Packed53.rangeSplit 1307
          (Packed53.rangeOne case6NBound_1306_ok)
          (Packed53.rangeOne case6NBound_1307_ok))
        (Packed53.rangeSplit 1309
          (Packed53.rangeOne case6NBound_1308_ok)
          (Packed53.rangeSplit 1310
            (Packed53.rangeOne case6NBound_1309_ok)
            (Packed53.rangeOne case6NBound_1310_ok))))
      (Packed53.rangeSplit 1314
        (Packed53.rangeSplit 1312
          (Packed53.rangeOne case6NBound_1311_ok)
          (Packed53.rangeSplit 1313
            (Packed53.rangeOne case6NBound_1312_ok)
            (Packed53.rangeOne case6NBound_1313_ok)))
        (Packed53.rangeSplit 1315
          (Packed53.rangeOne case6NBound_1314_ok)
          (Packed53.rangeSplit 1316
            (Packed53.rangeOne case6NBound_1315_ok)
            (Packed53.rangeOne case6NBound_1316_ok)))))
    (Packed53.rangeSplit 1323
      (Packed53.rangeSplit 1320
        (Packed53.rangeSplit 1318
          (Packed53.rangeOne case6NBound_1317_ok)
          (Packed53.rangeSplit 1319
            (Packed53.rangeOne case6NBound_1318_ok)
            (Packed53.rangeOne case6NBound_1319_ok)))
        (Packed53.rangeSplit 1321
          (Packed53.rangeOne case6NBound_1320_ok)
          (Packed53.rangeSplit 1322
            (Packed53.rangeOne case6NBound_1321_ok)
            (Packed53.rangeOne case6NBound_1322_ok))))
      (Packed53.rangeSplit 1326
        (Packed53.rangeSplit 1324
          (Packed53.rangeOne case6NBound_1323_ok)
          (Packed53.rangeSplit 1325
            (Packed53.rangeOne case6NBound_1324_ok)
            (Packed53.rangeOne case6NBound_1325_ok)))
        (Packed53.rangeSplit 1327
          (Packed53.rangeOne case6NBound_1326_ok)
          (Packed53.rangeSplit 1328
            (Packed53.rangeOne case6NBound_1327_ok)
            (Packed53.rangeOne case6NBound_1328_ok))))))

theorem case6MRow_bind_c37 (i : ℕ) (h1 : 1306 ≤ i) (h2 : i < 1329) :
    case6MRows_37.getD (i - 1306) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1317
    (Packed53.rangeSplit 1311
      (Packed53.rangeSplit 1308
        (Packed53.rangeSplit 1307
          (Packed53.rangeOne case6MRow_1306_bind)
          (Packed53.rangeOne case6MRow_1307_bind))
        (Packed53.rangeSplit 1309
          (Packed53.rangeOne case6MRow_1308_bind)
          (Packed53.rangeSplit 1310
            (Packed53.rangeOne case6MRow_1309_bind)
            (Packed53.rangeOne case6MRow_1310_bind))))
      (Packed53.rangeSplit 1314
        (Packed53.rangeSplit 1312
          (Packed53.rangeOne case6MRow_1311_bind)
          (Packed53.rangeSplit 1313
            (Packed53.rangeOne case6MRow_1312_bind)
            (Packed53.rangeOne case6MRow_1313_bind)))
        (Packed53.rangeSplit 1315
          (Packed53.rangeOne case6MRow_1314_bind)
          (Packed53.rangeSplit 1316
            (Packed53.rangeOne case6MRow_1315_bind)
            (Packed53.rangeOne case6MRow_1316_bind)))))
    (Packed53.rangeSplit 1323
      (Packed53.rangeSplit 1320
        (Packed53.rangeSplit 1318
          (Packed53.rangeOne case6MRow_1317_bind)
          (Packed53.rangeSplit 1319
            (Packed53.rangeOne case6MRow_1318_bind)
            (Packed53.rangeOne case6MRow_1319_bind)))
        (Packed53.rangeSplit 1321
          (Packed53.rangeOne case6MRow_1320_bind)
          (Packed53.rangeSplit 1322
            (Packed53.rangeOne case6MRow_1321_bind)
            (Packed53.rangeOne case6MRow_1322_bind))))
      (Packed53.rangeSplit 1326
        (Packed53.rangeSplit 1324
          (Packed53.rangeOne case6MRow_1323_bind)
          (Packed53.rangeSplit 1325
            (Packed53.rangeOne case6MRow_1324_bind)
            (Packed53.rangeOne case6MRow_1325_bind)))
        (Packed53.rangeSplit 1327
          (Packed53.rangeOne case6MRow_1326_bind)
          (Packed53.rangeSplit 1328
            (Packed53.rangeOne case6MRow_1327_bind)
            (Packed53.rangeOne case6MRow_1328_bind))))))

theorem case6Row_ok_c37 (i : ℕ) (h1 : 1306 ≤ i) (h2 : i < 1329) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_37.getD (i - 1306) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1317
    (Packed53.rangeSplit 1311
      (Packed53.rangeSplit 1308
        (Packed53.rangeSplit 1307
          (Packed53.rangeOne case6Row_1306_ok)
          (Packed53.rangeOne case6Row_1307_ok))
        (Packed53.rangeSplit 1309
          (Packed53.rangeOne case6Row_1308_ok)
          (Packed53.rangeSplit 1310
            (Packed53.rangeOne case6Row_1309_ok)
            (Packed53.rangeOne case6Row_1310_ok))))
      (Packed53.rangeSplit 1314
        (Packed53.rangeSplit 1312
          (Packed53.rangeOne case6Row_1311_ok)
          (Packed53.rangeSplit 1313
            (Packed53.rangeOne case6Row_1312_ok)
            (Packed53.rangeOne case6Row_1313_ok)))
        (Packed53.rangeSplit 1315
          (Packed53.rangeOne case6Row_1314_ok)
          (Packed53.rangeSplit 1316
            (Packed53.rangeOne case6Row_1315_ok)
            (Packed53.rangeOne case6Row_1316_ok)))))
    (Packed53.rangeSplit 1323
      (Packed53.rangeSplit 1320
        (Packed53.rangeSplit 1318
          (Packed53.rangeOne case6Row_1317_ok)
          (Packed53.rangeSplit 1319
            (Packed53.rangeOne case6Row_1318_ok)
            (Packed53.rangeOne case6Row_1319_ok)))
        (Packed53.rangeSplit 1321
          (Packed53.rangeOne case6Row_1320_ok)
          (Packed53.rangeSplit 1322
            (Packed53.rangeOne case6Row_1321_ok)
            (Packed53.rangeOne case6Row_1322_ok))))
      (Packed53.rangeSplit 1326
        (Packed53.rangeSplit 1324
          (Packed53.rangeOne case6Row_1323_ok)
          (Packed53.rangeSplit 1325
            (Packed53.rangeOne case6Row_1324_ok)
            (Packed53.rangeOne case6Row_1325_ok)))
        (Packed53.rangeSplit 1327
          (Packed53.rangeOne case6Row_1326_ok)
          (Packed53.rangeSplit 1328
            (Packed53.rangeOne case6Row_1327_ok)
            (Packed53.rangeOne case6Row_1328_ok))))))

end Conjectures.Erdos.P931
