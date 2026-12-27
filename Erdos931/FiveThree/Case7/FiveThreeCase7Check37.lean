module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_1303 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1303_bind : case7MRow_1303 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1303_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1303 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1303_ok : checkLimbsB 32 4294967296 1009 1601 1303 0 (spComb 0 case7MRow_1303 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1304 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1304_bind : case7MRow_1304 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1304_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1304 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1304_ok : checkLimbsB 32 4294967296 1009 1601 1304 0 (spComb 0 case7MRow_1304 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1305 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1305_bind : case7MRow_1305 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1305_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1305 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1305_ok : checkLimbsB 32 4294967296 1009 1601 1305 0 (spComb 0 case7MRow_1305 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1306 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1306_bind : case7MRow_1306 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1306_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1306 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1306_ok : checkLimbsB 32 4294967296 1009 1601 1306 0 (spComb 0 case7MRow_1306 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1307 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1307_bind : case7MRow_1307 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1307_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1307 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1307_ok : checkLimbsB 32 4294967296 1009 1601 1307 0 (spComb 0 case7MRow_1307 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1308 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1308_bind : case7MRow_1308 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1308_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1308 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1308_ok : checkLimbsB 32 4294967296 1009 1601 1308 0 (spComb 0 case7MRow_1308 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1309 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1309_bind : case7MRow_1309 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1309_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1309 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1309_ok : checkLimbsB 32 4294967296 1009 1601 1309 0 (spComb 0 case7MRow_1309 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1310 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1310_bind : case7MRow_1310 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1310_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1310 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1310_ok : checkLimbsB 32 4294967296 1009 1601 1310 0 (spComb 0 case7MRow_1310 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1311 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1311_bind : case7MRow_1311 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1311_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1311 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1311_ok : checkLimbsB 32 4294967296 1009 1601 1311 0 (spComb 0 case7MRow_1311 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1312 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1312_bind : case7MRow_1312 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1312_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1312 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1312_ok : checkLimbsB 32 4294967296 1009 1601 1312 0 (spComb 0 case7MRow_1312 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1313 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1313_bind : case7MRow_1313 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1313_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1313 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1313_ok : checkLimbsB 32 4294967296 1009 1601 1313 0 (spComb 0 case7MRow_1313 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1314 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1314_bind : case7MRow_1314 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1314_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1314 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1314_ok : checkLimbsB 32 4294967296 1009 1601 1314 0 (spComb 0 case7MRow_1314 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1315 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1315_bind : case7MRow_1315 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1315_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1315 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1315_ok : checkLimbsB 32 4294967296 1009 1601 1315 0 (spComb 0 case7MRow_1315 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1316 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1316_bind : case7MRow_1316 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1316_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1316 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1316_ok : checkLimbsB 32 4294967296 1009 1601 1316 0 (spComb 0 case7MRow_1316 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1317 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1317_bind : case7MRow_1317 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1317_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1317 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1317_ok : checkLimbsB 32 4294967296 1009 1601 1317 0 (spComb 0 case7MRow_1317 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1318 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1318_bind : case7MRow_1318 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1318_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1318 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1318_ok : checkLimbsB 32 4294967296 1009 1601 1318 0 (spComb 0 case7MRow_1318 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1319 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1319_bind : case7MRow_1319 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1319_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1319 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1319_ok : checkLimbsB 32 4294967296 1009 1601 1319 0 (spComb 0 case7MRow_1319 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1320 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1320_bind : case7MRow_1320 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1320_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1320 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1320_ok : checkLimbsB 32 4294967296 1009 1601 1320 0 (spComb 0 case7MRow_1320 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1321 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1321_bind : case7MRow_1321 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1321_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1321 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1321_ok : checkLimbsB 32 4294967296 1009 1601 1321 0 (spComb 0 case7MRow_1321 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1322 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1322_bind : case7MRow_1322 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1322_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1322 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1322_ok : checkLimbsB 32 4294967296 1009 1601 1322 0 (spComb 0 case7MRow_1322 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1323 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1323_bind : case7MRow_1323 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1323_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1323 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1323_ok : checkLimbsB 32 4294967296 1009 1601 1323 0 (spComb 0 case7MRow_1323 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1324 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1324_bind : case7MRow_1324 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1324_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1324 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1324_ok : checkLimbsB 32 4294967296 1009 1601 1324 0 (spComb 0 case7MRow_1324 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1325 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1325_bind : case7MRow_1325 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1325_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1325 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1325_ok : checkLimbsB 32 4294967296 1009 1601 1325 0 (spComb 0 case7MRow_1325 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_37 : List (List ℕ) := [
  case7MRow_1303, case7MRow_1304, case7MRow_1305, case7MRow_1306, case7MRow_1307, case7MRow_1308, case7MRow_1309, case7MRow_1310,
  case7MRow_1311, case7MRow_1312, case7MRow_1313, case7MRow_1314, case7MRow_1315, case7MRow_1316, case7MRow_1317, case7MRow_1318,
  case7MRow_1319, case7MRow_1320, case7MRow_1321, case7MRow_1322, case7MRow_1323, case7MRow_1324, case7MRow_1325
]
theorem case7MRows_37_len : case7MRows_37.length = 23 := by simp only [case7MRows_37, List.length_cons, List.length_nil]

theorem case7NBound_c37 (i : ℕ) (h1 : 1303 ≤ i) (h2 : i < 1326) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1314
    (Packed53.rangeSplit 1308
      (Packed53.rangeSplit 1305
        (Packed53.rangeSplit 1304
          (Packed53.rangeOne case7NBound_1303_ok)
          (Packed53.rangeOne case7NBound_1304_ok))
        (Packed53.rangeSplit 1306
          (Packed53.rangeOne case7NBound_1305_ok)
          (Packed53.rangeSplit 1307
            (Packed53.rangeOne case7NBound_1306_ok)
            (Packed53.rangeOne case7NBound_1307_ok))))
      (Packed53.rangeSplit 1311
        (Packed53.rangeSplit 1309
          (Packed53.rangeOne case7NBound_1308_ok)
          (Packed53.rangeSplit 1310
            (Packed53.rangeOne case7NBound_1309_ok)
            (Packed53.rangeOne case7NBound_1310_ok)))
        (Packed53.rangeSplit 1312
          (Packed53.rangeOne case7NBound_1311_ok)
          (Packed53.rangeSplit 1313
            (Packed53.rangeOne case7NBound_1312_ok)
            (Packed53.rangeOne case7NBound_1313_ok)))))
    (Packed53.rangeSplit 1320
      (Packed53.rangeSplit 1317
        (Packed53.rangeSplit 1315
          (Packed53.rangeOne case7NBound_1314_ok)
          (Packed53.rangeSplit 1316
            (Packed53.rangeOne case7NBound_1315_ok)
            (Packed53.rangeOne case7NBound_1316_ok)))
        (Packed53.rangeSplit 1318
          (Packed53.rangeOne case7NBound_1317_ok)
          (Packed53.rangeSplit 1319
            (Packed53.rangeOne case7NBound_1318_ok)
            (Packed53.rangeOne case7NBound_1319_ok))))
      (Packed53.rangeSplit 1323
        (Packed53.rangeSplit 1321
          (Packed53.rangeOne case7NBound_1320_ok)
          (Packed53.rangeSplit 1322
            (Packed53.rangeOne case7NBound_1321_ok)
            (Packed53.rangeOne case7NBound_1322_ok)))
        (Packed53.rangeSplit 1324
          (Packed53.rangeOne case7NBound_1323_ok)
          (Packed53.rangeSplit 1325
            (Packed53.rangeOne case7NBound_1324_ok)
            (Packed53.rangeOne case7NBound_1325_ok))))))

theorem case7MRow_bind_c37 (i : ℕ) (h1 : 1303 ≤ i) (h2 : i < 1326) :
    case7MRows_37.getD (i - 1303) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1314
    (Packed53.rangeSplit 1308
      (Packed53.rangeSplit 1305
        (Packed53.rangeSplit 1304
          (Packed53.rangeOne case7MRow_1303_bind)
          (Packed53.rangeOne case7MRow_1304_bind))
        (Packed53.rangeSplit 1306
          (Packed53.rangeOne case7MRow_1305_bind)
          (Packed53.rangeSplit 1307
            (Packed53.rangeOne case7MRow_1306_bind)
            (Packed53.rangeOne case7MRow_1307_bind))))
      (Packed53.rangeSplit 1311
        (Packed53.rangeSplit 1309
          (Packed53.rangeOne case7MRow_1308_bind)
          (Packed53.rangeSplit 1310
            (Packed53.rangeOne case7MRow_1309_bind)
            (Packed53.rangeOne case7MRow_1310_bind)))
        (Packed53.rangeSplit 1312
          (Packed53.rangeOne case7MRow_1311_bind)
          (Packed53.rangeSplit 1313
            (Packed53.rangeOne case7MRow_1312_bind)
            (Packed53.rangeOne case7MRow_1313_bind)))))
    (Packed53.rangeSplit 1320
      (Packed53.rangeSplit 1317
        (Packed53.rangeSplit 1315
          (Packed53.rangeOne case7MRow_1314_bind)
          (Packed53.rangeSplit 1316
            (Packed53.rangeOne case7MRow_1315_bind)
            (Packed53.rangeOne case7MRow_1316_bind)))
        (Packed53.rangeSplit 1318
          (Packed53.rangeOne case7MRow_1317_bind)
          (Packed53.rangeSplit 1319
            (Packed53.rangeOne case7MRow_1318_bind)
            (Packed53.rangeOne case7MRow_1319_bind))))
      (Packed53.rangeSplit 1323
        (Packed53.rangeSplit 1321
          (Packed53.rangeOne case7MRow_1320_bind)
          (Packed53.rangeSplit 1322
            (Packed53.rangeOne case7MRow_1321_bind)
            (Packed53.rangeOne case7MRow_1322_bind)))
        (Packed53.rangeSplit 1324
          (Packed53.rangeOne case7MRow_1323_bind)
          (Packed53.rangeSplit 1325
            (Packed53.rangeOne case7MRow_1324_bind)
            (Packed53.rangeOne case7MRow_1325_bind))))))

theorem case7Row_ok_c37 (i : ℕ) (h1 : 1303 ≤ i) (h2 : i < 1326) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_37.getD (i - 1303) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1314
    (Packed53.rangeSplit 1308
      (Packed53.rangeSplit 1305
        (Packed53.rangeSplit 1304
          (Packed53.rangeOne case7Row_1303_ok)
          (Packed53.rangeOne case7Row_1304_ok))
        (Packed53.rangeSplit 1306
          (Packed53.rangeOne case7Row_1305_ok)
          (Packed53.rangeSplit 1307
            (Packed53.rangeOne case7Row_1306_ok)
            (Packed53.rangeOne case7Row_1307_ok))))
      (Packed53.rangeSplit 1311
        (Packed53.rangeSplit 1309
          (Packed53.rangeOne case7Row_1308_ok)
          (Packed53.rangeSplit 1310
            (Packed53.rangeOne case7Row_1309_ok)
            (Packed53.rangeOne case7Row_1310_ok)))
        (Packed53.rangeSplit 1312
          (Packed53.rangeOne case7Row_1311_ok)
          (Packed53.rangeSplit 1313
            (Packed53.rangeOne case7Row_1312_ok)
            (Packed53.rangeOne case7Row_1313_ok)))))
    (Packed53.rangeSplit 1320
      (Packed53.rangeSplit 1317
        (Packed53.rangeSplit 1315
          (Packed53.rangeOne case7Row_1314_ok)
          (Packed53.rangeSplit 1316
            (Packed53.rangeOne case7Row_1315_ok)
            (Packed53.rangeOne case7Row_1316_ok)))
        (Packed53.rangeSplit 1318
          (Packed53.rangeOne case7Row_1317_ok)
          (Packed53.rangeSplit 1319
            (Packed53.rangeOne case7Row_1318_ok)
            (Packed53.rangeOne case7Row_1319_ok))))
      (Packed53.rangeSplit 1323
        (Packed53.rangeSplit 1321
          (Packed53.rangeOne case7Row_1320_ok)
          (Packed53.rangeSplit 1322
            (Packed53.rangeOne case7Row_1321_ok)
            (Packed53.rangeOne case7Row_1322_ok)))
        (Packed53.rangeSplit 1324
          (Packed53.rangeOne case7Row_1323_ok)
          (Packed53.rangeSplit 1325
            (Packed53.rangeOne case7Row_1324_ok)
            (Packed53.rangeOne case7Row_1325_ok))))))

end Conjectures.Erdos.P931
