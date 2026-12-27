module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_1283 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1283_bind : case6MRow_1283 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1283_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1283 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1283_ok : checkLimbsB 32 4294967296 1009 1601 1283 0 (spComb 0 case6MRow_1283 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1284 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1284_bind : case6MRow_1284 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1284_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1284 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1284_ok : checkLimbsB 32 4294967296 1009 1601 1284 0 (spComb 0 case6MRow_1284 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1285 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1285_bind : case6MRow_1285 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1285_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1285 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1285_ok : checkLimbsB 32 4294967296 1009 1601 1285 0 (spComb 0 case6MRow_1285 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1286 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1286_bind : case6MRow_1286 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1286_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1286 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1286_ok : checkLimbsB 32 4294967296 1009 1601 1286 0 (spComb 0 case6MRow_1286 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1287 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1287_bind : case6MRow_1287 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1287_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1287 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1287_ok : checkLimbsB 32 4294967296 1009 1601 1287 0 (spComb 0 case6MRow_1287 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1288 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1288_bind : case6MRow_1288 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1288_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1288 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1288_ok : checkLimbsB 32 4294967296 1009 1601 1288 0 (spComb 0 case6MRow_1288 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1289 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1289_bind : case6MRow_1289 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1289_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1289 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1289_ok : checkLimbsB 32 4294967296 1009 1601 1289 0 (spComb 0 case6MRow_1289 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1290 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1290_bind : case6MRow_1290 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1290_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1290 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1290_ok : checkLimbsB 32 4294967296 1009 1601 1290 0 (spComb 0 case6MRow_1290 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1291 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1291_bind : case6MRow_1291 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1291_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1291 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1291_ok : checkLimbsB 32 4294967296 1009 1601 1291 0 (spComb 0 case6MRow_1291 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1292 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1292_bind : case6MRow_1292 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1292_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1292 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1292_ok : checkLimbsB 32 4294967296 1009 1601 1292 0 (spComb 0 case6MRow_1292 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1293 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1293_bind : case6MRow_1293 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1293_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1293 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1293_ok : checkLimbsB 32 4294967296 1009 1601 1293 0 (spComb 0 case6MRow_1293 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1294 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1294_bind : case6MRow_1294 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1294_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1294 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1294_ok : checkLimbsB 32 4294967296 1009 1601 1294 0 (spComb 0 case6MRow_1294 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1295 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1295_bind : case6MRow_1295 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1295_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1295 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1295_ok : checkLimbsB 32 4294967296 1009 1601 1295 0 (spComb 0 case6MRow_1295 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1296 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1296_bind : case6MRow_1296 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1296_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1296 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1296_ok : checkLimbsB 32 4294967296 1009 1601 1296 0 (spComb 0 case6MRow_1296 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1297 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1297_bind : case6MRow_1297 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1297_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1297 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1297_ok : checkLimbsB 32 4294967296 1009 1601 1297 0 (spComb 0 case6MRow_1297 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1298 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1298_bind : case6MRow_1298 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1298_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1298 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1298_ok : checkLimbsB 32 4294967296 1009 1601 1298 0 (spComb 0 case6MRow_1298 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1299 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1299_bind : case6MRow_1299 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1299_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1299 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1299_ok : checkLimbsB 32 4294967296 1009 1601 1299 0 (spComb 0 case6MRow_1299 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1300 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1300_bind : case6MRow_1300 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1300_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1300 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1300_ok : checkLimbsB 32 4294967296 1009 1601 1300 0 (spComb 0 case6MRow_1300 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1301 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1301_bind : case6MRow_1301 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1301_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1301 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1301_ok : checkLimbsB 32 4294967296 1009 1601 1301 0 (spComb 0 case6MRow_1301 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1302 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1302_bind : case6MRow_1302 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1302_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1302 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1302_ok : checkLimbsB 32 4294967296 1009 1601 1302 0 (spComb 0 case6MRow_1302 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1303 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1303_bind : case6MRow_1303 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1303_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1303 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1303_ok : checkLimbsB 32 4294967296 1009 1601 1303 0 (spComb 0 case6MRow_1303 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1304 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1304_bind : case6MRow_1304 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1304_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1304 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1304_ok : checkLimbsB 32 4294967296 1009 1601 1304 0 (spComb 0 case6MRow_1304 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1305 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1305_bind : case6MRow_1305 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1305_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1305 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1305_ok : checkLimbsB 32 4294967296 1009 1601 1305 0 (spComb 0 case6MRow_1305 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_36 : List (List ℕ) := [
  case6MRow_1283, case6MRow_1284, case6MRow_1285, case6MRow_1286, case6MRow_1287, case6MRow_1288, case6MRow_1289, case6MRow_1290,
  case6MRow_1291, case6MRow_1292, case6MRow_1293, case6MRow_1294, case6MRow_1295, case6MRow_1296, case6MRow_1297, case6MRow_1298,
  case6MRow_1299, case6MRow_1300, case6MRow_1301, case6MRow_1302, case6MRow_1303, case6MRow_1304, case6MRow_1305
]
theorem case6MRows_36_len : case6MRows_36.length = 23 := by simp only [case6MRows_36, List.length_cons, List.length_nil]

theorem case6NBound_c36 (i : ℕ) (h1 : 1283 ≤ i) (h2 : i < 1306) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1294
    (Packed53.rangeSplit 1288
      (Packed53.rangeSplit 1285
        (Packed53.rangeSplit 1284
          (Packed53.rangeOne case6NBound_1283_ok)
          (Packed53.rangeOne case6NBound_1284_ok))
        (Packed53.rangeSplit 1286
          (Packed53.rangeOne case6NBound_1285_ok)
          (Packed53.rangeSplit 1287
            (Packed53.rangeOne case6NBound_1286_ok)
            (Packed53.rangeOne case6NBound_1287_ok))))
      (Packed53.rangeSplit 1291
        (Packed53.rangeSplit 1289
          (Packed53.rangeOne case6NBound_1288_ok)
          (Packed53.rangeSplit 1290
            (Packed53.rangeOne case6NBound_1289_ok)
            (Packed53.rangeOne case6NBound_1290_ok)))
        (Packed53.rangeSplit 1292
          (Packed53.rangeOne case6NBound_1291_ok)
          (Packed53.rangeSplit 1293
            (Packed53.rangeOne case6NBound_1292_ok)
            (Packed53.rangeOne case6NBound_1293_ok)))))
    (Packed53.rangeSplit 1300
      (Packed53.rangeSplit 1297
        (Packed53.rangeSplit 1295
          (Packed53.rangeOne case6NBound_1294_ok)
          (Packed53.rangeSplit 1296
            (Packed53.rangeOne case6NBound_1295_ok)
            (Packed53.rangeOne case6NBound_1296_ok)))
        (Packed53.rangeSplit 1298
          (Packed53.rangeOne case6NBound_1297_ok)
          (Packed53.rangeSplit 1299
            (Packed53.rangeOne case6NBound_1298_ok)
            (Packed53.rangeOne case6NBound_1299_ok))))
      (Packed53.rangeSplit 1303
        (Packed53.rangeSplit 1301
          (Packed53.rangeOne case6NBound_1300_ok)
          (Packed53.rangeSplit 1302
            (Packed53.rangeOne case6NBound_1301_ok)
            (Packed53.rangeOne case6NBound_1302_ok)))
        (Packed53.rangeSplit 1304
          (Packed53.rangeOne case6NBound_1303_ok)
          (Packed53.rangeSplit 1305
            (Packed53.rangeOne case6NBound_1304_ok)
            (Packed53.rangeOne case6NBound_1305_ok))))))

theorem case6MRow_bind_c36 (i : ℕ) (h1 : 1283 ≤ i) (h2 : i < 1306) :
    case6MRows_36.getD (i - 1283) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1294
    (Packed53.rangeSplit 1288
      (Packed53.rangeSplit 1285
        (Packed53.rangeSplit 1284
          (Packed53.rangeOne case6MRow_1283_bind)
          (Packed53.rangeOne case6MRow_1284_bind))
        (Packed53.rangeSplit 1286
          (Packed53.rangeOne case6MRow_1285_bind)
          (Packed53.rangeSplit 1287
            (Packed53.rangeOne case6MRow_1286_bind)
            (Packed53.rangeOne case6MRow_1287_bind))))
      (Packed53.rangeSplit 1291
        (Packed53.rangeSplit 1289
          (Packed53.rangeOne case6MRow_1288_bind)
          (Packed53.rangeSplit 1290
            (Packed53.rangeOne case6MRow_1289_bind)
            (Packed53.rangeOne case6MRow_1290_bind)))
        (Packed53.rangeSplit 1292
          (Packed53.rangeOne case6MRow_1291_bind)
          (Packed53.rangeSplit 1293
            (Packed53.rangeOne case6MRow_1292_bind)
            (Packed53.rangeOne case6MRow_1293_bind)))))
    (Packed53.rangeSplit 1300
      (Packed53.rangeSplit 1297
        (Packed53.rangeSplit 1295
          (Packed53.rangeOne case6MRow_1294_bind)
          (Packed53.rangeSplit 1296
            (Packed53.rangeOne case6MRow_1295_bind)
            (Packed53.rangeOne case6MRow_1296_bind)))
        (Packed53.rangeSplit 1298
          (Packed53.rangeOne case6MRow_1297_bind)
          (Packed53.rangeSplit 1299
            (Packed53.rangeOne case6MRow_1298_bind)
            (Packed53.rangeOne case6MRow_1299_bind))))
      (Packed53.rangeSplit 1303
        (Packed53.rangeSplit 1301
          (Packed53.rangeOne case6MRow_1300_bind)
          (Packed53.rangeSplit 1302
            (Packed53.rangeOne case6MRow_1301_bind)
            (Packed53.rangeOne case6MRow_1302_bind)))
        (Packed53.rangeSplit 1304
          (Packed53.rangeOne case6MRow_1303_bind)
          (Packed53.rangeSplit 1305
            (Packed53.rangeOne case6MRow_1304_bind)
            (Packed53.rangeOne case6MRow_1305_bind))))))

theorem case6Row_ok_c36 (i : ℕ) (h1 : 1283 ≤ i) (h2 : i < 1306) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_36.getD (i - 1283) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1294
    (Packed53.rangeSplit 1288
      (Packed53.rangeSplit 1285
        (Packed53.rangeSplit 1284
          (Packed53.rangeOne case6Row_1283_ok)
          (Packed53.rangeOne case6Row_1284_ok))
        (Packed53.rangeSplit 1286
          (Packed53.rangeOne case6Row_1285_ok)
          (Packed53.rangeSplit 1287
            (Packed53.rangeOne case6Row_1286_ok)
            (Packed53.rangeOne case6Row_1287_ok))))
      (Packed53.rangeSplit 1291
        (Packed53.rangeSplit 1289
          (Packed53.rangeOne case6Row_1288_ok)
          (Packed53.rangeSplit 1290
            (Packed53.rangeOne case6Row_1289_ok)
            (Packed53.rangeOne case6Row_1290_ok)))
        (Packed53.rangeSplit 1292
          (Packed53.rangeOne case6Row_1291_ok)
          (Packed53.rangeSplit 1293
            (Packed53.rangeOne case6Row_1292_ok)
            (Packed53.rangeOne case6Row_1293_ok)))))
    (Packed53.rangeSplit 1300
      (Packed53.rangeSplit 1297
        (Packed53.rangeSplit 1295
          (Packed53.rangeOne case6Row_1294_ok)
          (Packed53.rangeSplit 1296
            (Packed53.rangeOne case6Row_1295_ok)
            (Packed53.rangeOne case6Row_1296_ok)))
        (Packed53.rangeSplit 1298
          (Packed53.rangeOne case6Row_1297_ok)
          (Packed53.rangeSplit 1299
            (Packed53.rangeOne case6Row_1298_ok)
            (Packed53.rangeOne case6Row_1299_ok))))
      (Packed53.rangeSplit 1303
        (Packed53.rangeSplit 1301
          (Packed53.rangeOne case6Row_1300_ok)
          (Packed53.rangeSplit 1302
            (Packed53.rangeOne case6Row_1301_ok)
            (Packed53.rangeOne case6Row_1302_ok)))
        (Packed53.rangeSplit 1304
          (Packed53.rangeOne case6Row_1303_ok)
          (Packed53.rangeSplit 1305
            (Packed53.rangeOne case6Row_1304_ok)
            (Packed53.rangeOne case6Row_1305_ok))))))

end Conjectures.Erdos.P931
