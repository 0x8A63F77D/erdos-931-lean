module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case8.FiveThreeCase8NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case8MRow_1274 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1274_bind : case8MRow_1274 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1274_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1274 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1274_ok : checkLimbsB 32 4294967296 1009 1286 1274 0 (spComb 0 case8MRow_1274 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1275 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1275_bind : case8MRow_1275 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1275_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1275 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1275_ok : checkLimbsB 32 4294967296 1009 1286 1275 0 (spComb 0 case8MRow_1275 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1276 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1276_bind : case8MRow_1276 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1276_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1276 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1276_ok : checkLimbsB 32 4294967296 1009 1286 1276 0 (spComb 0 case8MRow_1276 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1277 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1277_bind : case8MRow_1277 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1277_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1277 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1277_ok : checkLimbsB 32 4294967296 1009 1286 1277 0 (spComb 0 case8MRow_1277 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1278 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1278_bind : case8MRow_1278 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1278_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1278 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1278_ok : checkLimbsB 32 4294967296 1009 1286 1278 0 (spComb 0 case8MRow_1278 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1279 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1279_bind : case8MRow_1279 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1279_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1279 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1279_ok : checkLimbsB 32 4294967296 1009 1286 1279 0 (spComb 0 case8MRow_1279 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1280 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1280_bind : case8MRow_1280 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1280_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1280 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1280_ok : checkLimbsB 32 4294967296 1009 1286 1280 0 (spComb 0 case8MRow_1280 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1281 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1281_bind : case8MRow_1281 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1281_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1281 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1281_ok : checkLimbsB 32 4294967296 1009 1286 1281 0 (spComb 0 case8MRow_1281 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1282 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1282_bind : case8MRow_1282 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1282_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1282 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1282_ok : checkLimbsB 32 4294967296 1009 1286 1282 0 (spComb 0 case8MRow_1282 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1283 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1283_bind : case8MRow_1283 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1283_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1283 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1283_ok : checkLimbsB 32 4294967296 1009 1286 1283 0 (spComb 0 case8MRow_1283 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1284 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1284_bind : case8MRow_1284 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1284_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1284 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1284_ok : checkLimbsB 32 4294967296 1009 1286 1284 0 (spComb 0 case8MRow_1284 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRow_1285 : List ℕ := case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case8MRow_1285_bind : case8MRow_1285 = case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD 1285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case8NBound_1285_ok : checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD 1285 0) = true := Packed53.bound_at case8InverseBounds case8NPacked_length (by decide)
theorem case8Row_1285_ok : checkLimbsB 32 4294967296 1009 1286 1285 0 (spComb 0 case8MRow_1285 case8NPacked) = true := case8Product (by decide +kernel)

def case8MRows_27 : List (List ℕ) := [
  case8MRow_1274, case8MRow_1275, case8MRow_1276, case8MRow_1277, case8MRow_1278, case8MRow_1279, case8MRow_1280, case8MRow_1281,
  case8MRow_1282, case8MRow_1283, case8MRow_1284, case8MRow_1285
]
theorem case8MRows_27_len : case8MRows_27.length = 12 := by simp only [case8MRows_27, List.length_cons, List.length_nil]

theorem case8NBound_c27 (i : ℕ) (h1 : 1274 ≤ i) (h2 : i < 1286) :
    checkLimbBoundB 32 4294967296 1009 1286 (case8NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1280
    (Packed53.rangeSplit 1277
      (Packed53.rangeSplit 1275
        (Packed53.rangeOne case8NBound_1274_ok)
        (Packed53.rangeSplit 1276
          (Packed53.rangeOne case8NBound_1275_ok)
          (Packed53.rangeOne case8NBound_1276_ok)))
      (Packed53.rangeSplit 1278
        (Packed53.rangeOne case8NBound_1277_ok)
        (Packed53.rangeSplit 1279
          (Packed53.rangeOne case8NBound_1278_ok)
          (Packed53.rangeOne case8NBound_1279_ok))))
    (Packed53.rangeSplit 1283
      (Packed53.rangeSplit 1281
        (Packed53.rangeOne case8NBound_1280_ok)
        (Packed53.rangeSplit 1282
          (Packed53.rangeOne case8NBound_1281_ok)
          (Packed53.rangeOne case8NBound_1282_ok)))
      (Packed53.rangeSplit 1284
        (Packed53.rangeOne case8NBound_1283_ok)
        (Packed53.rangeSplit 1285
          (Packed53.rangeOne case8NBound_1284_ok)
          (Packed53.rangeOne case8NBound_1285_ok)))))

theorem case8MRow_bind_c27 (i : ℕ) (h1 : 1274 ≤ i) (h2 : i < 1286) :
    case8MRows_27.getD (i - 1274) [] =
      case8PivLow.map (entryMod53 1009 20 6 (case8Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1280
    (Packed53.rangeSplit 1277
      (Packed53.rangeSplit 1275
        (Packed53.rangeOne case8MRow_1274_bind)
        (Packed53.rangeSplit 1276
          (Packed53.rangeOne case8MRow_1275_bind)
          (Packed53.rangeOne case8MRow_1276_bind)))
      (Packed53.rangeSplit 1278
        (Packed53.rangeOne case8MRow_1277_bind)
        (Packed53.rangeSplit 1279
          (Packed53.rangeOne case8MRow_1278_bind)
          (Packed53.rangeOne case8MRow_1279_bind))))
    (Packed53.rangeSplit 1283
      (Packed53.rangeSplit 1281
        (Packed53.rangeOne case8MRow_1280_bind)
        (Packed53.rangeSplit 1282
          (Packed53.rangeOne case8MRow_1281_bind)
          (Packed53.rangeOne case8MRow_1282_bind)))
      (Packed53.rangeSplit 1284
        (Packed53.rangeOne case8MRow_1283_bind)
        (Packed53.rangeSplit 1285
          (Packed53.rangeOne case8MRow_1284_bind)
          (Packed53.rangeOne case8MRow_1285_bind)))))

theorem case8Row_ok_c27 (i : ℕ) (h1 : 1274 ≤ i) (h2 : i < 1286) :
    checkLimbsB 32 4294967296 1009 1286 i 0 (spComb 0 (case8MRows_27.getD (i - 1274) []) case8NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1280
    (Packed53.rangeSplit 1277
      (Packed53.rangeSplit 1275
        (Packed53.rangeOne case8Row_1274_ok)
        (Packed53.rangeSplit 1276
          (Packed53.rangeOne case8Row_1275_ok)
          (Packed53.rangeOne case8Row_1276_ok)))
      (Packed53.rangeSplit 1278
        (Packed53.rangeOne case8Row_1277_ok)
        (Packed53.rangeSplit 1279
          (Packed53.rangeOne case8Row_1278_ok)
          (Packed53.rangeOne case8Row_1279_ok))))
    (Packed53.rangeSplit 1283
      (Packed53.rangeSplit 1281
        (Packed53.rangeOne case8Row_1280_ok)
        (Packed53.rangeSplit 1282
          (Packed53.rangeOne case8Row_1281_ok)
          (Packed53.rangeOne case8Row_1282_ok)))
      (Packed53.rangeSplit 1284
        (Packed53.rangeOne case8Row_1283_ok)
        (Packed53.rangeSplit 1285
          (Packed53.rangeOne case8Row_1284_ok)
          (Packed53.rangeOne case8Row_1285_ok)))))

end Conjectures.Erdos.P931
