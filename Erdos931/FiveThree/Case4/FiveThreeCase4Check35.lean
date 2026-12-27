module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case4MRow_1249 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1249 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1249_bind : case4MRow_1249 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1249 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1249_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1249 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1249_ok : checkLimbsB 32 4294967296 1009 1664 1249 0 (spComb 0 case4MRow_1249 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1250 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1250 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1250_bind : case4MRow_1250 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1250 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1250_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1250 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1250_ok : checkLimbsB 32 4294967296 1009 1664 1250 0 (spComb 0 case4MRow_1250 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1251 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1251 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1251_bind : case4MRow_1251 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1251 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1251_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1251 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1251_ok : checkLimbsB 32 4294967296 1009 1664 1251 0 (spComb 0 case4MRow_1251 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1252 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1252 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1252_bind : case4MRow_1252 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1252 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1252_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1252 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1252_ok : checkLimbsB 32 4294967296 1009 1664 1252 0 (spComb 0 case4MRow_1252 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1253 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1253 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1253_bind : case4MRow_1253 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1253 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1253_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1253 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1253_ok : checkLimbsB 32 4294967296 1009 1664 1253 0 (spComb 0 case4MRow_1253 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1254 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1254 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1254_bind : case4MRow_1254 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1254 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1254_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1254 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1254_ok : checkLimbsB 32 4294967296 1009 1664 1254 0 (spComb 0 case4MRow_1254 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1255 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1255 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1255_bind : case4MRow_1255 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1255 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1255_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1255 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1255_ok : checkLimbsB 32 4294967296 1009 1664 1255 0 (spComb 0 case4MRow_1255 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1256 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1256 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1256_bind : case4MRow_1256 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1256 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1256_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1256 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1256_ok : checkLimbsB 32 4294967296 1009 1664 1256 0 (spComb 0 case4MRow_1256 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1257 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1257 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1257_bind : case4MRow_1257 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1257 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1257_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1257 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1257_ok : checkLimbsB 32 4294967296 1009 1664 1257 0 (spComb 0 case4MRow_1257 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1258 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1258 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1258_bind : case4MRow_1258 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1258 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1258_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1258 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1258_ok : checkLimbsB 32 4294967296 1009 1664 1258 0 (spComb 0 case4MRow_1258 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1259 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1259 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1259_bind : case4MRow_1259 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1259 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1259_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1259 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1259_ok : checkLimbsB 32 4294967296 1009 1664 1259 0 (spComb 0 case4MRow_1259 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1260 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1260 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1260_bind : case4MRow_1260 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1260 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1260_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1260 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1260_ok : checkLimbsB 32 4294967296 1009 1664 1260 0 (spComb 0 case4MRow_1260 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1261 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1261 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1261_bind : case4MRow_1261 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1261 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1261_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1261 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1261_ok : checkLimbsB 32 4294967296 1009 1664 1261 0 (spComb 0 case4MRow_1261 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1262 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1262 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1262_bind : case4MRow_1262 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1262 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1262_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1262 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1262_ok : checkLimbsB 32 4294967296 1009 1664 1262 0 (spComb 0 case4MRow_1262 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1263 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1263 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1263_bind : case4MRow_1263 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1263 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1263_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1263 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1263_ok : checkLimbsB 32 4294967296 1009 1664 1263 0 (spComb 0 case4MRow_1263 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1264 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1264 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1264_bind : case4MRow_1264 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1264 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1264_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1264 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1264_ok : checkLimbsB 32 4294967296 1009 1664 1264 0 (spComb 0 case4MRow_1264 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1265 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1265 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1265_bind : case4MRow_1265 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1265 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1265_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1265 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1265_ok : checkLimbsB 32 4294967296 1009 1664 1265 0 (spComb 0 case4MRow_1265 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1266 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1266 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1266_bind : case4MRow_1266 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1266 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1266_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1266 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1266_ok : checkLimbsB 32 4294967296 1009 1664 1266 0 (spComb 0 case4MRow_1266 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1267 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1267 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1267_bind : case4MRow_1267 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1267 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1267_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1267 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1267_ok : checkLimbsB 32 4294967296 1009 1664 1267 0 (spComb 0 case4MRow_1267 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1268 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1268 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1268_bind : case4MRow_1268 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1268 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1268_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1268 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1268_ok : checkLimbsB 32 4294967296 1009 1664 1268 0 (spComb 0 case4MRow_1268 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1269 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1269 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1269_bind : case4MRow_1269 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1269 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1269_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1269 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1269_ok : checkLimbsB 32 4294967296 1009 1664 1269 0 (spComb 0 case4MRow_1269 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1270 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1270_bind : case4MRow_1270 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1270_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1270 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1270_ok : checkLimbsB 32 4294967296 1009 1664 1270 0 (spComb 0 case4MRow_1270 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRow_1271 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_1271_bind : case4MRow_1271 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 1271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_1271_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 1271 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_1271_ok : checkLimbsB 32 4294967296 1009 1664 1271 0 (spComb 0 case4MRow_1271 case4NPacked) = true := case4Product (by decide +kernel)

def case4MRows_35 : List (List ℕ) := [
  case4MRow_1249, case4MRow_1250, case4MRow_1251, case4MRow_1252, case4MRow_1253, case4MRow_1254, case4MRow_1255, case4MRow_1256,
  case4MRow_1257, case4MRow_1258, case4MRow_1259, case4MRow_1260, case4MRow_1261, case4MRow_1262, case4MRow_1263, case4MRow_1264,
  case4MRow_1265, case4MRow_1266, case4MRow_1267, case4MRow_1268, case4MRow_1269, case4MRow_1270, case4MRow_1271
]
theorem case4MRows_35_len : case4MRows_35.length = 23 := by simp only [case4MRows_35, List.length_cons, List.length_nil]

theorem case4NBound_c35 (i : ℕ) (h1 : 1249 ≤ i) (h2 : i < 1272) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1260
    (Packed53.rangeSplit 1254
      (Packed53.rangeSplit 1251
        (Packed53.rangeSplit 1250
          (Packed53.rangeOne case4NBound_1249_ok)
          (Packed53.rangeOne case4NBound_1250_ok))
        (Packed53.rangeSplit 1252
          (Packed53.rangeOne case4NBound_1251_ok)
          (Packed53.rangeSplit 1253
            (Packed53.rangeOne case4NBound_1252_ok)
            (Packed53.rangeOne case4NBound_1253_ok))))
      (Packed53.rangeSplit 1257
        (Packed53.rangeSplit 1255
          (Packed53.rangeOne case4NBound_1254_ok)
          (Packed53.rangeSplit 1256
            (Packed53.rangeOne case4NBound_1255_ok)
            (Packed53.rangeOne case4NBound_1256_ok)))
        (Packed53.rangeSplit 1258
          (Packed53.rangeOne case4NBound_1257_ok)
          (Packed53.rangeSplit 1259
            (Packed53.rangeOne case4NBound_1258_ok)
            (Packed53.rangeOne case4NBound_1259_ok)))))
    (Packed53.rangeSplit 1266
      (Packed53.rangeSplit 1263
        (Packed53.rangeSplit 1261
          (Packed53.rangeOne case4NBound_1260_ok)
          (Packed53.rangeSplit 1262
            (Packed53.rangeOne case4NBound_1261_ok)
            (Packed53.rangeOne case4NBound_1262_ok)))
        (Packed53.rangeSplit 1264
          (Packed53.rangeOne case4NBound_1263_ok)
          (Packed53.rangeSplit 1265
            (Packed53.rangeOne case4NBound_1264_ok)
            (Packed53.rangeOne case4NBound_1265_ok))))
      (Packed53.rangeSplit 1269
        (Packed53.rangeSplit 1267
          (Packed53.rangeOne case4NBound_1266_ok)
          (Packed53.rangeSplit 1268
            (Packed53.rangeOne case4NBound_1267_ok)
            (Packed53.rangeOne case4NBound_1268_ok)))
        (Packed53.rangeSplit 1270
          (Packed53.rangeOne case4NBound_1269_ok)
          (Packed53.rangeSplit 1271
            (Packed53.rangeOne case4NBound_1270_ok)
            (Packed53.rangeOne case4NBound_1271_ok))))))

theorem case4MRow_bind_c35 (i : ℕ) (h1 : 1249 ≤ i) (h2 : i < 1272) :
    case4MRows_35.getD (i - 1249) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1260
    (Packed53.rangeSplit 1254
      (Packed53.rangeSplit 1251
        (Packed53.rangeSplit 1250
          (Packed53.rangeOne case4MRow_1249_bind)
          (Packed53.rangeOne case4MRow_1250_bind))
        (Packed53.rangeSplit 1252
          (Packed53.rangeOne case4MRow_1251_bind)
          (Packed53.rangeSplit 1253
            (Packed53.rangeOne case4MRow_1252_bind)
            (Packed53.rangeOne case4MRow_1253_bind))))
      (Packed53.rangeSplit 1257
        (Packed53.rangeSplit 1255
          (Packed53.rangeOne case4MRow_1254_bind)
          (Packed53.rangeSplit 1256
            (Packed53.rangeOne case4MRow_1255_bind)
            (Packed53.rangeOne case4MRow_1256_bind)))
        (Packed53.rangeSplit 1258
          (Packed53.rangeOne case4MRow_1257_bind)
          (Packed53.rangeSplit 1259
            (Packed53.rangeOne case4MRow_1258_bind)
            (Packed53.rangeOne case4MRow_1259_bind)))))
    (Packed53.rangeSplit 1266
      (Packed53.rangeSplit 1263
        (Packed53.rangeSplit 1261
          (Packed53.rangeOne case4MRow_1260_bind)
          (Packed53.rangeSplit 1262
            (Packed53.rangeOne case4MRow_1261_bind)
            (Packed53.rangeOne case4MRow_1262_bind)))
        (Packed53.rangeSplit 1264
          (Packed53.rangeOne case4MRow_1263_bind)
          (Packed53.rangeSplit 1265
            (Packed53.rangeOne case4MRow_1264_bind)
            (Packed53.rangeOne case4MRow_1265_bind))))
      (Packed53.rangeSplit 1269
        (Packed53.rangeSplit 1267
          (Packed53.rangeOne case4MRow_1266_bind)
          (Packed53.rangeSplit 1268
            (Packed53.rangeOne case4MRow_1267_bind)
            (Packed53.rangeOne case4MRow_1268_bind)))
        (Packed53.rangeSplit 1270
          (Packed53.rangeOne case4MRow_1269_bind)
          (Packed53.rangeSplit 1271
            (Packed53.rangeOne case4MRow_1270_bind)
            (Packed53.rangeOne case4MRow_1271_bind))))))

theorem case4Row_ok_c35 (i : ℕ) (h1 : 1249 ≤ i) (h2 : i < 1272) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_35.getD (i - 1249) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1260
    (Packed53.rangeSplit 1254
      (Packed53.rangeSplit 1251
        (Packed53.rangeSplit 1250
          (Packed53.rangeOne case4Row_1249_ok)
          (Packed53.rangeOne case4Row_1250_ok))
        (Packed53.rangeSplit 1252
          (Packed53.rangeOne case4Row_1251_ok)
          (Packed53.rangeSplit 1253
            (Packed53.rangeOne case4Row_1252_ok)
            (Packed53.rangeOne case4Row_1253_ok))))
      (Packed53.rangeSplit 1257
        (Packed53.rangeSplit 1255
          (Packed53.rangeOne case4Row_1254_ok)
          (Packed53.rangeSplit 1256
            (Packed53.rangeOne case4Row_1255_ok)
            (Packed53.rangeOne case4Row_1256_ok)))
        (Packed53.rangeSplit 1258
          (Packed53.rangeOne case4Row_1257_ok)
          (Packed53.rangeSplit 1259
            (Packed53.rangeOne case4Row_1258_ok)
            (Packed53.rangeOne case4Row_1259_ok)))))
    (Packed53.rangeSplit 1266
      (Packed53.rangeSplit 1263
        (Packed53.rangeSplit 1261
          (Packed53.rangeOne case4Row_1260_ok)
          (Packed53.rangeSplit 1262
            (Packed53.rangeOne case4Row_1261_ok)
            (Packed53.rangeOne case4Row_1262_ok)))
        (Packed53.rangeSplit 1264
          (Packed53.rangeOne case4Row_1263_ok)
          (Packed53.rangeSplit 1265
            (Packed53.rangeOne case4Row_1264_ok)
            (Packed53.rangeOne case4Row_1265_ok))))
      (Packed53.rangeSplit 1269
        (Packed53.rangeSplit 1267
          (Packed53.rangeOne case4Row_1266_ok)
          (Packed53.rangeSplit 1268
            (Packed53.rangeOne case4Row_1267_ok)
            (Packed53.rangeOne case4Row_1268_ok)))
        (Packed53.rangeSplit 1270
          (Packed53.rangeOne case4Row_1269_ok)
          (Packed53.rangeSplit 1271
            (Packed53.rangeOne case4Row_1270_ok)
            (Packed53.rangeOne case4Row_1271_ok))))))

end Conjectures.Erdos.P931
