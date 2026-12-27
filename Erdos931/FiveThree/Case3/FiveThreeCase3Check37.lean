module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_1232 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1232 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1232_bind : case3MRow_1232 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1232 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1232_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1232 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1232_ok : checkLimbsB 32 4294967296 1009 1649 1232 0 (spComb 0 case3MRow_1232 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1233 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1233 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1233_bind : case3MRow_1233 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1233 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1233_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1233 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1233_ok : checkLimbsB 32 4294967296 1009 1649 1233 0 (spComb 0 case3MRow_1233 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1234 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1234 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1234_bind : case3MRow_1234 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1234 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1234_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1234 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1234_ok : checkLimbsB 32 4294967296 1009 1649 1234 0 (spComb 0 case3MRow_1234 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1235 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1235 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1235_bind : case3MRow_1235 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1235 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1235_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1235 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1235_ok : checkLimbsB 32 4294967296 1009 1649 1235 0 (spComb 0 case3MRow_1235 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1236 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1236 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1236_bind : case3MRow_1236 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1236 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1236_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1236 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1236_ok : checkLimbsB 32 4294967296 1009 1649 1236 0 (spComb 0 case3MRow_1236 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1237 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1237 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1237_bind : case3MRow_1237 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1237 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1237_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1237 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1237_ok : checkLimbsB 32 4294967296 1009 1649 1237 0 (spComb 0 case3MRow_1237 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1238 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1238 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1238_bind : case3MRow_1238 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1238 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1238_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1238 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1238_ok : checkLimbsB 32 4294967296 1009 1649 1238 0 (spComb 0 case3MRow_1238 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1239 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1239 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1239_bind : case3MRow_1239 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1239 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1239_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1239 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1239_ok : checkLimbsB 32 4294967296 1009 1649 1239 0 (spComb 0 case3MRow_1239 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1240 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1240 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1240_bind : case3MRow_1240 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1240 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1240_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1240 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1240_ok : checkLimbsB 32 4294967296 1009 1649 1240 0 (spComb 0 case3MRow_1240 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1241 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1241 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1241_bind : case3MRow_1241 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1241 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1241_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1241 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1241_ok : checkLimbsB 32 4294967296 1009 1649 1241 0 (spComb 0 case3MRow_1241 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1242 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1242 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1242_bind : case3MRow_1242 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1242 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1242_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1242 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1242_ok : checkLimbsB 32 4294967296 1009 1649 1242 0 (spComb 0 case3MRow_1242 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1243 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1243 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1243_bind : case3MRow_1243 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1243 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1243_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1243 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1243_ok : checkLimbsB 32 4294967296 1009 1649 1243 0 (spComb 0 case3MRow_1243 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1244 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1244 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1244_bind : case3MRow_1244 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1244 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1244_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1244 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1244_ok : checkLimbsB 32 4294967296 1009 1649 1244 0 (spComb 0 case3MRow_1244 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1245 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1245 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1245_bind : case3MRow_1245 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1245 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1245_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1245 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1245_ok : checkLimbsB 32 4294967296 1009 1649 1245 0 (spComb 0 case3MRow_1245 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1246 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1246 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1246_bind : case3MRow_1246 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1246 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1246_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1246 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1246_ok : checkLimbsB 32 4294967296 1009 1649 1246 0 (spComb 0 case3MRow_1246 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1247 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1247 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1247_bind : case3MRow_1247 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1247 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1247_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1247 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1247_ok : checkLimbsB 32 4294967296 1009 1649 1247 0 (spComb 0 case3MRow_1247 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1248 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1248 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1248_bind : case3MRow_1248 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1248 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1248_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1248 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1248_ok : checkLimbsB 32 4294967296 1009 1649 1248 0 (spComb 0 case3MRow_1248 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1249 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1249 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1249_bind : case3MRow_1249 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1249 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1249_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1249 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1249_ok : checkLimbsB 32 4294967296 1009 1649 1249 0 (spComb 0 case3MRow_1249 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1250 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1250 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1250_bind : case3MRow_1250 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1250 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1250_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1250 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1250_ok : checkLimbsB 32 4294967296 1009 1649 1250 0 (spComb 0 case3MRow_1250 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_37 : List (List ℕ) := [
  case3MRow_1232, case3MRow_1233, case3MRow_1234, case3MRow_1235, case3MRow_1236, case3MRow_1237, case3MRow_1238, case3MRow_1239,
  case3MRow_1240, case3MRow_1241, case3MRow_1242, case3MRow_1243, case3MRow_1244, case3MRow_1245, case3MRow_1246, case3MRow_1247,
  case3MRow_1248, case3MRow_1249, case3MRow_1250
]
theorem case3MRows_37_len : case3MRows_37.length = 19 := by simp only [case3MRows_37, List.length_cons, List.length_nil]

theorem case3NBound_c37 (i : ℕ) (h1 : 1232 ≤ i) (h2 : i < 1251) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1241
    (Packed53.rangeSplit 1236
      (Packed53.rangeSplit 1234
        (Packed53.rangeSplit 1233
          (Packed53.rangeOne case3NBound_1232_ok)
          (Packed53.rangeOne case3NBound_1233_ok))
        (Packed53.rangeSplit 1235
          (Packed53.rangeOne case3NBound_1234_ok)
          (Packed53.rangeOne case3NBound_1235_ok)))
      (Packed53.rangeSplit 1238
        (Packed53.rangeSplit 1237
          (Packed53.rangeOne case3NBound_1236_ok)
          (Packed53.rangeOne case3NBound_1237_ok))
        (Packed53.rangeSplit 1239
          (Packed53.rangeOne case3NBound_1238_ok)
          (Packed53.rangeSplit 1240
            (Packed53.rangeOne case3NBound_1239_ok)
            (Packed53.rangeOne case3NBound_1240_ok)))))
    (Packed53.rangeSplit 1246
      (Packed53.rangeSplit 1243
        (Packed53.rangeSplit 1242
          (Packed53.rangeOne case3NBound_1241_ok)
          (Packed53.rangeOne case3NBound_1242_ok))
        (Packed53.rangeSplit 1244
          (Packed53.rangeOne case3NBound_1243_ok)
          (Packed53.rangeSplit 1245
            (Packed53.rangeOne case3NBound_1244_ok)
            (Packed53.rangeOne case3NBound_1245_ok))))
      (Packed53.rangeSplit 1248
        (Packed53.rangeSplit 1247
          (Packed53.rangeOne case3NBound_1246_ok)
          (Packed53.rangeOne case3NBound_1247_ok))
        (Packed53.rangeSplit 1249
          (Packed53.rangeOne case3NBound_1248_ok)
          (Packed53.rangeSplit 1250
            (Packed53.rangeOne case3NBound_1249_ok)
            (Packed53.rangeOne case3NBound_1250_ok))))))

theorem case3MRow_bind_c37 (i : ℕ) (h1 : 1232 ≤ i) (h2 : i < 1251) :
    case3MRows_37.getD (i - 1232) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1241
    (Packed53.rangeSplit 1236
      (Packed53.rangeSplit 1234
        (Packed53.rangeSplit 1233
          (Packed53.rangeOne case3MRow_1232_bind)
          (Packed53.rangeOne case3MRow_1233_bind))
        (Packed53.rangeSplit 1235
          (Packed53.rangeOne case3MRow_1234_bind)
          (Packed53.rangeOne case3MRow_1235_bind)))
      (Packed53.rangeSplit 1238
        (Packed53.rangeSplit 1237
          (Packed53.rangeOne case3MRow_1236_bind)
          (Packed53.rangeOne case3MRow_1237_bind))
        (Packed53.rangeSplit 1239
          (Packed53.rangeOne case3MRow_1238_bind)
          (Packed53.rangeSplit 1240
            (Packed53.rangeOne case3MRow_1239_bind)
            (Packed53.rangeOne case3MRow_1240_bind)))))
    (Packed53.rangeSplit 1246
      (Packed53.rangeSplit 1243
        (Packed53.rangeSplit 1242
          (Packed53.rangeOne case3MRow_1241_bind)
          (Packed53.rangeOne case3MRow_1242_bind))
        (Packed53.rangeSplit 1244
          (Packed53.rangeOne case3MRow_1243_bind)
          (Packed53.rangeSplit 1245
            (Packed53.rangeOne case3MRow_1244_bind)
            (Packed53.rangeOne case3MRow_1245_bind))))
      (Packed53.rangeSplit 1248
        (Packed53.rangeSplit 1247
          (Packed53.rangeOne case3MRow_1246_bind)
          (Packed53.rangeOne case3MRow_1247_bind))
        (Packed53.rangeSplit 1249
          (Packed53.rangeOne case3MRow_1248_bind)
          (Packed53.rangeSplit 1250
            (Packed53.rangeOne case3MRow_1249_bind)
            (Packed53.rangeOne case3MRow_1250_bind))))))

theorem case3Row_ok_c37 (i : ℕ) (h1 : 1232 ≤ i) (h2 : i < 1251) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_37.getD (i - 1232) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1241
    (Packed53.rangeSplit 1236
      (Packed53.rangeSplit 1234
        (Packed53.rangeSplit 1233
          (Packed53.rangeOne case3Row_1232_ok)
          (Packed53.rangeOne case3Row_1233_ok))
        (Packed53.rangeSplit 1235
          (Packed53.rangeOne case3Row_1234_ok)
          (Packed53.rangeOne case3Row_1235_ok)))
      (Packed53.rangeSplit 1238
        (Packed53.rangeSplit 1237
          (Packed53.rangeOne case3Row_1236_ok)
          (Packed53.rangeOne case3Row_1237_ok))
        (Packed53.rangeSplit 1239
          (Packed53.rangeOne case3Row_1238_ok)
          (Packed53.rangeSplit 1240
            (Packed53.rangeOne case3Row_1239_ok)
            (Packed53.rangeOne case3Row_1240_ok)))))
    (Packed53.rangeSplit 1246
      (Packed53.rangeSplit 1243
        (Packed53.rangeSplit 1242
          (Packed53.rangeOne case3Row_1241_ok)
          (Packed53.rangeOne case3Row_1242_ok))
        (Packed53.rangeSplit 1244
          (Packed53.rangeOne case3Row_1243_ok)
          (Packed53.rangeSplit 1245
            (Packed53.rangeOne case3Row_1244_ok)
            (Packed53.rangeOne case3Row_1245_ok))))
      (Packed53.rangeSplit 1248
        (Packed53.rangeSplit 1247
          (Packed53.rangeOne case3Row_1246_ok)
          (Packed53.rangeOne case3Row_1247_ok))
        (Packed53.rangeSplit 1249
          (Packed53.rangeOne case3Row_1248_ok)
          (Packed53.rangeSplit 1250
            (Packed53.rangeOne case3Row_1249_ok)
            (Packed53.rangeOne case3Row_1250_ok))))))

end Conjectures.Erdos.P931
