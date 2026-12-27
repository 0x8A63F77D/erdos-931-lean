module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_1211 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1211 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1211_bind : case3MRow_1211 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1211 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1211_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1211 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1211_ok : checkLimbsB 32 4294967296 1009 1649 1211 0 (spComb 0 case3MRow_1211 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1212 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1212 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1212_bind : case3MRow_1212 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1212 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1212_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1212 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1212_ok : checkLimbsB 32 4294967296 1009 1649 1212 0 (spComb 0 case3MRow_1212 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1213 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1213 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1213_bind : case3MRow_1213 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1213 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1213_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1213 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1213_ok : checkLimbsB 32 4294967296 1009 1649 1213 0 (spComb 0 case3MRow_1213 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1214 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1214 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1214_bind : case3MRow_1214 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1214 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1214_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1214 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1214_ok : checkLimbsB 32 4294967296 1009 1649 1214 0 (spComb 0 case3MRow_1214 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1215 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1215 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1215_bind : case3MRow_1215 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1215 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1215_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1215 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1215_ok : checkLimbsB 32 4294967296 1009 1649 1215 0 (spComb 0 case3MRow_1215 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1216 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1216 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1216_bind : case3MRow_1216 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1216 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1216_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1216 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1216_ok : checkLimbsB 32 4294967296 1009 1649 1216 0 (spComb 0 case3MRow_1216 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1217 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1217 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1217_bind : case3MRow_1217 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1217 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1217_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1217 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1217_ok : checkLimbsB 32 4294967296 1009 1649 1217 0 (spComb 0 case3MRow_1217 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1218 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1218 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1218_bind : case3MRow_1218 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1218 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1218_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1218 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1218_ok : checkLimbsB 32 4294967296 1009 1649 1218 0 (spComb 0 case3MRow_1218 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1219 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1219 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1219_bind : case3MRow_1219 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1219 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1219_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1219 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1219_ok : checkLimbsB 32 4294967296 1009 1649 1219 0 (spComb 0 case3MRow_1219 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1220 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1220 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1220_bind : case3MRow_1220 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1220 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1220_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1220 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1220_ok : checkLimbsB 32 4294967296 1009 1649 1220 0 (spComb 0 case3MRow_1220 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1221 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1221 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1221_bind : case3MRow_1221 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1221 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1221_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1221 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1221_ok : checkLimbsB 32 4294967296 1009 1649 1221 0 (spComb 0 case3MRow_1221 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1222 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1222 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1222_bind : case3MRow_1222 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1222 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1222_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1222 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1222_ok : checkLimbsB 32 4294967296 1009 1649 1222 0 (spComb 0 case3MRow_1222 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1223 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1223 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1223_bind : case3MRow_1223 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1223 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1223_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1223 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1223_ok : checkLimbsB 32 4294967296 1009 1649 1223 0 (spComb 0 case3MRow_1223 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1224 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1224 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1224_bind : case3MRow_1224 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1224 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1224_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1224 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1224_ok : checkLimbsB 32 4294967296 1009 1649 1224 0 (spComb 0 case3MRow_1224 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1225 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1225 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1225_bind : case3MRow_1225 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1225 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1225_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1225 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1225_ok : checkLimbsB 32 4294967296 1009 1649 1225 0 (spComb 0 case3MRow_1225 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1226 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1226 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1226_bind : case3MRow_1226 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1226 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1226_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1226 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1226_ok : checkLimbsB 32 4294967296 1009 1649 1226 0 (spComb 0 case3MRow_1226 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1227 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1227 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1227_bind : case3MRow_1227 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1227 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1227_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1227 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1227_ok : checkLimbsB 32 4294967296 1009 1649 1227 0 (spComb 0 case3MRow_1227 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1228 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1228 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1228_bind : case3MRow_1228 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1228 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1228_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1228 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1228_ok : checkLimbsB 32 4294967296 1009 1649 1228 0 (spComb 0 case3MRow_1228 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1229 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1229 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1229_bind : case3MRow_1229 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1229 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1229_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1229 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1229_ok : checkLimbsB 32 4294967296 1009 1649 1229 0 (spComb 0 case3MRow_1229 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1230 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1230 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1230_bind : case3MRow_1230 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1230 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1230_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1230 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1230_ok : checkLimbsB 32 4294967296 1009 1649 1230 0 (spComb 0 case3MRow_1230 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_1231 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1231 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_1231_bind : case3MRow_1231 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 1231 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_1231_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 1231 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_1231_ok : checkLimbsB 32 4294967296 1009 1649 1231 0 (spComb 0 case3MRow_1231 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_36 : List (List ℕ) := [
  case3MRow_1211, case3MRow_1212, case3MRow_1213, case3MRow_1214, case3MRow_1215, case3MRow_1216, case3MRow_1217, case3MRow_1218,
  case3MRow_1219, case3MRow_1220, case3MRow_1221, case3MRow_1222, case3MRow_1223, case3MRow_1224, case3MRow_1225, case3MRow_1226,
  case3MRow_1227, case3MRow_1228, case3MRow_1229, case3MRow_1230, case3MRow_1231
]
theorem case3MRows_36_len : case3MRows_36.length = 21 := by simp only [case3MRows_36, List.length_cons, List.length_nil]

theorem case3NBound_c36 (i : ℕ) (h1 : 1211 ≤ i) (h2 : i < 1232) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1221
    (Packed53.rangeSplit 1216
      (Packed53.rangeSplit 1213
        (Packed53.rangeSplit 1212
          (Packed53.rangeOne case3NBound_1211_ok)
          (Packed53.rangeOne case3NBound_1212_ok))
        (Packed53.rangeSplit 1214
          (Packed53.rangeOne case3NBound_1213_ok)
          (Packed53.rangeSplit 1215
            (Packed53.rangeOne case3NBound_1214_ok)
            (Packed53.rangeOne case3NBound_1215_ok))))
      (Packed53.rangeSplit 1218
        (Packed53.rangeSplit 1217
          (Packed53.rangeOne case3NBound_1216_ok)
          (Packed53.rangeOne case3NBound_1217_ok))
        (Packed53.rangeSplit 1219
          (Packed53.rangeOne case3NBound_1218_ok)
          (Packed53.rangeSplit 1220
            (Packed53.rangeOne case3NBound_1219_ok)
            (Packed53.rangeOne case3NBound_1220_ok)))))
    (Packed53.rangeSplit 1226
      (Packed53.rangeSplit 1223
        (Packed53.rangeSplit 1222
          (Packed53.rangeOne case3NBound_1221_ok)
          (Packed53.rangeOne case3NBound_1222_ok))
        (Packed53.rangeSplit 1224
          (Packed53.rangeOne case3NBound_1223_ok)
          (Packed53.rangeSplit 1225
            (Packed53.rangeOne case3NBound_1224_ok)
            (Packed53.rangeOne case3NBound_1225_ok))))
      (Packed53.rangeSplit 1229
        (Packed53.rangeSplit 1227
          (Packed53.rangeOne case3NBound_1226_ok)
          (Packed53.rangeSplit 1228
            (Packed53.rangeOne case3NBound_1227_ok)
            (Packed53.rangeOne case3NBound_1228_ok)))
        (Packed53.rangeSplit 1230
          (Packed53.rangeOne case3NBound_1229_ok)
          (Packed53.rangeSplit 1231
            (Packed53.rangeOne case3NBound_1230_ok)
            (Packed53.rangeOne case3NBound_1231_ok))))))

theorem case3MRow_bind_c36 (i : ℕ) (h1 : 1211 ≤ i) (h2 : i < 1232) :
    case3MRows_36.getD (i - 1211) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1221
    (Packed53.rangeSplit 1216
      (Packed53.rangeSplit 1213
        (Packed53.rangeSplit 1212
          (Packed53.rangeOne case3MRow_1211_bind)
          (Packed53.rangeOne case3MRow_1212_bind))
        (Packed53.rangeSplit 1214
          (Packed53.rangeOne case3MRow_1213_bind)
          (Packed53.rangeSplit 1215
            (Packed53.rangeOne case3MRow_1214_bind)
            (Packed53.rangeOne case3MRow_1215_bind))))
      (Packed53.rangeSplit 1218
        (Packed53.rangeSplit 1217
          (Packed53.rangeOne case3MRow_1216_bind)
          (Packed53.rangeOne case3MRow_1217_bind))
        (Packed53.rangeSplit 1219
          (Packed53.rangeOne case3MRow_1218_bind)
          (Packed53.rangeSplit 1220
            (Packed53.rangeOne case3MRow_1219_bind)
            (Packed53.rangeOne case3MRow_1220_bind)))))
    (Packed53.rangeSplit 1226
      (Packed53.rangeSplit 1223
        (Packed53.rangeSplit 1222
          (Packed53.rangeOne case3MRow_1221_bind)
          (Packed53.rangeOne case3MRow_1222_bind))
        (Packed53.rangeSplit 1224
          (Packed53.rangeOne case3MRow_1223_bind)
          (Packed53.rangeSplit 1225
            (Packed53.rangeOne case3MRow_1224_bind)
            (Packed53.rangeOne case3MRow_1225_bind))))
      (Packed53.rangeSplit 1229
        (Packed53.rangeSplit 1227
          (Packed53.rangeOne case3MRow_1226_bind)
          (Packed53.rangeSplit 1228
            (Packed53.rangeOne case3MRow_1227_bind)
            (Packed53.rangeOne case3MRow_1228_bind)))
        (Packed53.rangeSplit 1230
          (Packed53.rangeOne case3MRow_1229_bind)
          (Packed53.rangeSplit 1231
            (Packed53.rangeOne case3MRow_1230_bind)
            (Packed53.rangeOne case3MRow_1231_bind))))))

theorem case3Row_ok_c36 (i : ℕ) (h1 : 1211 ≤ i) (h2 : i < 1232) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_36.getD (i - 1211) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1221
    (Packed53.rangeSplit 1216
      (Packed53.rangeSplit 1213
        (Packed53.rangeSplit 1212
          (Packed53.rangeOne case3Row_1211_ok)
          (Packed53.rangeOne case3Row_1212_ok))
        (Packed53.rangeSplit 1214
          (Packed53.rangeOne case3Row_1213_ok)
          (Packed53.rangeSplit 1215
            (Packed53.rangeOne case3Row_1214_ok)
            (Packed53.rangeOne case3Row_1215_ok))))
      (Packed53.rangeSplit 1218
        (Packed53.rangeSplit 1217
          (Packed53.rangeOne case3Row_1216_ok)
          (Packed53.rangeOne case3Row_1217_ok))
        (Packed53.rangeSplit 1219
          (Packed53.rangeOne case3Row_1218_ok)
          (Packed53.rangeSplit 1220
            (Packed53.rangeOne case3Row_1219_ok)
            (Packed53.rangeOne case3Row_1220_ok)))))
    (Packed53.rangeSplit 1226
      (Packed53.rangeSplit 1223
        (Packed53.rangeSplit 1222
          (Packed53.rangeOne case3Row_1221_ok)
          (Packed53.rangeOne case3Row_1222_ok))
        (Packed53.rangeSplit 1224
          (Packed53.rangeOne case3Row_1223_ok)
          (Packed53.rangeSplit 1225
            (Packed53.rangeOne case3Row_1224_ok)
            (Packed53.rangeOne case3Row_1225_ok))))
      (Packed53.rangeSplit 1229
        (Packed53.rangeSplit 1227
          (Packed53.rangeOne case3Row_1226_ok)
          (Packed53.rangeSplit 1228
            (Packed53.rangeOne case3Row_1227_ok)
            (Packed53.rangeOne case3Row_1228_ok)))
        (Packed53.rangeSplit 1230
          (Packed53.rangeOne case3Row_1229_ok)
          (Packed53.rangeSplit 1231
            (Packed53.rangeOne case3Row_1230_ok)
            (Packed53.rangeOne case3Row_1231_ok))))))

end Conjectures.Erdos.P931
