module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case6MRow_1173 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1173 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1173_bind : case6MRow_1173 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1173 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1173_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1173 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1173_ok : checkLimbsB 32 4294967296 1009 1601 1173 0 (spComb 0 case6MRow_1173 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1174 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1174 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1174_bind : case6MRow_1174 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1174 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1174_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1174 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1174_ok : checkLimbsB 32 4294967296 1009 1601 1174 0 (spComb 0 case6MRow_1174 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1175 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1175 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1175_bind : case6MRow_1175 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1175 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1175_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1175 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1175_ok : checkLimbsB 32 4294967296 1009 1601 1175 0 (spComb 0 case6MRow_1175 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1176 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1176 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1176_bind : case6MRow_1176 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1176 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1176_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1176 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1176_ok : checkLimbsB 32 4294967296 1009 1601 1176 0 (spComb 0 case6MRow_1176 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1177 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1177 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1177_bind : case6MRow_1177 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1177 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1177_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1177 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1177_ok : checkLimbsB 32 4294967296 1009 1601 1177 0 (spComb 0 case6MRow_1177 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1178 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1178 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1178_bind : case6MRow_1178 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1178 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1178_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1178 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1178_ok : checkLimbsB 32 4294967296 1009 1601 1178 0 (spComb 0 case6MRow_1178 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1179 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1179 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1179_bind : case6MRow_1179 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1179 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1179_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1179 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1179_ok : checkLimbsB 32 4294967296 1009 1601 1179 0 (spComb 0 case6MRow_1179 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1180 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1180 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1180_bind : case6MRow_1180 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1180 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1180_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1180 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1180_ok : checkLimbsB 32 4294967296 1009 1601 1180 0 (spComb 0 case6MRow_1180 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1181 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1181 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1181_bind : case6MRow_1181 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1181 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1181_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1181 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1181_ok : checkLimbsB 32 4294967296 1009 1601 1181 0 (spComb 0 case6MRow_1181 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1182 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1182 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1182_bind : case6MRow_1182 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1182 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1182_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1182 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1182_ok : checkLimbsB 32 4294967296 1009 1601 1182 0 (spComb 0 case6MRow_1182 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1183 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1183 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1183_bind : case6MRow_1183 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1183 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1183_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1183 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1183_ok : checkLimbsB 32 4294967296 1009 1601 1183 0 (spComb 0 case6MRow_1183 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1184 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1184 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1184_bind : case6MRow_1184 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1184 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1184_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1184 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1184_ok : checkLimbsB 32 4294967296 1009 1601 1184 0 (spComb 0 case6MRow_1184 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1185 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1185 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1185_bind : case6MRow_1185 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1185 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1185_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1185 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1185_ok : checkLimbsB 32 4294967296 1009 1601 1185 0 (spComb 0 case6MRow_1185 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1186 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1186 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1186_bind : case6MRow_1186 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1186 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1186_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1186 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1186_ok : checkLimbsB 32 4294967296 1009 1601 1186 0 (spComb 0 case6MRow_1186 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1187 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1187 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1187_bind : case6MRow_1187 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1187 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1187_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1187 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1187_ok : checkLimbsB 32 4294967296 1009 1601 1187 0 (spComb 0 case6MRow_1187 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1188 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1188 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1188_bind : case6MRow_1188 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1188 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1188_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1188 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1188_ok : checkLimbsB 32 4294967296 1009 1601 1188 0 (spComb 0 case6MRow_1188 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1189 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1189 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1189_bind : case6MRow_1189 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1189 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1189_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1189 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1189_ok : checkLimbsB 32 4294967296 1009 1601 1189 0 (spComb 0 case6MRow_1189 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1190 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1190 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1190_bind : case6MRow_1190 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1190 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1190_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1190 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1190_ok : checkLimbsB 32 4294967296 1009 1601 1190 0 (spComb 0 case6MRow_1190 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1191 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1191 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1191_bind : case6MRow_1191 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1191 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1191_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1191 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1191_ok : checkLimbsB 32 4294967296 1009 1601 1191 0 (spComb 0 case6MRow_1191 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1192 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1192 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1192_bind : case6MRow_1192 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1192 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1192_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1192 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1192_ok : checkLimbsB 32 4294967296 1009 1601 1192 0 (spComb 0 case6MRow_1192 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRow_1193 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1193 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_1193_bind : case6MRow_1193 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 1193 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_1193_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 1193 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_1193_ok : checkLimbsB 32 4294967296 1009 1601 1193 0 (spComb 0 case6MRow_1193 case6NPacked) = true := case6Product (by decide +kernel)

def case6MRows_33 : List (List ℕ) := [
  case6MRow_1173, case6MRow_1174, case6MRow_1175, case6MRow_1176, case6MRow_1177, case6MRow_1178, case6MRow_1179, case6MRow_1180,
  case6MRow_1181, case6MRow_1182, case6MRow_1183, case6MRow_1184, case6MRow_1185, case6MRow_1186, case6MRow_1187, case6MRow_1188,
  case6MRow_1189, case6MRow_1190, case6MRow_1191, case6MRow_1192, case6MRow_1193
]
theorem case6MRows_33_len : case6MRows_33.length = 21 := by simp only [case6MRows_33, List.length_cons, List.length_nil]

theorem case6NBound_c33 (i : ℕ) (h1 : 1173 ≤ i) (h2 : i < 1194) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1183
    (Packed53.rangeSplit 1178
      (Packed53.rangeSplit 1175
        (Packed53.rangeSplit 1174
          (Packed53.rangeOne case6NBound_1173_ok)
          (Packed53.rangeOne case6NBound_1174_ok))
        (Packed53.rangeSplit 1176
          (Packed53.rangeOne case6NBound_1175_ok)
          (Packed53.rangeSplit 1177
            (Packed53.rangeOne case6NBound_1176_ok)
            (Packed53.rangeOne case6NBound_1177_ok))))
      (Packed53.rangeSplit 1180
        (Packed53.rangeSplit 1179
          (Packed53.rangeOne case6NBound_1178_ok)
          (Packed53.rangeOne case6NBound_1179_ok))
        (Packed53.rangeSplit 1181
          (Packed53.rangeOne case6NBound_1180_ok)
          (Packed53.rangeSplit 1182
            (Packed53.rangeOne case6NBound_1181_ok)
            (Packed53.rangeOne case6NBound_1182_ok)))))
    (Packed53.rangeSplit 1188
      (Packed53.rangeSplit 1185
        (Packed53.rangeSplit 1184
          (Packed53.rangeOne case6NBound_1183_ok)
          (Packed53.rangeOne case6NBound_1184_ok))
        (Packed53.rangeSplit 1186
          (Packed53.rangeOne case6NBound_1185_ok)
          (Packed53.rangeSplit 1187
            (Packed53.rangeOne case6NBound_1186_ok)
            (Packed53.rangeOne case6NBound_1187_ok))))
      (Packed53.rangeSplit 1191
        (Packed53.rangeSplit 1189
          (Packed53.rangeOne case6NBound_1188_ok)
          (Packed53.rangeSplit 1190
            (Packed53.rangeOne case6NBound_1189_ok)
            (Packed53.rangeOne case6NBound_1190_ok)))
        (Packed53.rangeSplit 1192
          (Packed53.rangeOne case6NBound_1191_ok)
          (Packed53.rangeSplit 1193
            (Packed53.rangeOne case6NBound_1192_ok)
            (Packed53.rangeOne case6NBound_1193_ok))))))

theorem case6MRow_bind_c33 (i : ℕ) (h1 : 1173 ≤ i) (h2 : i < 1194) :
    case6MRows_33.getD (i - 1173) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1183
    (Packed53.rangeSplit 1178
      (Packed53.rangeSplit 1175
        (Packed53.rangeSplit 1174
          (Packed53.rangeOne case6MRow_1173_bind)
          (Packed53.rangeOne case6MRow_1174_bind))
        (Packed53.rangeSplit 1176
          (Packed53.rangeOne case6MRow_1175_bind)
          (Packed53.rangeSplit 1177
            (Packed53.rangeOne case6MRow_1176_bind)
            (Packed53.rangeOne case6MRow_1177_bind))))
      (Packed53.rangeSplit 1180
        (Packed53.rangeSplit 1179
          (Packed53.rangeOne case6MRow_1178_bind)
          (Packed53.rangeOne case6MRow_1179_bind))
        (Packed53.rangeSplit 1181
          (Packed53.rangeOne case6MRow_1180_bind)
          (Packed53.rangeSplit 1182
            (Packed53.rangeOne case6MRow_1181_bind)
            (Packed53.rangeOne case6MRow_1182_bind)))))
    (Packed53.rangeSplit 1188
      (Packed53.rangeSplit 1185
        (Packed53.rangeSplit 1184
          (Packed53.rangeOne case6MRow_1183_bind)
          (Packed53.rangeOne case6MRow_1184_bind))
        (Packed53.rangeSplit 1186
          (Packed53.rangeOne case6MRow_1185_bind)
          (Packed53.rangeSplit 1187
            (Packed53.rangeOne case6MRow_1186_bind)
            (Packed53.rangeOne case6MRow_1187_bind))))
      (Packed53.rangeSplit 1191
        (Packed53.rangeSplit 1189
          (Packed53.rangeOne case6MRow_1188_bind)
          (Packed53.rangeSplit 1190
            (Packed53.rangeOne case6MRow_1189_bind)
            (Packed53.rangeOne case6MRow_1190_bind)))
        (Packed53.rangeSplit 1192
          (Packed53.rangeOne case6MRow_1191_bind)
          (Packed53.rangeSplit 1193
            (Packed53.rangeOne case6MRow_1192_bind)
            (Packed53.rangeOne case6MRow_1193_bind))))))

theorem case6Row_ok_c33 (i : ℕ) (h1 : 1173 ≤ i) (h2 : i < 1194) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_33.getD (i - 1173) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1183
    (Packed53.rangeSplit 1178
      (Packed53.rangeSplit 1175
        (Packed53.rangeSplit 1174
          (Packed53.rangeOne case6Row_1173_ok)
          (Packed53.rangeOne case6Row_1174_ok))
        (Packed53.rangeSplit 1176
          (Packed53.rangeOne case6Row_1175_ok)
          (Packed53.rangeSplit 1177
            (Packed53.rangeOne case6Row_1176_ok)
            (Packed53.rangeOne case6Row_1177_ok))))
      (Packed53.rangeSplit 1180
        (Packed53.rangeSplit 1179
          (Packed53.rangeOne case6Row_1178_ok)
          (Packed53.rangeOne case6Row_1179_ok))
        (Packed53.rangeSplit 1181
          (Packed53.rangeOne case6Row_1180_ok)
          (Packed53.rangeSplit 1182
            (Packed53.rangeOne case6Row_1181_ok)
            (Packed53.rangeOne case6Row_1182_ok)))))
    (Packed53.rangeSplit 1188
      (Packed53.rangeSplit 1185
        (Packed53.rangeSplit 1184
          (Packed53.rangeOne case6Row_1183_ok)
          (Packed53.rangeOne case6Row_1184_ok))
        (Packed53.rangeSplit 1186
          (Packed53.rangeOne case6Row_1185_ok)
          (Packed53.rangeSplit 1187
            (Packed53.rangeOne case6Row_1186_ok)
            (Packed53.rangeOne case6Row_1187_ok))))
      (Packed53.rangeSplit 1191
        (Packed53.rangeSplit 1189
          (Packed53.rangeOne case6Row_1188_ok)
          (Packed53.rangeSplit 1190
            (Packed53.rangeOne case6Row_1189_ok)
            (Packed53.rangeOne case6Row_1190_ok)))
        (Packed53.rangeSplit 1192
          (Packed53.rangeOne case6Row_1191_ok)
          (Packed53.rangeSplit 1193
            (Packed53.rangeOne case6Row_1192_ok)
            (Packed53.rangeOne case6Row_1193_ok))))))

end Conjectures.Erdos.P931
