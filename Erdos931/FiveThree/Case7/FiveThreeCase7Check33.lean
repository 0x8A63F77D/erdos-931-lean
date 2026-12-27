module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_1171 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1171 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1171_bind : case7MRow_1171 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1171 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1171_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1171 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1171_ok : checkLimbsB 32 4294967296 1009 1601 1171 0 (spComb 0 case7MRow_1171 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1172 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1172 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1172_bind : case7MRow_1172 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1172 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1172_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1172 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1172_ok : checkLimbsB 32 4294967296 1009 1601 1172 0 (spComb 0 case7MRow_1172 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1173 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1173 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1173_bind : case7MRow_1173 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1173 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1173_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1173 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1173_ok : checkLimbsB 32 4294967296 1009 1601 1173 0 (spComb 0 case7MRow_1173 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1174 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1174 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1174_bind : case7MRow_1174 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1174 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1174_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1174 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1174_ok : checkLimbsB 32 4294967296 1009 1601 1174 0 (spComb 0 case7MRow_1174 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1175 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1175 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1175_bind : case7MRow_1175 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1175 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1175_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1175 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1175_ok : checkLimbsB 32 4294967296 1009 1601 1175 0 (spComb 0 case7MRow_1175 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1176 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1176 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1176_bind : case7MRow_1176 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1176 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1176_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1176 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1176_ok : checkLimbsB 32 4294967296 1009 1601 1176 0 (spComb 0 case7MRow_1176 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1177 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1177 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1177_bind : case7MRow_1177 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1177 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1177_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1177 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1177_ok : checkLimbsB 32 4294967296 1009 1601 1177 0 (spComb 0 case7MRow_1177 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1178 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1178 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1178_bind : case7MRow_1178 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1178 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1178_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1178 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1178_ok : checkLimbsB 32 4294967296 1009 1601 1178 0 (spComb 0 case7MRow_1178 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1179 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1179 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1179_bind : case7MRow_1179 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1179 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1179_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1179 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1179_ok : checkLimbsB 32 4294967296 1009 1601 1179 0 (spComb 0 case7MRow_1179 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1180 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1180 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1180_bind : case7MRow_1180 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1180 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1180_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1180 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1180_ok : checkLimbsB 32 4294967296 1009 1601 1180 0 (spComb 0 case7MRow_1180 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1181 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1181 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1181_bind : case7MRow_1181 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1181 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1181_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1181 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1181_ok : checkLimbsB 32 4294967296 1009 1601 1181 0 (spComb 0 case7MRow_1181 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1182 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1182 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1182_bind : case7MRow_1182 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1182 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1182_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1182 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1182_ok : checkLimbsB 32 4294967296 1009 1601 1182 0 (spComb 0 case7MRow_1182 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1183 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1183 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1183_bind : case7MRow_1183 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1183 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1183_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1183 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1183_ok : checkLimbsB 32 4294967296 1009 1601 1183 0 (spComb 0 case7MRow_1183 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1184 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1184 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1184_bind : case7MRow_1184 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1184 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1184_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1184 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1184_ok : checkLimbsB 32 4294967296 1009 1601 1184 0 (spComb 0 case7MRow_1184 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1185 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1185 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1185_bind : case7MRow_1185 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1185 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1185_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1185 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1185_ok : checkLimbsB 32 4294967296 1009 1601 1185 0 (spComb 0 case7MRow_1185 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1186 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1186 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1186_bind : case7MRow_1186 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1186 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1186_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1186 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1186_ok : checkLimbsB 32 4294967296 1009 1601 1186 0 (spComb 0 case7MRow_1186 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1187 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1187 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1187_bind : case7MRow_1187 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1187 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1187_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1187 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1187_ok : checkLimbsB 32 4294967296 1009 1601 1187 0 (spComb 0 case7MRow_1187 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1188 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1188 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1188_bind : case7MRow_1188 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1188 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1188_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1188 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1188_ok : checkLimbsB 32 4294967296 1009 1601 1188 0 (spComb 0 case7MRow_1188 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1189 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1189 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1189_bind : case7MRow_1189 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1189 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1189_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1189 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1189_ok : checkLimbsB 32 4294967296 1009 1601 1189 0 (spComb 0 case7MRow_1189 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1190 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1190 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1190_bind : case7MRow_1190 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1190 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1190_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1190 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1190_ok : checkLimbsB 32 4294967296 1009 1601 1190 0 (spComb 0 case7MRow_1190 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1191 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1191 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1191_bind : case7MRow_1191 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1191 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1191_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1191 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1191_ok : checkLimbsB 32 4294967296 1009 1601 1191 0 (spComb 0 case7MRow_1191 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1192 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1192 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1192_bind : case7MRow_1192 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1192 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1192_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1192 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1192_ok : checkLimbsB 32 4294967296 1009 1601 1192 0 (spComb 0 case7MRow_1192 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_33 : List (List ℕ) := [
  case7MRow_1171, case7MRow_1172, case7MRow_1173, case7MRow_1174, case7MRow_1175, case7MRow_1176, case7MRow_1177, case7MRow_1178,
  case7MRow_1179, case7MRow_1180, case7MRow_1181, case7MRow_1182, case7MRow_1183, case7MRow_1184, case7MRow_1185, case7MRow_1186,
  case7MRow_1187, case7MRow_1188, case7MRow_1189, case7MRow_1190, case7MRow_1191, case7MRow_1192
]
theorem case7MRows_33_len : case7MRows_33.length = 22 := by simp only [case7MRows_33, List.length_cons, List.length_nil]

theorem case7NBound_c33 (i : ℕ) (h1 : 1171 ≤ i) (h2 : i < 1193) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1182
    (Packed53.rangeSplit 1176
      (Packed53.rangeSplit 1173
        (Packed53.rangeSplit 1172
          (Packed53.rangeOne case7NBound_1171_ok)
          (Packed53.rangeOne case7NBound_1172_ok))
        (Packed53.rangeSplit 1174
          (Packed53.rangeOne case7NBound_1173_ok)
          (Packed53.rangeSplit 1175
            (Packed53.rangeOne case7NBound_1174_ok)
            (Packed53.rangeOne case7NBound_1175_ok))))
      (Packed53.rangeSplit 1179
        (Packed53.rangeSplit 1177
          (Packed53.rangeOne case7NBound_1176_ok)
          (Packed53.rangeSplit 1178
            (Packed53.rangeOne case7NBound_1177_ok)
            (Packed53.rangeOne case7NBound_1178_ok)))
        (Packed53.rangeSplit 1180
          (Packed53.rangeOne case7NBound_1179_ok)
          (Packed53.rangeSplit 1181
            (Packed53.rangeOne case7NBound_1180_ok)
            (Packed53.rangeOne case7NBound_1181_ok)))))
    (Packed53.rangeSplit 1187
      (Packed53.rangeSplit 1184
        (Packed53.rangeSplit 1183
          (Packed53.rangeOne case7NBound_1182_ok)
          (Packed53.rangeOne case7NBound_1183_ok))
        (Packed53.rangeSplit 1185
          (Packed53.rangeOne case7NBound_1184_ok)
          (Packed53.rangeSplit 1186
            (Packed53.rangeOne case7NBound_1185_ok)
            (Packed53.rangeOne case7NBound_1186_ok))))
      (Packed53.rangeSplit 1190
        (Packed53.rangeSplit 1188
          (Packed53.rangeOne case7NBound_1187_ok)
          (Packed53.rangeSplit 1189
            (Packed53.rangeOne case7NBound_1188_ok)
            (Packed53.rangeOne case7NBound_1189_ok)))
        (Packed53.rangeSplit 1191
          (Packed53.rangeOne case7NBound_1190_ok)
          (Packed53.rangeSplit 1192
            (Packed53.rangeOne case7NBound_1191_ok)
            (Packed53.rangeOne case7NBound_1192_ok))))))

theorem case7MRow_bind_c33 (i : ℕ) (h1 : 1171 ≤ i) (h2 : i < 1193) :
    case7MRows_33.getD (i - 1171) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1182
    (Packed53.rangeSplit 1176
      (Packed53.rangeSplit 1173
        (Packed53.rangeSplit 1172
          (Packed53.rangeOne case7MRow_1171_bind)
          (Packed53.rangeOne case7MRow_1172_bind))
        (Packed53.rangeSplit 1174
          (Packed53.rangeOne case7MRow_1173_bind)
          (Packed53.rangeSplit 1175
            (Packed53.rangeOne case7MRow_1174_bind)
            (Packed53.rangeOne case7MRow_1175_bind))))
      (Packed53.rangeSplit 1179
        (Packed53.rangeSplit 1177
          (Packed53.rangeOne case7MRow_1176_bind)
          (Packed53.rangeSplit 1178
            (Packed53.rangeOne case7MRow_1177_bind)
            (Packed53.rangeOne case7MRow_1178_bind)))
        (Packed53.rangeSplit 1180
          (Packed53.rangeOne case7MRow_1179_bind)
          (Packed53.rangeSplit 1181
            (Packed53.rangeOne case7MRow_1180_bind)
            (Packed53.rangeOne case7MRow_1181_bind)))))
    (Packed53.rangeSplit 1187
      (Packed53.rangeSplit 1184
        (Packed53.rangeSplit 1183
          (Packed53.rangeOne case7MRow_1182_bind)
          (Packed53.rangeOne case7MRow_1183_bind))
        (Packed53.rangeSplit 1185
          (Packed53.rangeOne case7MRow_1184_bind)
          (Packed53.rangeSplit 1186
            (Packed53.rangeOne case7MRow_1185_bind)
            (Packed53.rangeOne case7MRow_1186_bind))))
      (Packed53.rangeSplit 1190
        (Packed53.rangeSplit 1188
          (Packed53.rangeOne case7MRow_1187_bind)
          (Packed53.rangeSplit 1189
            (Packed53.rangeOne case7MRow_1188_bind)
            (Packed53.rangeOne case7MRow_1189_bind)))
        (Packed53.rangeSplit 1191
          (Packed53.rangeOne case7MRow_1190_bind)
          (Packed53.rangeSplit 1192
            (Packed53.rangeOne case7MRow_1191_bind)
            (Packed53.rangeOne case7MRow_1192_bind))))))

theorem case7Row_ok_c33 (i : ℕ) (h1 : 1171 ≤ i) (h2 : i < 1193) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_33.getD (i - 1171) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1182
    (Packed53.rangeSplit 1176
      (Packed53.rangeSplit 1173
        (Packed53.rangeSplit 1172
          (Packed53.rangeOne case7Row_1171_ok)
          (Packed53.rangeOne case7Row_1172_ok))
        (Packed53.rangeSplit 1174
          (Packed53.rangeOne case7Row_1173_ok)
          (Packed53.rangeSplit 1175
            (Packed53.rangeOne case7Row_1174_ok)
            (Packed53.rangeOne case7Row_1175_ok))))
      (Packed53.rangeSplit 1179
        (Packed53.rangeSplit 1177
          (Packed53.rangeOne case7Row_1176_ok)
          (Packed53.rangeSplit 1178
            (Packed53.rangeOne case7Row_1177_ok)
            (Packed53.rangeOne case7Row_1178_ok)))
        (Packed53.rangeSplit 1180
          (Packed53.rangeOne case7Row_1179_ok)
          (Packed53.rangeSplit 1181
            (Packed53.rangeOne case7Row_1180_ok)
            (Packed53.rangeOne case7Row_1181_ok)))))
    (Packed53.rangeSplit 1187
      (Packed53.rangeSplit 1184
        (Packed53.rangeSplit 1183
          (Packed53.rangeOne case7Row_1182_ok)
          (Packed53.rangeOne case7Row_1183_ok))
        (Packed53.rangeSplit 1185
          (Packed53.rangeOne case7Row_1184_ok)
          (Packed53.rangeSplit 1186
            (Packed53.rangeOne case7Row_1185_ok)
            (Packed53.rangeOne case7Row_1186_ok))))
      (Packed53.rangeSplit 1190
        (Packed53.rangeSplit 1188
          (Packed53.rangeOne case7Row_1187_ok)
          (Packed53.rangeSplit 1189
            (Packed53.rangeOne case7Row_1188_ok)
            (Packed53.rangeOne case7Row_1189_ok)))
        (Packed53.rangeSplit 1191
          (Packed53.rangeOne case7Row_1190_ok)
          (Packed53.rangeSplit 1192
            (Packed53.rangeOne case7Row_1191_ok)
            (Packed53.rangeOne case7Row_1192_ok))))))

end Conjectures.Erdos.P931
