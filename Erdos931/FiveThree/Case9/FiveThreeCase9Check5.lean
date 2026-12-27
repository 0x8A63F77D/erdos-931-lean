module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_225 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 225 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_225_bind : case9MRow_225 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 225 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_225_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 225 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_225_ok : checkLimbsB 32 4294967296 1009 1919 225 0 (spComb 0 case9MRow_225 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_226 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 226 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_226_bind : case9MRow_226 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 226 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_226_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 226 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_226_ok : checkLimbsB 32 4294967296 1009 1919 226 0 (spComb 0 case9MRow_226 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_227 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 227 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_227_bind : case9MRow_227 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 227 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_227_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 227 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_227_ok : checkLimbsB 32 4294967296 1009 1919 227 0 (spComb 0 case9MRow_227 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_228 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 228 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_228_bind : case9MRow_228 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 228 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_228_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 228 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_228_ok : checkLimbsB 32 4294967296 1009 1919 228 0 (spComb 0 case9MRow_228 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_229 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 229 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_229_bind : case9MRow_229 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 229 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_229_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 229 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_229_ok : checkLimbsB 32 4294967296 1009 1919 229 0 (spComb 0 case9MRow_229 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_230 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 230 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_230_bind : case9MRow_230 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 230 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_230_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 230 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_230_ok : checkLimbsB 32 4294967296 1009 1919 230 0 (spComb 0 case9MRow_230 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_231 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 231 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_231_bind : case9MRow_231 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 231 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_231_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 231 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_231_ok : checkLimbsB 32 4294967296 1009 1919 231 0 (spComb 0 case9MRow_231 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_232 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 232 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_232_bind : case9MRow_232 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 232 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_232_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 232 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_232_ok : checkLimbsB 32 4294967296 1009 1919 232 0 (spComb 0 case9MRow_232 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_233 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 233 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_233_bind : case9MRow_233 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 233 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_233_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 233 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_233_ok : checkLimbsB 32 4294967296 1009 1919 233 0 (spComb 0 case9MRow_233 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_234 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 234 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_234_bind : case9MRow_234 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 234 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_234_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 234 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_234_ok : checkLimbsB 32 4294967296 1009 1919 234 0 (spComb 0 case9MRow_234 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_235 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 235 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_235_bind : case9MRow_235 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 235 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_235_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 235 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_235_ok : checkLimbsB 32 4294967296 1009 1919 235 0 (spComb 0 case9MRow_235 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_236 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 236 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_236_bind : case9MRow_236 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 236 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_236_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 236 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_236_ok : checkLimbsB 32 4294967296 1009 1919 236 0 (spComb 0 case9MRow_236 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_237 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 237 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_237_bind : case9MRow_237 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 237 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_237_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 237 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_237_ok : checkLimbsB 32 4294967296 1009 1919 237 0 (spComb 0 case9MRow_237 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_238 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 238 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_238_bind : case9MRow_238 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 238 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_238_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 238 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_238_ok : checkLimbsB 32 4294967296 1009 1919 238 0 (spComb 0 case9MRow_238 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_239 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 239 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_239_bind : case9MRow_239 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 239 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_239_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 239 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_239_ok : checkLimbsB 32 4294967296 1009 1919 239 0 (spComb 0 case9MRow_239 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_240 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 240 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_240_bind : case9MRow_240 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 240 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_240_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 240 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_240_ok : checkLimbsB 32 4294967296 1009 1919 240 0 (spComb 0 case9MRow_240 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_241 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 241 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_241_bind : case9MRow_241 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 241 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_241_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 241 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_241_ok : checkLimbsB 32 4294967296 1009 1919 241 0 (spComb 0 case9MRow_241 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_242 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 242 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_242_bind : case9MRow_242 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 242 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_242_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 242 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_242_ok : checkLimbsB 32 4294967296 1009 1919 242 0 (spComb 0 case9MRow_242 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_243 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 243 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_243_bind : case9MRow_243 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 243 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_243_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 243 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_243_ok : checkLimbsB 32 4294967296 1009 1919 243 0 (spComb 0 case9MRow_243 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_244 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 244 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_244_bind : case9MRow_244 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 244 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_244_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 244 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_244_ok : checkLimbsB 32 4294967296 1009 1919 244 0 (spComb 0 case9MRow_244 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_245 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 245 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_245_bind : case9MRow_245 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 245 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_245_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 245 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_245_ok : checkLimbsB 32 4294967296 1009 1919 245 0 (spComb 0 case9MRow_245 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_246 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 246 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_246_bind : case9MRow_246 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 246 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_246_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 246 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_246_ok : checkLimbsB 32 4294967296 1009 1919 246 0 (spComb 0 case9MRow_246 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_247 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 247 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_247_bind : case9MRow_247 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 247 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_247_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 247 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_247_ok : checkLimbsB 32 4294967296 1009 1919 247 0 (spComb 0 case9MRow_247 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_248 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 248 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_248_bind : case9MRow_248 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 248 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_248_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 248 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_248_ok : checkLimbsB 32 4294967296 1009 1919 248 0 (spComb 0 case9MRow_248 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_249 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 249 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_249_bind : case9MRow_249 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 249 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_249_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 249 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_249_ok : checkLimbsB 32 4294967296 1009 1919 249 0 (spComb 0 case9MRow_249 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_250 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 250 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_250_bind : case9MRow_250 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 250 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_250_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 250 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_250_ok : checkLimbsB 32 4294967296 1009 1919 250 0 (spComb 0 case9MRow_250 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_251 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 251 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_251_bind : case9MRow_251 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 251 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_251_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 251 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_251_ok : checkLimbsB 32 4294967296 1009 1919 251 0 (spComb 0 case9MRow_251 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_252 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 252 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_252_bind : case9MRow_252 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 252 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_252_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 252 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_252_ok : checkLimbsB 32 4294967296 1009 1919 252 0 (spComb 0 case9MRow_252 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_253 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 253 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_253_bind : case9MRow_253 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 253 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_253_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 253 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_253_ok : checkLimbsB 32 4294967296 1009 1919 253 0 (spComb 0 case9MRow_253 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_254 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 254 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_254_bind : case9MRow_254 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 254 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_254_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 254 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_254_ok : checkLimbsB 32 4294967296 1009 1919 254 0 (spComb 0 case9MRow_254 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_255 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 255 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_255_bind : case9MRow_255 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 255 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_255_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 255 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_255_ok : checkLimbsB 32 4294967296 1009 1919 255 0 (spComb 0 case9MRow_255 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_256 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 256 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_256_bind : case9MRow_256 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 256 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_256_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 256 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_256_ok : checkLimbsB 32 4294967296 1009 1919 256 0 (spComb 0 case9MRow_256 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_257 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 257 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_257_bind : case9MRow_257 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 257 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_257_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 257 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_257_ok : checkLimbsB 32 4294967296 1009 1919 257 0 (spComb 0 case9MRow_257 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_258 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 258 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_258_bind : case9MRow_258 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 258 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_258_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 258 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_258_ok : checkLimbsB 32 4294967296 1009 1919 258 0 (spComb 0 case9MRow_258 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_259 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 259 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_259_bind : case9MRow_259 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 259 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_259_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 259 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_259_ok : checkLimbsB 32 4294967296 1009 1919 259 0 (spComb 0 case9MRow_259 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_260 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 260 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_260_bind : case9MRow_260 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 260 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_260_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 260 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_260_ok : checkLimbsB 32 4294967296 1009 1919 260 0 (spComb 0 case9MRow_260 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_261 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 261 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_261_bind : case9MRow_261 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 261 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_261_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 261 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_261_ok : checkLimbsB 32 4294967296 1009 1919 261 0 (spComb 0 case9MRow_261 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_262 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 262 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_262_bind : case9MRow_262 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 262 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_262_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 262 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_262_ok : checkLimbsB 32 4294967296 1009 1919 262 0 (spComb 0 case9MRow_262 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_263 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 263 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_263_bind : case9MRow_263 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 263 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_263_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 263 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_263_ok : checkLimbsB 32 4294967296 1009 1919 263 0 (spComb 0 case9MRow_263 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_264 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 264 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_264_bind : case9MRow_264 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 264 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_264_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 264 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_264_ok : checkLimbsB 32 4294967296 1009 1919 264 0 (spComb 0 case9MRow_264 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_265 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 265 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_265_bind : case9MRow_265 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 265 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_265_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 265 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_265_ok : checkLimbsB 32 4294967296 1009 1919 265 0 (spComb 0 case9MRow_265 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_266 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 266 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_266_bind : case9MRow_266 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 266 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_266_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 266 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_266_ok : checkLimbsB 32 4294967296 1009 1919 266 0 (spComb 0 case9MRow_266 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_267 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 267 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_267_bind : case9MRow_267 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 267 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_267_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 267 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_267_ok : checkLimbsB 32 4294967296 1009 1919 267 0 (spComb 0 case9MRow_267 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_268 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 268 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_268_bind : case9MRow_268 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 268 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_268_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 268 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_268_ok : checkLimbsB 32 4294967296 1009 1919 268 0 (spComb 0 case9MRow_268 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_269 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 269 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_269_bind : case9MRow_269 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 269 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_269_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 269 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_269_ok : checkLimbsB 32 4294967296 1009 1919 269 0 (spComb 0 case9MRow_269 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
