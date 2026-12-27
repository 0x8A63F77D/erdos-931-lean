module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case3.FiveThreeCase3NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case3MRow_225 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 225 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_225_bind : case3MRow_225 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 225 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_225_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 225 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_225_ok : checkLimbsB 32 4294967296 1009 1649 225 0 (spComb 0 case3MRow_225 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_226 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 226 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_226_bind : case3MRow_226 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 226 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_226_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 226 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_226_ok : checkLimbsB 32 4294967296 1009 1649 226 0 (spComb 0 case3MRow_226 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_227 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 227 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_227_bind : case3MRow_227 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 227 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_227_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 227 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_227_ok : checkLimbsB 32 4294967296 1009 1649 227 0 (spComb 0 case3MRow_227 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_228 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 228 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_228_bind : case3MRow_228 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 228 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_228_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 228 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_228_ok : checkLimbsB 32 4294967296 1009 1649 228 0 (spComb 0 case3MRow_228 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_229 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 229 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_229_bind : case3MRow_229 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 229 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_229_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 229 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_229_ok : checkLimbsB 32 4294967296 1009 1649 229 0 (spComb 0 case3MRow_229 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_230 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 230 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_230_bind : case3MRow_230 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 230 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_230_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 230 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_230_ok : checkLimbsB 32 4294967296 1009 1649 230 0 (spComb 0 case3MRow_230 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_231 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 231 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_231_bind : case3MRow_231 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 231 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_231_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 231 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_231_ok : checkLimbsB 32 4294967296 1009 1649 231 0 (spComb 0 case3MRow_231 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_232 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 232 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_232_bind : case3MRow_232 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 232 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_232_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 232 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_232_ok : checkLimbsB 32 4294967296 1009 1649 232 0 (spComb 0 case3MRow_232 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_233 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 233 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_233_bind : case3MRow_233 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 233 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_233_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 233 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_233_ok : checkLimbsB 32 4294967296 1009 1649 233 0 (spComb 0 case3MRow_233 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_234 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 234 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_234_bind : case3MRow_234 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 234 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_234_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 234 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_234_ok : checkLimbsB 32 4294967296 1009 1649 234 0 (spComb 0 case3MRow_234 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_235 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 235 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_235_bind : case3MRow_235 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 235 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_235_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 235 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_235_ok : checkLimbsB 32 4294967296 1009 1649 235 0 (spComb 0 case3MRow_235 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_236 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 236 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_236_bind : case3MRow_236 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 236 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_236_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 236 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_236_ok : checkLimbsB 32 4294967296 1009 1649 236 0 (spComb 0 case3MRow_236 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_237 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 237 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_237_bind : case3MRow_237 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 237 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_237_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 237 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_237_ok : checkLimbsB 32 4294967296 1009 1649 237 0 (spComb 0 case3MRow_237 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_238 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 238 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_238_bind : case3MRow_238 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 238 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_238_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 238 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_238_ok : checkLimbsB 32 4294967296 1009 1649 238 0 (spComb 0 case3MRow_238 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_239 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 239 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_239_bind : case3MRow_239 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 239 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_239_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 239 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_239_ok : checkLimbsB 32 4294967296 1009 1649 239 0 (spComb 0 case3MRow_239 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_240 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 240 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_240_bind : case3MRow_240 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 240 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_240_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 240 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_240_ok : checkLimbsB 32 4294967296 1009 1649 240 0 (spComb 0 case3MRow_240 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_241 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 241 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_241_bind : case3MRow_241 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 241 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_241_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 241 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_241_ok : checkLimbsB 32 4294967296 1009 1649 241 0 (spComb 0 case3MRow_241 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_242 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 242 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_242_bind : case3MRow_242 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 242 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_242_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 242 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_242_ok : checkLimbsB 32 4294967296 1009 1649 242 0 (spComb 0 case3MRow_242 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_243 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 243 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_243_bind : case3MRow_243 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 243 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_243_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 243 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_243_ok : checkLimbsB 32 4294967296 1009 1649 243 0 (spComb 0 case3MRow_243 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_244 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 244 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_244_bind : case3MRow_244 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 244 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_244_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 244 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_244_ok : checkLimbsB 32 4294967296 1009 1649 244 0 (spComb 0 case3MRow_244 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_245 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 245 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_245_bind : case3MRow_245 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 245 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_245_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 245 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_245_ok : checkLimbsB 32 4294967296 1009 1649 245 0 (spComb 0 case3MRow_245 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_246 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 246 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_246_bind : case3MRow_246 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 246 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_246_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 246 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_246_ok : checkLimbsB 32 4294967296 1009 1649 246 0 (spComb 0 case3MRow_246 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_247 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 247 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_247_bind : case3MRow_247 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 247 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_247_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 247 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_247_ok : checkLimbsB 32 4294967296 1009 1649 247 0 (spComb 0 case3MRow_247 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_248 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 248 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_248_bind : case3MRow_248 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 248 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_248_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 248 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_248_ok : checkLimbsB 32 4294967296 1009 1649 248 0 (spComb 0 case3MRow_248 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_249 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 249 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_249_bind : case3MRow_249 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 249 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_249_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 249 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_249_ok : checkLimbsB 32 4294967296 1009 1649 249 0 (spComb 0 case3MRow_249 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_250 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 250 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_250_bind : case3MRow_250 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 250 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_250_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 250 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_250_ok : checkLimbsB 32 4294967296 1009 1649 250 0 (spComb 0 case3MRow_250 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_251 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 251 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_251_bind : case3MRow_251 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 251 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_251_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 251 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_251_ok : checkLimbsB 32 4294967296 1009 1649 251 0 (spComb 0 case3MRow_251 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_252 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 252 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_252_bind : case3MRow_252 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 252 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_252_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 252 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_252_ok : checkLimbsB 32 4294967296 1009 1649 252 0 (spComb 0 case3MRow_252 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_253 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 253 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_253_bind : case3MRow_253 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 253 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_253_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 253 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_253_ok : checkLimbsB 32 4294967296 1009 1649 253 0 (spComb 0 case3MRow_253 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_254 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 254 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_254_bind : case3MRow_254 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 254 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_254_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 254 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_254_ok : checkLimbsB 32 4294967296 1009 1649 254 0 (spComb 0 case3MRow_254 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_255 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 255 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_255_bind : case3MRow_255 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 255 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_255_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 255 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_255_ok : checkLimbsB 32 4294967296 1009 1649 255 0 (spComb 0 case3MRow_255 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_256 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 256 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_256_bind : case3MRow_256 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 256 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_256_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 256 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_256_ok : checkLimbsB 32 4294967296 1009 1649 256 0 (spComb 0 case3MRow_256 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_257 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 257 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_257_bind : case3MRow_257 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 257 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_257_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 257 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_257_ok : checkLimbsB 32 4294967296 1009 1649 257 0 (spComb 0 case3MRow_257 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_258 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 258 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_258_bind : case3MRow_258 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 258 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_258_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 258 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_258_ok : checkLimbsB 32 4294967296 1009 1649 258 0 (spComb 0 case3MRow_258 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_259 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 259 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_259_bind : case3MRow_259 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 259 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_259_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 259 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_259_ok : checkLimbsB 32 4294967296 1009 1649 259 0 (spComb 0 case3MRow_259 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_260 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 260 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_260_bind : case3MRow_260 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 260 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_260_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 260 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_260_ok : checkLimbsB 32 4294967296 1009 1649 260 0 (spComb 0 case3MRow_260 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_261 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 261 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_261_bind : case3MRow_261 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 261 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_261_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 261 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_261_ok : checkLimbsB 32 4294967296 1009 1649 261 0 (spComb 0 case3MRow_261 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_262 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 262 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_262_bind : case3MRow_262 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 262 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_262_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 262 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_262_ok : checkLimbsB 32 4294967296 1009 1649 262 0 (spComb 0 case3MRow_262 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_263 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 263 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_263_bind : case3MRow_263 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 263 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_263_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 263 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_263_ok : checkLimbsB 32 4294967296 1009 1649 263 0 (spComb 0 case3MRow_263 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_264 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 264 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_264_bind : case3MRow_264 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 264 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_264_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 264 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_264_ok : checkLimbsB 32 4294967296 1009 1649 264 0 (spComb 0 case3MRow_264 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_265 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 265 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_265_bind : case3MRow_265 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 265 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_265_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 265 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_265_ok : checkLimbsB 32 4294967296 1009 1649 265 0 (spComb 0 case3MRow_265 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_266 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 266 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_266_bind : case3MRow_266 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 266 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_266_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 266 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_266_ok : checkLimbsB 32 4294967296 1009 1649 266 0 (spComb 0 case3MRow_266 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_267 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 267 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_267_bind : case3MRow_267 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 267 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_267_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 267 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_267_ok : checkLimbsB 32 4294967296 1009 1649 267 0 (spComb 0 case3MRow_267 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_268 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 268 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_268_bind : case3MRow_268 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 268 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_268_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 268 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_268_ok : checkLimbsB 32 4294967296 1009 1649 268 0 (spComb 0 case3MRow_268 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRow_269 : List ℕ := case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 269 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case3MRow_269_bind : case3MRow_269 = case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD 269 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case3NBound_269_ok : checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD 269 0) = true := Packed53.bound_at case3InverseBounds case3NPacked_length (by decide)
theorem case3Row_269_ok : checkLimbsB 32 4294967296 1009 1649 269 0 (spComb 0 case3MRow_269 case3NPacked) = true := case3Product (by decide +kernel)

def case3MRows_5 : List (List ℕ) := [
  case3MRow_225, case3MRow_226, case3MRow_227, case3MRow_228, case3MRow_229, case3MRow_230, case3MRow_231, case3MRow_232,
  case3MRow_233, case3MRow_234, case3MRow_235, case3MRow_236, case3MRow_237, case3MRow_238, case3MRow_239, case3MRow_240,
  case3MRow_241, case3MRow_242, case3MRow_243, case3MRow_244, case3MRow_245, case3MRow_246, case3MRow_247, case3MRow_248,
  case3MRow_249, case3MRow_250, case3MRow_251, case3MRow_252, case3MRow_253, case3MRow_254, case3MRow_255, case3MRow_256,
  case3MRow_257, case3MRow_258, case3MRow_259, case3MRow_260, case3MRow_261, case3MRow_262, case3MRow_263, case3MRow_264,
  case3MRow_265, case3MRow_266, case3MRow_267, case3MRow_268, case3MRow_269
]
theorem case3MRows_5_len : case3MRows_5.length = 45 := by simp only [case3MRows_5, List.length_cons, List.length_nil]

theorem case3NBound_c5 (i : ℕ) (h1 : 225 ≤ i) (h2 : i < 270) :
    checkLimbBoundB 32 4294967296 1009 1649 (case3NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 247
    (Packed53.rangeSplit 236
      (Packed53.rangeSplit 230
        (Packed53.rangeSplit 227
          (Packed53.rangeSplit 226
            (Packed53.rangeOne case3NBound_225_ok)
            (Packed53.rangeOne case3NBound_226_ok))
          (Packed53.rangeSplit 228
            (Packed53.rangeOne case3NBound_227_ok)
            (Packed53.rangeSplit 229
              (Packed53.rangeOne case3NBound_228_ok)
              (Packed53.rangeOne case3NBound_229_ok))))
        (Packed53.rangeSplit 233
          (Packed53.rangeSplit 231
            (Packed53.rangeOne case3NBound_230_ok)
            (Packed53.rangeSplit 232
              (Packed53.rangeOne case3NBound_231_ok)
              (Packed53.rangeOne case3NBound_232_ok)))
          (Packed53.rangeSplit 234
            (Packed53.rangeOne case3NBound_233_ok)
            (Packed53.rangeSplit 235
              (Packed53.rangeOne case3NBound_234_ok)
              (Packed53.rangeOne case3NBound_235_ok)))))
      (Packed53.rangeSplit 241
        (Packed53.rangeSplit 238
          (Packed53.rangeSplit 237
            (Packed53.rangeOne case3NBound_236_ok)
            (Packed53.rangeOne case3NBound_237_ok))
          (Packed53.rangeSplit 239
            (Packed53.rangeOne case3NBound_238_ok)
            (Packed53.rangeSplit 240
              (Packed53.rangeOne case3NBound_239_ok)
              (Packed53.rangeOne case3NBound_240_ok))))
        (Packed53.rangeSplit 244
          (Packed53.rangeSplit 242
            (Packed53.rangeOne case3NBound_241_ok)
            (Packed53.rangeSplit 243
              (Packed53.rangeOne case3NBound_242_ok)
              (Packed53.rangeOne case3NBound_243_ok)))
          (Packed53.rangeSplit 245
            (Packed53.rangeOne case3NBound_244_ok)
            (Packed53.rangeSplit 246
              (Packed53.rangeOne case3NBound_245_ok)
              (Packed53.rangeOne case3NBound_246_ok))))))
    (Packed53.rangeSplit 258
      (Packed53.rangeSplit 252
        (Packed53.rangeSplit 249
          (Packed53.rangeSplit 248
            (Packed53.rangeOne case3NBound_247_ok)
            (Packed53.rangeOne case3NBound_248_ok))
          (Packed53.rangeSplit 250
            (Packed53.rangeOne case3NBound_249_ok)
            (Packed53.rangeSplit 251
              (Packed53.rangeOne case3NBound_250_ok)
              (Packed53.rangeOne case3NBound_251_ok))))
        (Packed53.rangeSplit 255
          (Packed53.rangeSplit 253
            (Packed53.rangeOne case3NBound_252_ok)
            (Packed53.rangeSplit 254
              (Packed53.rangeOne case3NBound_253_ok)
              (Packed53.rangeOne case3NBound_254_ok)))
          (Packed53.rangeSplit 256
            (Packed53.rangeOne case3NBound_255_ok)
            (Packed53.rangeSplit 257
              (Packed53.rangeOne case3NBound_256_ok)
              (Packed53.rangeOne case3NBound_257_ok)))))
      (Packed53.rangeSplit 264
        (Packed53.rangeSplit 261
          (Packed53.rangeSplit 259
            (Packed53.rangeOne case3NBound_258_ok)
            (Packed53.rangeSplit 260
              (Packed53.rangeOne case3NBound_259_ok)
              (Packed53.rangeOne case3NBound_260_ok)))
          (Packed53.rangeSplit 262
            (Packed53.rangeOne case3NBound_261_ok)
            (Packed53.rangeSplit 263
              (Packed53.rangeOne case3NBound_262_ok)
              (Packed53.rangeOne case3NBound_263_ok))))
        (Packed53.rangeSplit 267
          (Packed53.rangeSplit 265
            (Packed53.rangeOne case3NBound_264_ok)
            (Packed53.rangeSplit 266
              (Packed53.rangeOne case3NBound_265_ok)
              (Packed53.rangeOne case3NBound_266_ok)))
          (Packed53.rangeSplit 268
            (Packed53.rangeOne case3NBound_267_ok)
            (Packed53.rangeSplit 269
              (Packed53.rangeOne case3NBound_268_ok)
              (Packed53.rangeOne case3NBound_269_ok)))))))

theorem case3MRow_bind_c5 (i : ℕ) (h1 : 225 ≤ i) (h2 : i < 270) :
    case3MRows_5.getD (i - 225) [] =
      case3PivLow.map (entryMod53 1009 21 9 (case3Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 247
    (Packed53.rangeSplit 236
      (Packed53.rangeSplit 230
        (Packed53.rangeSplit 227
          (Packed53.rangeSplit 226
            (Packed53.rangeOne case3MRow_225_bind)
            (Packed53.rangeOne case3MRow_226_bind))
          (Packed53.rangeSplit 228
            (Packed53.rangeOne case3MRow_227_bind)
            (Packed53.rangeSplit 229
              (Packed53.rangeOne case3MRow_228_bind)
              (Packed53.rangeOne case3MRow_229_bind))))
        (Packed53.rangeSplit 233
          (Packed53.rangeSplit 231
            (Packed53.rangeOne case3MRow_230_bind)
            (Packed53.rangeSplit 232
              (Packed53.rangeOne case3MRow_231_bind)
              (Packed53.rangeOne case3MRow_232_bind)))
          (Packed53.rangeSplit 234
            (Packed53.rangeOne case3MRow_233_bind)
            (Packed53.rangeSplit 235
              (Packed53.rangeOne case3MRow_234_bind)
              (Packed53.rangeOne case3MRow_235_bind)))))
      (Packed53.rangeSplit 241
        (Packed53.rangeSplit 238
          (Packed53.rangeSplit 237
            (Packed53.rangeOne case3MRow_236_bind)
            (Packed53.rangeOne case3MRow_237_bind))
          (Packed53.rangeSplit 239
            (Packed53.rangeOne case3MRow_238_bind)
            (Packed53.rangeSplit 240
              (Packed53.rangeOne case3MRow_239_bind)
              (Packed53.rangeOne case3MRow_240_bind))))
        (Packed53.rangeSplit 244
          (Packed53.rangeSplit 242
            (Packed53.rangeOne case3MRow_241_bind)
            (Packed53.rangeSplit 243
              (Packed53.rangeOne case3MRow_242_bind)
              (Packed53.rangeOne case3MRow_243_bind)))
          (Packed53.rangeSplit 245
            (Packed53.rangeOne case3MRow_244_bind)
            (Packed53.rangeSplit 246
              (Packed53.rangeOne case3MRow_245_bind)
              (Packed53.rangeOne case3MRow_246_bind))))))
    (Packed53.rangeSplit 258
      (Packed53.rangeSplit 252
        (Packed53.rangeSplit 249
          (Packed53.rangeSplit 248
            (Packed53.rangeOne case3MRow_247_bind)
            (Packed53.rangeOne case3MRow_248_bind))
          (Packed53.rangeSplit 250
            (Packed53.rangeOne case3MRow_249_bind)
            (Packed53.rangeSplit 251
              (Packed53.rangeOne case3MRow_250_bind)
              (Packed53.rangeOne case3MRow_251_bind))))
        (Packed53.rangeSplit 255
          (Packed53.rangeSplit 253
            (Packed53.rangeOne case3MRow_252_bind)
            (Packed53.rangeSplit 254
              (Packed53.rangeOne case3MRow_253_bind)
              (Packed53.rangeOne case3MRow_254_bind)))
          (Packed53.rangeSplit 256
            (Packed53.rangeOne case3MRow_255_bind)
            (Packed53.rangeSplit 257
              (Packed53.rangeOne case3MRow_256_bind)
              (Packed53.rangeOne case3MRow_257_bind)))))
      (Packed53.rangeSplit 264
        (Packed53.rangeSplit 261
          (Packed53.rangeSplit 259
            (Packed53.rangeOne case3MRow_258_bind)
            (Packed53.rangeSplit 260
              (Packed53.rangeOne case3MRow_259_bind)
              (Packed53.rangeOne case3MRow_260_bind)))
          (Packed53.rangeSplit 262
            (Packed53.rangeOne case3MRow_261_bind)
            (Packed53.rangeSplit 263
              (Packed53.rangeOne case3MRow_262_bind)
              (Packed53.rangeOne case3MRow_263_bind))))
        (Packed53.rangeSplit 267
          (Packed53.rangeSplit 265
            (Packed53.rangeOne case3MRow_264_bind)
            (Packed53.rangeSplit 266
              (Packed53.rangeOne case3MRow_265_bind)
              (Packed53.rangeOne case3MRow_266_bind)))
          (Packed53.rangeSplit 268
            (Packed53.rangeOne case3MRow_267_bind)
            (Packed53.rangeSplit 269
              (Packed53.rangeOne case3MRow_268_bind)
              (Packed53.rangeOne case3MRow_269_bind)))))))

theorem case3Row_ok_c5 (i : ℕ) (h1 : 225 ≤ i) (h2 : i < 270) :
    checkLimbsB 32 4294967296 1009 1649 i 0 (spComb 0 (case3MRows_5.getD (i - 225) []) case3NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 247
    (Packed53.rangeSplit 236
      (Packed53.rangeSplit 230
        (Packed53.rangeSplit 227
          (Packed53.rangeSplit 226
            (Packed53.rangeOne case3Row_225_ok)
            (Packed53.rangeOne case3Row_226_ok))
          (Packed53.rangeSplit 228
            (Packed53.rangeOne case3Row_227_ok)
            (Packed53.rangeSplit 229
              (Packed53.rangeOne case3Row_228_ok)
              (Packed53.rangeOne case3Row_229_ok))))
        (Packed53.rangeSplit 233
          (Packed53.rangeSplit 231
            (Packed53.rangeOne case3Row_230_ok)
            (Packed53.rangeSplit 232
              (Packed53.rangeOne case3Row_231_ok)
              (Packed53.rangeOne case3Row_232_ok)))
          (Packed53.rangeSplit 234
            (Packed53.rangeOne case3Row_233_ok)
            (Packed53.rangeSplit 235
              (Packed53.rangeOne case3Row_234_ok)
              (Packed53.rangeOne case3Row_235_ok)))))
      (Packed53.rangeSplit 241
        (Packed53.rangeSplit 238
          (Packed53.rangeSplit 237
            (Packed53.rangeOne case3Row_236_ok)
            (Packed53.rangeOne case3Row_237_ok))
          (Packed53.rangeSplit 239
            (Packed53.rangeOne case3Row_238_ok)
            (Packed53.rangeSplit 240
              (Packed53.rangeOne case3Row_239_ok)
              (Packed53.rangeOne case3Row_240_ok))))
        (Packed53.rangeSplit 244
          (Packed53.rangeSplit 242
            (Packed53.rangeOne case3Row_241_ok)
            (Packed53.rangeSplit 243
              (Packed53.rangeOne case3Row_242_ok)
              (Packed53.rangeOne case3Row_243_ok)))
          (Packed53.rangeSplit 245
            (Packed53.rangeOne case3Row_244_ok)
            (Packed53.rangeSplit 246
              (Packed53.rangeOne case3Row_245_ok)
              (Packed53.rangeOne case3Row_246_ok))))))
    (Packed53.rangeSplit 258
      (Packed53.rangeSplit 252
        (Packed53.rangeSplit 249
          (Packed53.rangeSplit 248
            (Packed53.rangeOne case3Row_247_ok)
            (Packed53.rangeOne case3Row_248_ok))
          (Packed53.rangeSplit 250
            (Packed53.rangeOne case3Row_249_ok)
            (Packed53.rangeSplit 251
              (Packed53.rangeOne case3Row_250_ok)
              (Packed53.rangeOne case3Row_251_ok))))
        (Packed53.rangeSplit 255
          (Packed53.rangeSplit 253
            (Packed53.rangeOne case3Row_252_ok)
            (Packed53.rangeSplit 254
              (Packed53.rangeOne case3Row_253_ok)
              (Packed53.rangeOne case3Row_254_ok)))
          (Packed53.rangeSplit 256
            (Packed53.rangeOne case3Row_255_ok)
            (Packed53.rangeSplit 257
              (Packed53.rangeOne case3Row_256_ok)
              (Packed53.rangeOne case3Row_257_ok)))))
      (Packed53.rangeSplit 264
        (Packed53.rangeSplit 261
          (Packed53.rangeSplit 259
            (Packed53.rangeOne case3Row_258_ok)
            (Packed53.rangeSplit 260
              (Packed53.rangeOne case3Row_259_ok)
              (Packed53.rangeOne case3Row_260_ok)))
          (Packed53.rangeSplit 262
            (Packed53.rangeOne case3Row_261_ok)
            (Packed53.rangeSplit 263
              (Packed53.rangeOne case3Row_262_ok)
              (Packed53.rangeOne case3Row_263_ok))))
        (Packed53.rangeSplit 267
          (Packed53.rangeSplit 265
            (Packed53.rangeOne case3Row_264_ok)
            (Packed53.rangeSplit 266
              (Packed53.rangeOne case3Row_265_ok)
              (Packed53.rangeOne case3Row_266_ok)))
          (Packed53.rangeSplit 268
            (Packed53.rangeOne case3Row_267_ok)
            (Packed53.rangeSplit 269
              (Packed53.rangeOne case3Row_268_ok)
              (Packed53.rangeOne case3Row_269_ok)))))))

end Conjectures.Erdos.P931
