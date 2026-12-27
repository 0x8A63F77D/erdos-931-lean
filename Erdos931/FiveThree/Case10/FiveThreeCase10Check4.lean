module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case10.FiveThreeCase10NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case10MRow_240 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 240 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_240_bind : case10MRow_240 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 240 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_240_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 240 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_240_ok : checkLimbsB 32 4294967296 1009 1017 240 0 (spComb 0 case10MRow_240 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_241 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 241 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_241_bind : case10MRow_241 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 241 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_241_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 241 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_241_ok : checkLimbsB 32 4294967296 1009 1017 241 0 (spComb 0 case10MRow_241 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_242 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 242 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_242_bind : case10MRow_242 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 242 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_242_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 242 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_242_ok : checkLimbsB 32 4294967296 1009 1017 242 0 (spComb 0 case10MRow_242 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_243 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 243 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_243_bind : case10MRow_243 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 243 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_243_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 243 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_243_ok : checkLimbsB 32 4294967296 1009 1017 243 0 (spComb 0 case10MRow_243 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_244 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 244 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_244_bind : case10MRow_244 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 244 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_244_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 244 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_244_ok : checkLimbsB 32 4294967296 1009 1017 244 0 (spComb 0 case10MRow_244 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_245 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 245 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_245_bind : case10MRow_245 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 245 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_245_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 245 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_245_ok : checkLimbsB 32 4294967296 1009 1017 245 0 (spComb 0 case10MRow_245 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_246 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 246 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_246_bind : case10MRow_246 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 246 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_246_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 246 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_246_ok : checkLimbsB 32 4294967296 1009 1017 246 0 (spComb 0 case10MRow_246 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_247 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 247 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_247_bind : case10MRow_247 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 247 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_247_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 247 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_247_ok : checkLimbsB 32 4294967296 1009 1017 247 0 (spComb 0 case10MRow_247 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_248 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 248 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_248_bind : case10MRow_248 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 248 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_248_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 248 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_248_ok : checkLimbsB 32 4294967296 1009 1017 248 0 (spComb 0 case10MRow_248 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_249 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 249 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_249_bind : case10MRow_249 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 249 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_249_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 249 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_249_ok : checkLimbsB 32 4294967296 1009 1017 249 0 (spComb 0 case10MRow_249 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_250 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 250 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_250_bind : case10MRow_250 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 250 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_250_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 250 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_250_ok : checkLimbsB 32 4294967296 1009 1017 250 0 (spComb 0 case10MRow_250 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_251 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 251 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_251_bind : case10MRow_251 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 251 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_251_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 251 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_251_ok : checkLimbsB 32 4294967296 1009 1017 251 0 (spComb 0 case10MRow_251 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_252 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 252 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_252_bind : case10MRow_252 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 252 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_252_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 252 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_252_ok : checkLimbsB 32 4294967296 1009 1017 252 0 (spComb 0 case10MRow_252 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_253 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 253 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_253_bind : case10MRow_253 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 253 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_253_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 253 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_253_ok : checkLimbsB 32 4294967296 1009 1017 253 0 (spComb 0 case10MRow_253 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_254 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 254 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_254_bind : case10MRow_254 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 254 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_254_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 254 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_254_ok : checkLimbsB 32 4294967296 1009 1017 254 0 (spComb 0 case10MRow_254 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_255 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 255 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_255_bind : case10MRow_255 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 255 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_255_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 255 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_255_ok : checkLimbsB 32 4294967296 1009 1017 255 0 (spComb 0 case10MRow_255 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_256 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 256 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_256_bind : case10MRow_256 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 256 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_256_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 256 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_256_ok : checkLimbsB 32 4294967296 1009 1017 256 0 (spComb 0 case10MRow_256 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_257 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 257 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_257_bind : case10MRow_257 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 257 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_257_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 257 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_257_ok : checkLimbsB 32 4294967296 1009 1017 257 0 (spComb 0 case10MRow_257 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_258 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 258 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_258_bind : case10MRow_258 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 258 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_258_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 258 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_258_ok : checkLimbsB 32 4294967296 1009 1017 258 0 (spComb 0 case10MRow_258 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_259 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 259 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_259_bind : case10MRow_259 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 259 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_259_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 259 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_259_ok : checkLimbsB 32 4294967296 1009 1017 259 0 (spComb 0 case10MRow_259 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_260 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 260 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_260_bind : case10MRow_260 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 260 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_260_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 260 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_260_ok : checkLimbsB 32 4294967296 1009 1017 260 0 (spComb 0 case10MRow_260 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_261 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 261 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_261_bind : case10MRow_261 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 261 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_261_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 261 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_261_ok : checkLimbsB 32 4294967296 1009 1017 261 0 (spComb 0 case10MRow_261 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_262 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 262 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_262_bind : case10MRow_262 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 262 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_262_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 262 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_262_ok : checkLimbsB 32 4294967296 1009 1017 262 0 (spComb 0 case10MRow_262 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_263 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 263 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_263_bind : case10MRow_263 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 263 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_263_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 263 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_263_ok : checkLimbsB 32 4294967296 1009 1017 263 0 (spComb 0 case10MRow_263 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_264 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 264 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_264_bind : case10MRow_264 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 264 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_264_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 264 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_264_ok : checkLimbsB 32 4294967296 1009 1017 264 0 (spComb 0 case10MRow_264 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_265 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 265 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_265_bind : case10MRow_265 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 265 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_265_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 265 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_265_ok : checkLimbsB 32 4294967296 1009 1017 265 0 (spComb 0 case10MRow_265 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_266 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 266 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_266_bind : case10MRow_266 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 266 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_266_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 266 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_266_ok : checkLimbsB 32 4294967296 1009 1017 266 0 (spComb 0 case10MRow_266 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_267 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 267 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_267_bind : case10MRow_267 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 267 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_267_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 267 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_267_ok : checkLimbsB 32 4294967296 1009 1017 267 0 (spComb 0 case10MRow_267 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_268 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 268 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_268_bind : case10MRow_268 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 268 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_268_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 268 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_268_ok : checkLimbsB 32 4294967296 1009 1017 268 0 (spComb 0 case10MRow_268 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_269 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 269 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_269_bind : case10MRow_269 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 269 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_269_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 269 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_269_ok : checkLimbsB 32 4294967296 1009 1017 269 0 (spComb 0 case10MRow_269 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_270 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_270_bind : case10MRow_270 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_270_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 270 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_270_ok : checkLimbsB 32 4294967296 1009 1017 270 0 (spComb 0 case10MRow_270 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_271 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_271_bind : case10MRow_271 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_271_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 271 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_271_ok : checkLimbsB 32 4294967296 1009 1017 271 0 (spComb 0 case10MRow_271 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_272 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_272_bind : case10MRow_272 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_272_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 272 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_272_ok : checkLimbsB 32 4294967296 1009 1017 272 0 (spComb 0 case10MRow_272 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_273 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_273_bind : case10MRow_273 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_273_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 273 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_273_ok : checkLimbsB 32 4294967296 1009 1017 273 0 (spComb 0 case10MRow_273 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_274 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_274_bind : case10MRow_274 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_274_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 274 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_274_ok : checkLimbsB 32 4294967296 1009 1017 274 0 (spComb 0 case10MRow_274 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_275 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_275_bind : case10MRow_275 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_275_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 275 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_275_ok : checkLimbsB 32 4294967296 1009 1017 275 0 (spComb 0 case10MRow_275 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_276 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_276_bind : case10MRow_276 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_276_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 276 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_276_ok : checkLimbsB 32 4294967296 1009 1017 276 0 (spComb 0 case10MRow_276 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_277 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_277_bind : case10MRow_277 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_277_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 277 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_277_ok : checkLimbsB 32 4294967296 1009 1017 277 0 (spComb 0 case10MRow_277 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_278 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_278_bind : case10MRow_278 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_278_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 278 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_278_ok : checkLimbsB 32 4294967296 1009 1017 278 0 (spComb 0 case10MRow_278 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_279 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_279_bind : case10MRow_279 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_279_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 279 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_279_ok : checkLimbsB 32 4294967296 1009 1017 279 0 (spComb 0 case10MRow_279 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_280 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_280_bind : case10MRow_280 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_280_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 280 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_280_ok : checkLimbsB 32 4294967296 1009 1017 280 0 (spComb 0 case10MRow_280 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_281 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_281_bind : case10MRow_281 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_281_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 281 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_281_ok : checkLimbsB 32 4294967296 1009 1017 281 0 (spComb 0 case10MRow_281 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_282 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_282_bind : case10MRow_282 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_282_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 282 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_282_ok : checkLimbsB 32 4294967296 1009 1017 282 0 (spComb 0 case10MRow_282 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_283 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_283_bind : case10MRow_283 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_283_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 283 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_283_ok : checkLimbsB 32 4294967296 1009 1017 283 0 (spComb 0 case10MRow_283 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_284 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_284_bind : case10MRow_284 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_284_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 284 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_284_ok : checkLimbsB 32 4294967296 1009 1017 284 0 (spComb 0 case10MRow_284 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_285 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_285_bind : case10MRow_285 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_285_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 285 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_285_ok : checkLimbsB 32 4294967296 1009 1017 285 0 (spComb 0 case10MRow_285 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_286 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_286_bind : case10MRow_286 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_286_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 286 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_286_ok : checkLimbsB 32 4294967296 1009 1017 286 0 (spComb 0 case10MRow_286 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_287 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_287_bind : case10MRow_287 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_287_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 287 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_287_ok : checkLimbsB 32 4294967296 1009 1017 287 0 (spComb 0 case10MRow_287 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_288 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_288_bind : case10MRow_288 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_288_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 288 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_288_ok : checkLimbsB 32 4294967296 1009 1017 288 0 (spComb 0 case10MRow_288 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_289 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_289_bind : case10MRow_289 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_289_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 289 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_289_ok : checkLimbsB 32 4294967296 1009 1017 289 0 (spComb 0 case10MRow_289 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_290 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_290_bind : case10MRow_290 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_290_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 290 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_290_ok : checkLimbsB 32 4294967296 1009 1017 290 0 (spComb 0 case10MRow_290 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_291 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_291_bind : case10MRow_291 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_291_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 291 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_291_ok : checkLimbsB 32 4294967296 1009 1017 291 0 (spComb 0 case10MRow_291 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_292 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_292_bind : case10MRow_292 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_292_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 292 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_292_ok : checkLimbsB 32 4294967296 1009 1017 292 0 (spComb 0 case10MRow_292 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_293 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_293_bind : case10MRow_293 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_293_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 293 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_293_ok : checkLimbsB 32 4294967296 1009 1017 293 0 (spComb 0 case10MRow_293 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_294 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_294_bind : case10MRow_294 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_294_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 294 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_294_ok : checkLimbsB 32 4294967296 1009 1017 294 0 (spComb 0 case10MRow_294 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_295 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_295_bind : case10MRow_295 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_295_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 295 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_295_ok : checkLimbsB 32 4294967296 1009 1017 295 0 (spComb 0 case10MRow_295 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_296 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_296_bind : case10MRow_296 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_296_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 296 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_296_ok : checkLimbsB 32 4294967296 1009 1017 296 0 (spComb 0 case10MRow_296 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_297 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_297_bind : case10MRow_297 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_297_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 297 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_297_ok : checkLimbsB 32 4294967296 1009 1017 297 0 (spComb 0 case10MRow_297 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_298 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_298_bind : case10MRow_298 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_298_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 298 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_298_ok : checkLimbsB 32 4294967296 1009 1017 298 0 (spComb 0 case10MRow_298 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_299 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_299_bind : case10MRow_299 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_299_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 299 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_299_ok : checkLimbsB 32 4294967296 1009 1017 299 0 (spComb 0 case10MRow_299 case10NPacked) = true := case10Product (by decide +kernel)

end Conjectures.Erdos.P931
