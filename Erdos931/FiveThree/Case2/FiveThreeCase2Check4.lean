module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case2.FiveThreeCase2NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case2MRow_240 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 240 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_240_bind : case2MRow_240 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 240 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_240_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 240 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_240_ok : checkLimbsB 32 4294967296 1009 1050 240 0 (spComb 0 case2MRow_240 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_241 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 241 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_241_bind : case2MRow_241 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 241 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_241_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 241 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_241_ok : checkLimbsB 32 4294967296 1009 1050 241 0 (spComb 0 case2MRow_241 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_242 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 242 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_242_bind : case2MRow_242 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 242 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_242_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 242 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_242_ok : checkLimbsB 32 4294967296 1009 1050 242 0 (spComb 0 case2MRow_242 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_243 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 243 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_243_bind : case2MRow_243 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 243 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_243_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 243 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_243_ok : checkLimbsB 32 4294967296 1009 1050 243 0 (spComb 0 case2MRow_243 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_244 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 244 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_244_bind : case2MRow_244 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 244 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_244_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 244 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_244_ok : checkLimbsB 32 4294967296 1009 1050 244 0 (spComb 0 case2MRow_244 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_245 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 245 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_245_bind : case2MRow_245 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 245 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_245_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 245 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_245_ok : checkLimbsB 32 4294967296 1009 1050 245 0 (spComb 0 case2MRow_245 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_246 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 246 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_246_bind : case2MRow_246 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 246 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_246_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 246 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_246_ok : checkLimbsB 32 4294967296 1009 1050 246 0 (spComb 0 case2MRow_246 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_247 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 247 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_247_bind : case2MRow_247 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 247 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_247_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 247 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_247_ok : checkLimbsB 32 4294967296 1009 1050 247 0 (spComb 0 case2MRow_247 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_248 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 248 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_248_bind : case2MRow_248 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 248 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_248_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 248 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_248_ok : checkLimbsB 32 4294967296 1009 1050 248 0 (spComb 0 case2MRow_248 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_249 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 249 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_249_bind : case2MRow_249 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 249 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_249_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 249 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_249_ok : checkLimbsB 32 4294967296 1009 1050 249 0 (spComb 0 case2MRow_249 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_250 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 250 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_250_bind : case2MRow_250 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 250 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_250_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 250 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_250_ok : checkLimbsB 32 4294967296 1009 1050 250 0 (spComb 0 case2MRow_250 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_251 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 251 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_251_bind : case2MRow_251 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 251 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_251_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 251 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_251_ok : checkLimbsB 32 4294967296 1009 1050 251 0 (spComb 0 case2MRow_251 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_252 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 252 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_252_bind : case2MRow_252 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 252 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_252_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 252 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_252_ok : checkLimbsB 32 4294967296 1009 1050 252 0 (spComb 0 case2MRow_252 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_253 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 253 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_253_bind : case2MRow_253 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 253 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_253_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 253 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_253_ok : checkLimbsB 32 4294967296 1009 1050 253 0 (spComb 0 case2MRow_253 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_254 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 254 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_254_bind : case2MRow_254 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 254 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_254_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 254 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_254_ok : checkLimbsB 32 4294967296 1009 1050 254 0 (spComb 0 case2MRow_254 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_255 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 255 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_255_bind : case2MRow_255 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 255 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_255_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 255 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_255_ok : checkLimbsB 32 4294967296 1009 1050 255 0 (spComb 0 case2MRow_255 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_256 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 256 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_256_bind : case2MRow_256 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 256 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_256_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 256 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_256_ok : checkLimbsB 32 4294967296 1009 1050 256 0 (spComb 0 case2MRow_256 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_257 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 257 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_257_bind : case2MRow_257 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 257 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_257_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 257 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_257_ok : checkLimbsB 32 4294967296 1009 1050 257 0 (spComb 0 case2MRow_257 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_258 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 258 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_258_bind : case2MRow_258 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 258 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_258_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 258 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_258_ok : checkLimbsB 32 4294967296 1009 1050 258 0 (spComb 0 case2MRow_258 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_259 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 259 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_259_bind : case2MRow_259 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 259 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_259_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 259 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_259_ok : checkLimbsB 32 4294967296 1009 1050 259 0 (spComb 0 case2MRow_259 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_260 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 260 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_260_bind : case2MRow_260 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 260 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_260_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 260 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_260_ok : checkLimbsB 32 4294967296 1009 1050 260 0 (spComb 0 case2MRow_260 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_261 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 261 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_261_bind : case2MRow_261 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 261 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_261_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 261 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_261_ok : checkLimbsB 32 4294967296 1009 1050 261 0 (spComb 0 case2MRow_261 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_262 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 262 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_262_bind : case2MRow_262 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 262 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_262_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 262 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_262_ok : checkLimbsB 32 4294967296 1009 1050 262 0 (spComb 0 case2MRow_262 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_263 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 263 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_263_bind : case2MRow_263 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 263 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_263_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 263 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_263_ok : checkLimbsB 32 4294967296 1009 1050 263 0 (spComb 0 case2MRow_263 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_264 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 264 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_264_bind : case2MRow_264 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 264 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_264_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 264 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_264_ok : checkLimbsB 32 4294967296 1009 1050 264 0 (spComb 0 case2MRow_264 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_265 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 265 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_265_bind : case2MRow_265 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 265 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_265_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 265 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_265_ok : checkLimbsB 32 4294967296 1009 1050 265 0 (spComb 0 case2MRow_265 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_266 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 266 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_266_bind : case2MRow_266 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 266 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_266_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 266 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_266_ok : checkLimbsB 32 4294967296 1009 1050 266 0 (spComb 0 case2MRow_266 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_267 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 267 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_267_bind : case2MRow_267 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 267 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_267_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 267 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_267_ok : checkLimbsB 32 4294967296 1009 1050 267 0 (spComb 0 case2MRow_267 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_268 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 268 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_268_bind : case2MRow_268 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 268 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_268_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 268 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_268_ok : checkLimbsB 32 4294967296 1009 1050 268 0 (spComb 0 case2MRow_268 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_269 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 269 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_269_bind : case2MRow_269 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 269 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_269_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 269 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_269_ok : checkLimbsB 32 4294967296 1009 1050 269 0 (spComb 0 case2MRow_269 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_270 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_270_bind : case2MRow_270 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_270_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 270 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_270_ok : checkLimbsB 32 4294967296 1009 1050 270 0 (spComb 0 case2MRow_270 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_271 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_271_bind : case2MRow_271 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_271_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 271 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_271_ok : checkLimbsB 32 4294967296 1009 1050 271 0 (spComb 0 case2MRow_271 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_272 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_272_bind : case2MRow_272 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_272_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 272 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_272_ok : checkLimbsB 32 4294967296 1009 1050 272 0 (spComb 0 case2MRow_272 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_273 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_273_bind : case2MRow_273 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_273_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 273 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_273_ok : checkLimbsB 32 4294967296 1009 1050 273 0 (spComb 0 case2MRow_273 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_274 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_274_bind : case2MRow_274 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_274_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 274 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_274_ok : checkLimbsB 32 4294967296 1009 1050 274 0 (spComb 0 case2MRow_274 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_275 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_275_bind : case2MRow_275 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_275_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 275 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_275_ok : checkLimbsB 32 4294967296 1009 1050 275 0 (spComb 0 case2MRow_275 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_276 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_276_bind : case2MRow_276 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_276_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 276 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_276_ok : checkLimbsB 32 4294967296 1009 1050 276 0 (spComb 0 case2MRow_276 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_277 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_277_bind : case2MRow_277 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_277_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 277 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_277_ok : checkLimbsB 32 4294967296 1009 1050 277 0 (spComb 0 case2MRow_277 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_278 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_278_bind : case2MRow_278 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_278_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 278 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_278_ok : checkLimbsB 32 4294967296 1009 1050 278 0 (spComb 0 case2MRow_278 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_279 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_279_bind : case2MRow_279 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_279_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 279 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_279_ok : checkLimbsB 32 4294967296 1009 1050 279 0 (spComb 0 case2MRow_279 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_280 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_280_bind : case2MRow_280 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_280_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 280 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_280_ok : checkLimbsB 32 4294967296 1009 1050 280 0 (spComb 0 case2MRow_280 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_281 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_281_bind : case2MRow_281 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_281_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 281 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_281_ok : checkLimbsB 32 4294967296 1009 1050 281 0 (spComb 0 case2MRow_281 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_282 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_282_bind : case2MRow_282 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_282_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 282 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_282_ok : checkLimbsB 32 4294967296 1009 1050 282 0 (spComb 0 case2MRow_282 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_283 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_283_bind : case2MRow_283 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_283_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 283 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_283_ok : checkLimbsB 32 4294967296 1009 1050 283 0 (spComb 0 case2MRow_283 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_284 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_284_bind : case2MRow_284 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_284_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 284 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_284_ok : checkLimbsB 32 4294967296 1009 1050 284 0 (spComb 0 case2MRow_284 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_285 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_285_bind : case2MRow_285 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_285_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 285 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_285_ok : checkLimbsB 32 4294967296 1009 1050 285 0 (spComb 0 case2MRow_285 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_286 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_286_bind : case2MRow_286 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_286_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 286 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_286_ok : checkLimbsB 32 4294967296 1009 1050 286 0 (spComb 0 case2MRow_286 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_287 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_287_bind : case2MRow_287 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_287_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 287 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_287_ok : checkLimbsB 32 4294967296 1009 1050 287 0 (spComb 0 case2MRow_287 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_288 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_288_bind : case2MRow_288 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_288_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 288 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_288_ok : checkLimbsB 32 4294967296 1009 1050 288 0 (spComb 0 case2MRow_288 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_289 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_289_bind : case2MRow_289 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_289_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 289 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_289_ok : checkLimbsB 32 4294967296 1009 1050 289 0 (spComb 0 case2MRow_289 case2NPacked) = true := case2Product (by decide +kernel)

end Conjectures.Erdos.P931
