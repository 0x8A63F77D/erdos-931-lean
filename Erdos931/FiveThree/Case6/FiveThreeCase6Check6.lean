module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case6.FiveThreeCase6NAll

@[expose] public section
namespace Conjectures.Erdos.P931
set_option maxHeartbeats 2000000 in
theorem case6ProductBatch270 : ((((Packed53.product 1601 270 (case6Dot0 0x400000000000000000 0x3c0f00f03c03c0f4010010040040100100400401 0x3791808e7bb1955695af2d20f3001800e77335948aebc9404abf95c8923d70b2d7803c8004002001)) && (Packed53.product 1601 271 (case6Dot0 0x400000000000000000 0x3c0f00f03c03c0f4010010040040100100400401 0x980293f6c51fb58ab51c034bc7e03cdea97cbb28668d8f086fc85b31c23da1b5e4b01e3001000400))) && ((Packed53.product 1601 272 (case6Dot0 0x400000000000000000 0x3c0f00f03c03c0f4010010040040100100400401 0x20f00adef37274182c9c241f39db3cbb507cb8fd98ea836702dbe300e236f9f8412d800600100000)) && ((Packed53.product 1601 273 (case6Dot0 0x400000000000000000 0x3c0f00f03c03c0f4010010040040100100400401 0xda780e33866cb4148c8f1fa48bbe6df8750be6385d554a19e9b120bac68614896a00200040000000)) && (Packed53.product 1601 274 (case6Dot0 0x400000000000000000 0x3c0f00f03c03c0f4010010040040100100400401 0xdeaf4f780bcf97a226f452e57f7ba1fa786631e3428f35206a2c4d1ed4a4bffc00a0010000000000))))) && (((Packed53.product 1601 275 (case6Dot0 0x400000000000000000 0x3c0f00f03c03c0f4010010040040100100400401 0x21e40092f799e5e292ff1bc469ed63d29af16980061fa66994c38af1297f15e3d387c00f10004001)) && (Packed53.product 1601 276 (case6Dot0 0x40000000000000000000000 0x401 0xdaa40f36f762a5ed36ffe08465d96329dafe5d80f65fa95d9438cafe9d7fe6a3dc43c0ed500f8401))) && ((Packed53.product 1601 277 (case6Dot0 0x40000000000000000000000 0x401 0xaffaacdbae36b0d0116b9649c621391d58e76a7183d3a33ec2e510d69139f629cbf301c03d100400)) && ((Packed53.product 1601 278 (case6Dot0 0x40000000000000000000000 0x3c0fc030060180280a00f03c05415 0x3791808e7bb1955695af2d20f3001800e77335948aebc9404abf95c8923d70b2d7803c8004002001)) && (Packed53.product 1601 279 (case6Dot0 0x40000000000000000000000 0xf03c0781ec030040100140500601801c07 0x3791808e7bb1955695af2d20f3001800e77335948aebc9404abf95c8923d70b2d7803c8004002001)))))) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem case6ProductBatch280 : ((((Packed53.product 1601 280 (case6Dot0 0x40000000000000000000000 0xf03c0781ec030040100140500601801c07 0x980293f6c51fb58ab51c034bc7e03cdea97cbb28668d8f086fc85b31c23da1b5e4b01e3001000400)) && (Packed53.product 1601 281 (case6Dot0 0x40000000000000000000000 0x3c0f00f03c03c0f4010010040040100100400401 0x3791808e7bb1955695af2d20f3001800e77335948aebc9404abf95c8923d70b2d7803c8004002001))) && ((Packed53.product 1601 282 (case6Dot0 0x40000000000000000000000 0x3c0f00f03c03c0f4010010040040100100400401 0x980293f6c51fb58ab51c034bc7e03cdea97cbb28668d8f086fc85b31c23da1b5e4b01e3001000400)) && ((Packed53.product 1601 283 (case6Dot0 0x40000000000000000000000 0x3c0f00f03c03c0f4010010040040100100400401 0x20f00adef37274182c9c241f39db3cbb507cb8fd98ea836702dbe300e236f9f8412d800600100000)) && (Packed53.product 1601 284 (case6Dot0 0x4000000000000000000000000000 0x3c0f00f03c03c0f4010010040040100100400401 0x3791808e7bb1955695af2d20f3001800e77335948aebc9404abf95c8923d70b2d7803c8004002001))))) && (((Packed53.product 1601 285 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x1)) && (Packed53.product 1601 286 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x400))) && ((Packed53.product 1601 287 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x100000)) && ((Packed53.product 1601 288 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x40000000)) && (Packed53.product 1601 289 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x10000000000)))))) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem case6ProductBatch290 : ((((Packed53.product 1601 290 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x4000000000000)) && (Packed53.product 1601 291 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x1000000000000000))) && ((Packed53.product 1601 292 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x400000000000000000)) && ((Packed53.product 1601 293 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x100000000000000000000)) && (Packed53.product 1601 294 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x40000000000000000000000))))) && (((Packed53.product 1601 295 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x10000000000000000000000000)) && (Packed53.product 1601 296 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x4000000000000000000000000000))) && ((Packed53.product 1601 297 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x1000000000000000000000000000000)) && ((Packed53.product 1601 298 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x400000000000000000000000000000000)) && (Packed53.product 1601 299 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x100000000000000000000000000000000000)))))) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem case6ProductBatch300 : ((((Packed53.product 1601 300 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x40000000000000000000000000000000000000)) && (Packed53.product 1601 301 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x10000000000000000000000000000000000000000))) && ((Packed53.product 1601 302 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x4000000000000000000000000000000000000000000)) && ((Packed53.product 1601 303 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x1000000000000000000000000000000000000000000000)) && (Packed53.product 1601 304 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x400000000000000000000000000000000000000000000000))))) && (((Packed53.product 1601 305 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x100000000000000000000000000000000000000000000000000)) && (Packed53.product 1601 306 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x40000000000000000000000000000000000000000000000000000))) && ((Packed53.product 1601 307 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100401c07 0x1)) && ((Packed53.product 1601 308 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100401c07 0x400)) && (Packed53.product 1601 309 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100401c07 0x100000)))))) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem case6ProductBatch310 : (((Packed53.product 1601 310 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100401c07 0x40000000)) && (Packed53.product 1601 311 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100401c07 0x10000000000))) && ((Packed53.product 1601 312 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100401c07 0x4000000000000)) && ((Packed53.product 1601 313 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100401c07 0x1000000000000000)) && (Packed53.product 1601 314 (case6Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100401c07 0x400000000000000000))))) = true := by decide +kernel

def case6MRow_270 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_270_bind : case6MRow_270 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 270 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_270_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 270 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_270_ok : checkLimbsB 32 4294967296 1009 1601 270 0 (spComb 0 case6MRow_270 case6NPacked) = true := case6ProductAt case6Segment1 110 (by decide) ⟨0, 7, 7, true, 1, 1, 8, 1, 0⟩ rfl case6Factor0_254 case6Factor1_109 case6Factor2_33 (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch270).1).1).1

def case6MRow_271 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_271_bind : case6MRow_271 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 271 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_271_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 271 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_271_ok : checkLimbsB 32 4294967296 1009 1601 271 0 (spComb 0 case6MRow_271 case6NPacked) = true := case6ProductAt case6Segment1 111 (by decide) ⟨0, 7, 7, true, 1, 1, 8, 1, 1⟩ rfl case6Factor0_254 case6Factor1_109 case6Factor2_34 (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch270).1).1).2

def case6MRow_272 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_272_bind : case6MRow_272 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 272 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_272_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 272 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_272_ok : checkLimbsB 32 4294967296 1009 1601 272 0 (spComb 0 case6MRow_272 case6NPacked) = true := case6ProductAt case6Segment1 112 (by decide) ⟨0, 7, 7, true, 1, 1, 8, 1, 2⟩ rfl case6Factor0_254 case6Factor1_109 case6Factor2_35 (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch270).1).2).1

def case6MRow_273 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_273_bind : case6MRow_273 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 273 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_273_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 273 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_273_ok : checkLimbsB 32 4294967296 1009 1601 273 0 (spComb 0 case6MRow_273 case6NPacked) = true := case6ProductAt case6Segment1 113 (by decide) ⟨0, 7, 7, true, 1, 1, 8, 1, 3⟩ rfl case6Factor0_254 case6Factor1_109 case6Factor2_36 (case6BatchSplit (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch270).1).2).2).1

def case6MRow_274 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_274_bind : case6MRow_274 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 274 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_274_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 274 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_274_ok : checkLimbsB 32 4294967296 1009 1601 274 0 (spComb 0 case6MRow_274 case6NPacked) = true := case6ProductAt case6Segment1 114 (by decide) ⟨0, 7, 7, true, 1, 1, 8, 1, 4⟩ rfl case6Factor0_254 case6Factor1_109 case6Factor2_37 (case6BatchSplit (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch270).1).2).2).2

def case6MRow_275 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_275_bind : case6MRow_275 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 275 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_275_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 275 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_275_ok : checkLimbsB 32 4294967296 1009 1601 275 0 (spComb 0 case6MRow_275 case6NPacked) = true := case6ProductAt case6Segment1 115 (by decide) ⟨0, 7, 7, true, 1, 2, 16, 1, 0⟩ rfl case6Factor0_254 case6Factor1_109 case6Factor2_72 (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch270).2).1).1

def case6MRow_276 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_276_bind : case6MRow_276 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 276 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_276_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 276 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_276_ok : checkLimbsB 32 4294967296 1009 1601 276 0 (spComb 0 case6MRow_276 case6NPacked) = true := case6ProductAt case6Segment1 116 (by decide) ⟨0, 9, 0, false, 1, 1, -16, 1, 0⟩ rfl case6Factor0_276 case6Factor1_0 case6Factor2_22 (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch270).2).1).2

def case6MRow_277 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_277_bind : case6MRow_277 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 277 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_277_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 277 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_277_ok : checkLimbsB 32 4294967296 1009 1601 277 0 (spComb 0 case6MRow_277 case6NPacked) = true := case6ProductAt case6Segment1 117 (by decide) ⟨0, 9, 0, false, 1, 1, -16, 1, 1⟩ rfl case6Factor0_276 case6Factor1_0 case6Factor2_23 (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch270).2).2).1

def case6MRow_278 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_278_bind : case6MRow_278 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 278 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_278_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 278 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_278_ok : checkLimbsB 32 4294967296 1009 1601 278 0 (spComb 0 case6MRow_278 case6NPacked) = true := case6ProductAt case6Segment1 118 (by decide) ⟨0, 9, 5, true, 1, 1, 8, 1, 0⟩ rfl case6Factor0_276 case6Factor1_75 case6Factor2_33 (case6BatchSplit (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch270).2).2).2).1

def case6MRow_279 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_279_bind : case6MRow_279 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 279 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_279_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 279 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_279_ok : checkLimbsB 32 4294967296 1009 1601 279 0 (spComb 0 case6MRow_279 case6NPacked) = true := case6ProductAt case6Segment1 119 (by decide) ⟨0, 9, 6, true, 1, 1, 8, 1, 0⟩ rfl case6Factor0_276 case6Factor1_90 case6Factor2_33 (case6BatchSplit (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch270).2).2).2).2

def case6MRow_280 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_280_bind : case6MRow_280 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 280 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_280_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 280 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_280_ok : checkLimbsB 32 4294967296 1009 1601 280 0 (spComb 0 case6MRow_280 case6NPacked) = true := case6ProductAt case6Segment1 120 (by decide) ⟨0, 9, 6, true, 1, 1, 8, 1, 1⟩ rfl case6Factor0_276 case6Factor1_90 case6Factor2_34 (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch280).1).1).1

def case6MRow_281 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_281_bind : case6MRow_281 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 281 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_281_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 281 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_281_ok : checkLimbsB 32 4294967296 1009 1601 281 0 (spComb 0 case6MRow_281 case6NPacked) = true := case6ProductAt case6Segment1 121 (by decide) ⟨0, 9, 7, true, 1, 1, 8, 1, 0⟩ rfl case6Factor0_276 case6Factor1_109 case6Factor2_33 (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch280).1).1).2

def case6MRow_282 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_282_bind : case6MRow_282 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 282 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_282_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 282 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_282_ok : checkLimbsB 32 4294967296 1009 1601 282 0 (spComb 0 case6MRow_282 case6NPacked) = true := case6ProductAt case6Segment1 122 (by decide) ⟨0, 9, 7, true, 1, 1, 8, 1, 1⟩ rfl case6Factor0_276 case6Factor1_109 case6Factor2_34 (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch280).1).2).1

def case6MRow_283 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_283_bind : case6MRow_283 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 283 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_283_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 283 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_283_ok : checkLimbsB 32 4294967296 1009 1601 283 0 (spComb 0 case6MRow_283 case6NPacked) = true := case6ProductAt case6Segment1 123 (by decide) ⟨0, 9, 7, true, 1, 1, 8, 1, 2⟩ rfl case6Factor0_276 case6Factor1_109 case6Factor2_35 (case6BatchSplit (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch280).1).2).2).1

def case6MRow_284 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_284_bind : case6MRow_284 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 284 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_284_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 284 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_284_ok : checkLimbsB 32 4294967296 1009 1601 284 0 (spComb 0 case6MRow_284 case6NPacked) = true := case6ProductAt case6Segment1 124 (by decide) ⟨0, 11, 7, true, 1, 1, 8, 1, 0⟩ rfl case6Factor0_284 case6Factor1_109 case6Factor2_33 (case6BatchSplit (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch280).1).2).2).2

def case6MRow_285 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_285_bind : case6MRow_285 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 285 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_285_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 285 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_285_ok : checkLimbsB 32 4294967296 1009 1601 285 0 (spComb 0 case6MRow_285 case6NPacked) = true := case6ProductAt case6Segment1 125 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 0⟩ rfl case6Factor0_285 case6Factor1_0 case6Factor2_0 (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch280).2).1).1

def case6MRow_286 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_286_bind : case6MRow_286 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 286 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_286_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 286 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_286_ok : checkLimbsB 32 4294967296 1009 1601 286 0 (spComb 0 case6MRow_286 case6NPacked) = true := case6ProductAt case6Segment1 126 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 1⟩ rfl case6Factor0_285 case6Factor1_0 case6Factor2_1 (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch280).2).1).2

def case6MRow_287 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_287_bind : case6MRow_287 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 287 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_287_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 287 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_287_ok : checkLimbsB 32 4294967296 1009 1601 287 0 (spComb 0 case6MRow_287 case6NPacked) = true := case6ProductAt case6Segment1 127 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 2⟩ rfl case6Factor0_285 case6Factor1_0 case6Factor2_2 (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch280).2).2).1

def case6MRow_288 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_288_bind : case6MRow_288 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 288 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_288_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 288 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_288_ok : checkLimbsB 32 4294967296 1009 1601 288 0 (spComb 0 case6MRow_288 case6NPacked) = true := case6ProductAt case6Segment1 128 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 3⟩ rfl case6Factor0_285 case6Factor1_0 case6Factor2_3 (case6BatchSplit (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch280).2).2).2).1

def case6MRow_289 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_289_bind : case6MRow_289 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 289 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_289_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 289 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_289_ok : checkLimbsB 32 4294967296 1009 1601 289 0 (spComb 0 case6MRow_289 case6NPacked) = true := case6ProductAt case6Segment1 129 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 4⟩ rfl case6Factor0_285 case6Factor1_0 case6Factor2_4 (case6BatchSplit (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch280).2).2).2).2

def case6MRow_290 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_290_bind : case6MRow_290 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 290 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_290_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 290 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_290_ok : checkLimbsB 32 4294967296 1009 1601 290 0 (spComb 0 case6MRow_290 case6NPacked) = true := case6ProductAt case6Segment1 130 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 5⟩ rfl case6Factor0_285 case6Factor1_0 case6Factor2_5 (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch290).1).1).1

def case6MRow_291 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_291_bind : case6MRow_291 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 291 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_291_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 291 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_291_ok : checkLimbsB 32 4294967296 1009 1601 291 0 (spComb 0 case6MRow_291 case6NPacked) = true := case6ProductAt case6Segment1 131 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 6⟩ rfl case6Factor0_285 case6Factor1_0 case6Factor2_6 (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch290).1).1).2

def case6MRow_292 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_292_bind : case6MRow_292 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 292 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_292_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 292 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_292_ok : checkLimbsB 32 4294967296 1009 1601 292 0 (spComb 0 case6MRow_292 case6NPacked) = true := case6ProductAt case6Segment1 132 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 7⟩ rfl case6Factor0_285 case6Factor1_0 case6Factor2_7 (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch290).1).2).1

def case6MRow_293 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_293_bind : case6MRow_293 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 293 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_293_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 293 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_293_ok : checkLimbsB 32 4294967296 1009 1601 293 0 (spComb 0 case6MRow_293 case6NPacked) = true := case6ProductAt case6Segment1 133 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 8⟩ rfl case6Factor0_285 case6Factor1_0 case6Factor2_8 (case6BatchSplit (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch290).1).2).2).1

def case6MRow_294 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_294_bind : case6MRow_294 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 294 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_294_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 294 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_294_ok : checkLimbsB 32 4294967296 1009 1601 294 0 (spComb 0 case6MRow_294 case6NPacked) = true := case6ProductAt case6Segment1 134 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 9⟩ rfl case6Factor0_285 case6Factor1_0 case6Factor2_9 (case6BatchSplit (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch290).1).2).2).2

def case6MRow_295 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_295_bind : case6MRow_295 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 295 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_295_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 295 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_295_ok : checkLimbsB 32 4294967296 1009 1601 295 0 (spComb 0 case6MRow_295 case6NPacked) = true := case6ProductAt case6Segment1 135 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 10⟩ rfl case6Factor0_285 case6Factor1_0 case6Factor2_10 (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch290).2).1).1

def case6MRow_296 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_296_bind : case6MRow_296 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 296 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_296_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 296 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_296_ok : checkLimbsB 32 4294967296 1009 1601 296 0 (spComb 0 case6MRow_296 case6NPacked) = true := case6ProductAt case6Segment1 136 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 11⟩ rfl case6Factor0_285 case6Factor1_0 case6Factor2_11 (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch290).2).1).2

def case6MRow_297 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_297_bind : case6MRow_297 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 297 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_297_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 297 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_297_ok : checkLimbsB 32 4294967296 1009 1601 297 0 (spComb 0 case6MRow_297 case6NPacked) = true := case6ProductAt case6Segment1 137 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 12⟩ rfl case6Factor0_285 case6Factor1_0 case6Factor2_12 (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch290).2).2).1

def case6MRow_298 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_298_bind : case6MRow_298 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 298 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_298_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 298 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_298_ok : checkLimbsB 32 4294967296 1009 1601 298 0 (spComb 0 case6MRow_298 case6NPacked) = true := case6ProductAt case6Segment1 138 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 13⟩ rfl case6Factor0_285 case6Factor1_0 case6Factor2_13 (case6BatchSplit (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch290).2).2).2).1

def case6MRow_299 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_299_bind : case6MRow_299 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 299 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_299_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 299 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_299_ok : checkLimbsB 32 4294967296 1009 1601 299 0 (spComb 0 case6MRow_299 case6NPacked) = true := case6ProductAt case6Segment1 139 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 14⟩ rfl case6Factor0_285 case6Factor1_0 case6Factor2_14 (case6BatchSplit (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch290).2).2).2).2

def case6MRow_300 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_300_bind : case6MRow_300 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_300_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 300 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_300_ok : checkLimbsB 32 4294967296 1009 1601 300 0 (spComb 0 case6MRow_300 case6NPacked) = true := case6ProductAt case6Segment1 140 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 15⟩ rfl case6Factor0_285 case6Factor1_0 case6Factor2_15 (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch300).1).1).1

def case6MRow_301 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_301_bind : case6MRow_301 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_301_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 301 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_301_ok : checkLimbsB 32 4294967296 1009 1601 301 0 (spComb 0 case6MRow_301 case6NPacked) = true := case6ProductAt case6Segment1 141 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 16⟩ rfl case6Factor0_285 case6Factor1_0 case6Factor2_16 (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch300).1).1).2

def case6MRow_302 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_302_bind : case6MRow_302 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_302_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 302 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_302_ok : checkLimbsB 32 4294967296 1009 1601 302 0 (spComb 0 case6MRow_302 case6NPacked) = true := case6ProductAt case6Segment1 142 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 17⟩ rfl case6Factor0_285 case6Factor1_0 case6Factor2_17 (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch300).1).2).1

def case6MRow_303 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_303_bind : case6MRow_303 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_303_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 303 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_303_ok : checkLimbsB 32 4294967296 1009 1601 303 0 (spComb 0 case6MRow_303 case6NPacked) = true := case6ProductAt case6Segment1 143 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 18⟩ rfl case6Factor0_285 case6Factor1_0 case6Factor2_18 (case6BatchSplit (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch300).1).2).2).1

def case6MRow_304 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_304_bind : case6MRow_304 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_304_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 304 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_304_ok : checkLimbsB 32 4294967296 1009 1601 304 0 (spComb 0 case6MRow_304 case6NPacked) = true := case6ProductAt case6Segment1 144 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 19⟩ rfl case6Factor0_285 case6Factor1_0 case6Factor2_19 (case6BatchSplit (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch300).1).2).2).2

def case6MRow_305 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_305_bind : case6MRow_305 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_305_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 305 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_305_ok : checkLimbsB 32 4294967296 1009 1601 305 0 (spComb 0 case6MRow_305 case6NPacked) = true := case6ProductAt case6Segment1 145 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 20⟩ rfl case6Factor0_285 case6Factor1_0 case6Factor2_20 (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch300).2).1).1

def case6MRow_306 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_306_bind : case6MRow_306 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_306_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 306 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_306_ok : checkLimbsB 32 4294967296 1009 1601 306 0 (spComb 0 case6MRow_306 case6NPacked) = true := case6ProductAt case6Segment1 146 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 21⟩ rfl case6Factor0_285 case6Factor1_0 case6Factor2_21 (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch300).2).1).2

def case6MRow_307 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_307_bind : case6MRow_307 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_307_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 307 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_307_ok : checkLimbsB 32 4294967296 1009 1601 307 0 (spComb 0 case6MRow_307 case6NPacked) = true := case6ProductAt case6Segment1 147 (by decide) ⟨1, 0, 1, false, 0, 0, 0, 1, 0⟩ rfl case6Factor0_285 case6Factor1_22 case6Factor2_0 (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch300).2).2).1

def case6MRow_308 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_308_bind : case6MRow_308 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_308_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 308 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_308_ok : checkLimbsB 32 4294967296 1009 1601 308 0 (spComb 0 case6MRow_308 case6NPacked) = true := case6ProductAt case6Segment1 148 (by decide) ⟨1, 0, 1, false, 0, 0, 0, 1, 1⟩ rfl case6Factor0_285 case6Factor1_22 case6Factor2_1 (case6BatchSplit (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch300).2).2).2).1

def case6MRow_309 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_309_bind : case6MRow_309 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_309_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 309 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_309_ok : checkLimbsB 32 4294967296 1009 1601 309 0 (spComb 0 case6MRow_309 case6NPacked) = true := case6ProductAt case6Segment1 149 (by decide) ⟨1, 0, 1, false, 0, 0, 0, 1, 2⟩ rfl case6Factor0_285 case6Factor1_22 case6Factor2_2 (case6BatchSplit (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch300).2).2).2).2

def case6MRow_310 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_310_bind : case6MRow_310 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_310_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 310 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_310_ok : checkLimbsB 32 4294967296 1009 1601 310 0 (spComb 0 case6MRow_310 case6NPacked) = true := case6ProductAt case6Segment1 150 (by decide) ⟨1, 0, 1, false, 0, 0, 0, 1, 3⟩ rfl case6Factor0_285 case6Factor1_22 case6Factor2_3 (case6BatchSplit (case6BatchSplit case6ProductBatch310).1).1

def case6MRow_311 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_311_bind : case6MRow_311 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_311_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 311 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_311_ok : checkLimbsB 32 4294967296 1009 1601 311 0 (spComb 0 case6MRow_311 case6NPacked) = true := case6ProductAt case6Segment1 151 (by decide) ⟨1, 0, 1, false, 0, 0, 0, 1, 4⟩ rfl case6Factor0_285 case6Factor1_22 case6Factor2_4 (case6BatchSplit (case6BatchSplit case6ProductBatch310).1).2

def case6MRow_312 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_312_bind : case6MRow_312 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_312_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 312 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_312_ok : checkLimbsB 32 4294967296 1009 1601 312 0 (spComb 0 case6MRow_312 case6NPacked) = true := case6ProductAt case6Segment1 152 (by decide) ⟨1, 0, 1, false, 0, 0, 0, 1, 5⟩ rfl case6Factor0_285 case6Factor1_22 case6Factor2_5 (case6BatchSplit (case6BatchSplit case6ProductBatch310).2).1

def case6MRow_313 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_313_bind : case6MRow_313 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_313_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 313 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_313_ok : checkLimbsB 32 4294967296 1009 1601 313 0 (spComb 0 case6MRow_313 case6NPacked) = true := case6ProductAt case6Segment1 153 (by decide) ⟨1, 0, 1, false, 0, 0, 0, 1, 6⟩ rfl case6Factor0_285 case6Factor1_22 case6Factor2_6 (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch310).2).2).1

def case6MRow_314 : List ℕ := case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case6MRow_314_bind : case6MRow_314 = case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD 314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case6NBound_314_ok : checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD 314 0) = true := Packed53.bound_at case6InverseBounds case6NPacked_length (by decide)
theorem case6Row_314_ok : checkLimbsB 32 4294967296 1009 1601 314 0 (spComb 0 case6MRow_314 case6NPacked) = true := case6ProductAt case6Segment1 154 (by decide) ⟨1, 0, 1, false, 0, 0, 0, 1, 7⟩ rfl case6Factor0_285 case6Factor1_22 case6Factor2_7 (case6BatchSplit (case6BatchSplit (case6BatchSplit case6ProductBatch310).2).2).2

def case6MRows_6 : List (List ℕ) := [
  case6MRow_270, case6MRow_271, case6MRow_272, case6MRow_273, case6MRow_274, case6MRow_275, case6MRow_276, case6MRow_277,
  case6MRow_278, case6MRow_279, case6MRow_280, case6MRow_281, case6MRow_282, case6MRow_283, case6MRow_284, case6MRow_285,
  case6MRow_286, case6MRow_287, case6MRow_288, case6MRow_289, case6MRow_290, case6MRow_291, case6MRow_292, case6MRow_293,
  case6MRow_294, case6MRow_295, case6MRow_296, case6MRow_297, case6MRow_298, case6MRow_299, case6MRow_300, case6MRow_301,
  case6MRow_302, case6MRow_303, case6MRow_304, case6MRow_305, case6MRow_306, case6MRow_307, case6MRow_308, case6MRow_309,
  case6MRow_310, case6MRow_311, case6MRow_312, case6MRow_313, case6MRow_314
]
theorem case6MRows_6_len : case6MRows_6.length = 45 := by simp only [case6MRows_6, List.length_cons, List.length_nil]

theorem case6NBound_c6 (i : ℕ) (h1 : 270 ≤ i) (h2 : i < 315) :
    checkLimbBoundB 32 4294967296 1009 1601 (case6NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 292
    (Packed53.rangeSplit 281
      (Packed53.rangeSplit 275
        (Packed53.rangeSplit 272
          (Packed53.rangeSplit 271
            (Packed53.rangeOne case6NBound_270_ok)
            (Packed53.rangeOne case6NBound_271_ok))
          (Packed53.rangeSplit 273
            (Packed53.rangeOne case6NBound_272_ok)
            (Packed53.rangeSplit 274
              (Packed53.rangeOne case6NBound_273_ok)
              (Packed53.rangeOne case6NBound_274_ok))))
        (Packed53.rangeSplit 278
          (Packed53.rangeSplit 276
            (Packed53.rangeOne case6NBound_275_ok)
            (Packed53.rangeSplit 277
              (Packed53.rangeOne case6NBound_276_ok)
              (Packed53.rangeOne case6NBound_277_ok)))
          (Packed53.rangeSplit 279
            (Packed53.rangeOne case6NBound_278_ok)
            (Packed53.rangeSplit 280
              (Packed53.rangeOne case6NBound_279_ok)
              (Packed53.rangeOne case6NBound_280_ok)))))
      (Packed53.rangeSplit 286
        (Packed53.rangeSplit 283
          (Packed53.rangeSplit 282
            (Packed53.rangeOne case6NBound_281_ok)
            (Packed53.rangeOne case6NBound_282_ok))
          (Packed53.rangeSplit 284
            (Packed53.rangeOne case6NBound_283_ok)
            (Packed53.rangeSplit 285
              (Packed53.rangeOne case6NBound_284_ok)
              (Packed53.rangeOne case6NBound_285_ok))))
        (Packed53.rangeSplit 289
          (Packed53.rangeSplit 287
            (Packed53.rangeOne case6NBound_286_ok)
            (Packed53.rangeSplit 288
              (Packed53.rangeOne case6NBound_287_ok)
              (Packed53.rangeOne case6NBound_288_ok)))
          (Packed53.rangeSplit 290
            (Packed53.rangeOne case6NBound_289_ok)
            (Packed53.rangeSplit 291
              (Packed53.rangeOne case6NBound_290_ok)
              (Packed53.rangeOne case6NBound_291_ok))))))
    (Packed53.rangeSplit 303
      (Packed53.rangeSplit 297
        (Packed53.rangeSplit 294
          (Packed53.rangeSplit 293
            (Packed53.rangeOne case6NBound_292_ok)
            (Packed53.rangeOne case6NBound_293_ok))
          (Packed53.rangeSplit 295
            (Packed53.rangeOne case6NBound_294_ok)
            (Packed53.rangeSplit 296
              (Packed53.rangeOne case6NBound_295_ok)
              (Packed53.rangeOne case6NBound_296_ok))))
        (Packed53.rangeSplit 300
          (Packed53.rangeSplit 298
            (Packed53.rangeOne case6NBound_297_ok)
            (Packed53.rangeSplit 299
              (Packed53.rangeOne case6NBound_298_ok)
              (Packed53.rangeOne case6NBound_299_ok)))
          (Packed53.rangeSplit 301
            (Packed53.rangeOne case6NBound_300_ok)
            (Packed53.rangeSplit 302
              (Packed53.rangeOne case6NBound_301_ok)
              (Packed53.rangeOne case6NBound_302_ok)))))
      (Packed53.rangeSplit 309
        (Packed53.rangeSplit 306
          (Packed53.rangeSplit 304
            (Packed53.rangeOne case6NBound_303_ok)
            (Packed53.rangeSplit 305
              (Packed53.rangeOne case6NBound_304_ok)
              (Packed53.rangeOne case6NBound_305_ok)))
          (Packed53.rangeSplit 307
            (Packed53.rangeOne case6NBound_306_ok)
            (Packed53.rangeSplit 308
              (Packed53.rangeOne case6NBound_307_ok)
              (Packed53.rangeOne case6NBound_308_ok))))
        (Packed53.rangeSplit 312
          (Packed53.rangeSplit 310
            (Packed53.rangeOne case6NBound_309_ok)
            (Packed53.rangeSplit 311
              (Packed53.rangeOne case6NBound_310_ok)
              (Packed53.rangeOne case6NBound_311_ok)))
          (Packed53.rangeSplit 313
            (Packed53.rangeOne case6NBound_312_ok)
            (Packed53.rangeSplit 314
              (Packed53.rangeOne case6NBound_313_ok)
              (Packed53.rangeOne case6NBound_314_ok)))))))

theorem case6MRow_bind_c6 (i : ℕ) (h1 : 270 ≤ i) (h2 : i < 315) :
    case6MRows_6.getD (i - 270) [] =
      case6PivLow.map (entryMod53 1009 21 7 (case6Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 292
    (Packed53.rangeSplit 281
      (Packed53.rangeSplit 275
        (Packed53.rangeSplit 272
          (Packed53.rangeSplit 271
            (Packed53.rangeOne case6MRow_270_bind)
            (Packed53.rangeOne case6MRow_271_bind))
          (Packed53.rangeSplit 273
            (Packed53.rangeOne case6MRow_272_bind)
            (Packed53.rangeSplit 274
              (Packed53.rangeOne case6MRow_273_bind)
              (Packed53.rangeOne case6MRow_274_bind))))
        (Packed53.rangeSplit 278
          (Packed53.rangeSplit 276
            (Packed53.rangeOne case6MRow_275_bind)
            (Packed53.rangeSplit 277
              (Packed53.rangeOne case6MRow_276_bind)
              (Packed53.rangeOne case6MRow_277_bind)))
          (Packed53.rangeSplit 279
            (Packed53.rangeOne case6MRow_278_bind)
            (Packed53.rangeSplit 280
              (Packed53.rangeOne case6MRow_279_bind)
              (Packed53.rangeOne case6MRow_280_bind)))))
      (Packed53.rangeSplit 286
        (Packed53.rangeSplit 283
          (Packed53.rangeSplit 282
            (Packed53.rangeOne case6MRow_281_bind)
            (Packed53.rangeOne case6MRow_282_bind))
          (Packed53.rangeSplit 284
            (Packed53.rangeOne case6MRow_283_bind)
            (Packed53.rangeSplit 285
              (Packed53.rangeOne case6MRow_284_bind)
              (Packed53.rangeOne case6MRow_285_bind))))
        (Packed53.rangeSplit 289
          (Packed53.rangeSplit 287
            (Packed53.rangeOne case6MRow_286_bind)
            (Packed53.rangeSplit 288
              (Packed53.rangeOne case6MRow_287_bind)
              (Packed53.rangeOne case6MRow_288_bind)))
          (Packed53.rangeSplit 290
            (Packed53.rangeOne case6MRow_289_bind)
            (Packed53.rangeSplit 291
              (Packed53.rangeOne case6MRow_290_bind)
              (Packed53.rangeOne case6MRow_291_bind))))))
    (Packed53.rangeSplit 303
      (Packed53.rangeSplit 297
        (Packed53.rangeSplit 294
          (Packed53.rangeSplit 293
            (Packed53.rangeOne case6MRow_292_bind)
            (Packed53.rangeOne case6MRow_293_bind))
          (Packed53.rangeSplit 295
            (Packed53.rangeOne case6MRow_294_bind)
            (Packed53.rangeSplit 296
              (Packed53.rangeOne case6MRow_295_bind)
              (Packed53.rangeOne case6MRow_296_bind))))
        (Packed53.rangeSplit 300
          (Packed53.rangeSplit 298
            (Packed53.rangeOne case6MRow_297_bind)
            (Packed53.rangeSplit 299
              (Packed53.rangeOne case6MRow_298_bind)
              (Packed53.rangeOne case6MRow_299_bind)))
          (Packed53.rangeSplit 301
            (Packed53.rangeOne case6MRow_300_bind)
            (Packed53.rangeSplit 302
              (Packed53.rangeOne case6MRow_301_bind)
              (Packed53.rangeOne case6MRow_302_bind)))))
      (Packed53.rangeSplit 309
        (Packed53.rangeSplit 306
          (Packed53.rangeSplit 304
            (Packed53.rangeOne case6MRow_303_bind)
            (Packed53.rangeSplit 305
              (Packed53.rangeOne case6MRow_304_bind)
              (Packed53.rangeOne case6MRow_305_bind)))
          (Packed53.rangeSplit 307
            (Packed53.rangeOne case6MRow_306_bind)
            (Packed53.rangeSplit 308
              (Packed53.rangeOne case6MRow_307_bind)
              (Packed53.rangeOne case6MRow_308_bind))))
        (Packed53.rangeSplit 312
          (Packed53.rangeSplit 310
            (Packed53.rangeOne case6MRow_309_bind)
            (Packed53.rangeSplit 311
              (Packed53.rangeOne case6MRow_310_bind)
              (Packed53.rangeOne case6MRow_311_bind)))
          (Packed53.rangeSplit 313
            (Packed53.rangeOne case6MRow_312_bind)
            (Packed53.rangeSplit 314
              (Packed53.rangeOne case6MRow_313_bind)
              (Packed53.rangeOne case6MRow_314_bind)))))))

theorem case6Row_ok_c6 (i : ℕ) (h1 : 270 ≤ i) (h2 : i < 315) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case6MRows_6.getD (i - 270) []) case6NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 292
    (Packed53.rangeSplit 281
      (Packed53.rangeSplit 275
        (Packed53.rangeSplit 272
          (Packed53.rangeSplit 271
            (Packed53.rangeOne case6Row_270_ok)
            (Packed53.rangeOne case6Row_271_ok))
          (Packed53.rangeSplit 273
            (Packed53.rangeOne case6Row_272_ok)
            (Packed53.rangeSplit 274
              (Packed53.rangeOne case6Row_273_ok)
              (Packed53.rangeOne case6Row_274_ok))))
        (Packed53.rangeSplit 278
          (Packed53.rangeSplit 276
            (Packed53.rangeOne case6Row_275_ok)
            (Packed53.rangeSplit 277
              (Packed53.rangeOne case6Row_276_ok)
              (Packed53.rangeOne case6Row_277_ok)))
          (Packed53.rangeSplit 279
            (Packed53.rangeOne case6Row_278_ok)
            (Packed53.rangeSplit 280
              (Packed53.rangeOne case6Row_279_ok)
              (Packed53.rangeOne case6Row_280_ok)))))
      (Packed53.rangeSplit 286
        (Packed53.rangeSplit 283
          (Packed53.rangeSplit 282
            (Packed53.rangeOne case6Row_281_ok)
            (Packed53.rangeOne case6Row_282_ok))
          (Packed53.rangeSplit 284
            (Packed53.rangeOne case6Row_283_ok)
            (Packed53.rangeSplit 285
              (Packed53.rangeOne case6Row_284_ok)
              (Packed53.rangeOne case6Row_285_ok))))
        (Packed53.rangeSplit 289
          (Packed53.rangeSplit 287
            (Packed53.rangeOne case6Row_286_ok)
            (Packed53.rangeSplit 288
              (Packed53.rangeOne case6Row_287_ok)
              (Packed53.rangeOne case6Row_288_ok)))
          (Packed53.rangeSplit 290
            (Packed53.rangeOne case6Row_289_ok)
            (Packed53.rangeSplit 291
              (Packed53.rangeOne case6Row_290_ok)
              (Packed53.rangeOne case6Row_291_ok))))))
    (Packed53.rangeSplit 303
      (Packed53.rangeSplit 297
        (Packed53.rangeSplit 294
          (Packed53.rangeSplit 293
            (Packed53.rangeOne case6Row_292_ok)
            (Packed53.rangeOne case6Row_293_ok))
          (Packed53.rangeSplit 295
            (Packed53.rangeOne case6Row_294_ok)
            (Packed53.rangeSplit 296
              (Packed53.rangeOne case6Row_295_ok)
              (Packed53.rangeOne case6Row_296_ok))))
        (Packed53.rangeSplit 300
          (Packed53.rangeSplit 298
            (Packed53.rangeOne case6Row_297_ok)
            (Packed53.rangeSplit 299
              (Packed53.rangeOne case6Row_298_ok)
              (Packed53.rangeOne case6Row_299_ok)))
          (Packed53.rangeSplit 301
            (Packed53.rangeOne case6Row_300_ok)
            (Packed53.rangeSplit 302
              (Packed53.rangeOne case6Row_301_ok)
              (Packed53.rangeOne case6Row_302_ok)))))
      (Packed53.rangeSplit 309
        (Packed53.rangeSplit 306
          (Packed53.rangeSplit 304
            (Packed53.rangeOne case6Row_303_ok)
            (Packed53.rangeSplit 305
              (Packed53.rangeOne case6Row_304_ok)
              (Packed53.rangeOne case6Row_305_ok)))
          (Packed53.rangeSplit 307
            (Packed53.rangeOne case6Row_306_ok)
            (Packed53.rangeSplit 308
              (Packed53.rangeOne case6Row_307_ok)
              (Packed53.rangeOne case6Row_308_ok))))
        (Packed53.rangeSplit 312
          (Packed53.rangeSplit 310
            (Packed53.rangeOne case6Row_309_ok)
            (Packed53.rangeSplit 311
              (Packed53.rangeOne case6Row_310_ok)
              (Packed53.rangeOne case6Row_311_ok)))
          (Packed53.rangeSplit 313
            (Packed53.rangeOne case6Row_312_ok)
            (Packed53.rangeSplit 314
              (Packed53.rangeOne case6Row_313_ok)
              (Packed53.rangeOne case6Row_314_ok)))))))

end Conjectures.Erdos.P931
