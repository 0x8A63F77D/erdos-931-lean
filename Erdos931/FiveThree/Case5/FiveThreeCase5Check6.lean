module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case5.FiveThreeCase5NAll

@[expose] public section
namespace Conjectures.Erdos.P931
set_option maxHeartbeats 2000000 in
theorem case5ProductBatch300 : ((((Packed53.product 1397 300 (case5Dot0 0x100000000000000000000 0x401 0xaffaacdbae36b0d0116b9649c621391d58e76a7183d3a33ec2e510d69139f629cbf301c03d100400)) && (Packed53.product 1397 301 (case5Dot0 0x100000000000000000000 0x401 0x674de87819ef834fb895c4514bf0a1bc8e6c10b4545b88a5c3f3c52e238d501126660ff040100000))) && ((Packed53.product 1397 302 (case5Dot0 0x100000000000000000000 0x100401c07 0xdaa40f36f762a5ed36ffe08465d96329dafe5d80f65fa95d9438cafe9d7fe6a3dc43c0ed500f8401)) && ((Packed53.product 1397 303 (case5Dot0 0x100000000000000000000 0x3c0fc030060180280a00f03c05415 0x3791808e7bb1955695af2d20f3001800e77335948aebc9404abf95c8923d70b2d7803c8004002001)) && (Packed53.product 1397 304 (case5Dot0 0x100000000000000000000 0xf03c0781ec030040100140500601801c07 0x3791808e7bb1955695af2d20f3001800e77335948aebc9404abf95c8923d70b2d7803c8004002001))))) && (((Packed53.product 1397 305 (case5Dot0 0x100000000000000000000 0xf03c0781ec030040100140500601801c07 0x980293f6c51fb58ab51c034bc7e03cdea97cbb28668d8f086fc85b31c23da1b5e4b01e3001000400)) && (Packed53.product 1397 306 (case5Dot0 0x100000000000000000000 0x3c0f00f03c03c0f4010010040040100100400401 0x3791808e7bb1955695af2d20f3001800e77335948aebc9404abf95c8923d70b2d7803c8004002001))) && ((Packed53.product 1397 307 (case5Dot0 0x100000000000000000000 0x3c0f00f03c03c0f4010010040040100100400401 0x980293f6c51fb58ab51c034bc7e03cdea97cbb28668d8f086fc85b31c23da1b5e4b01e3001000400)) && ((Packed53.product 1397 308 (case5Dot0 0x100000000000000000000 0x3c0f00f03c03c0f4010010040040100100400401 0x20f00adef37274182c9c241f39db3cbb507cb8fd98ea836702dbe300e236f9f8412d800600100000)) && (Packed53.product 1397 309 (case5Dot0 0x10000000000000000000000000 0x401 0xdaa40f36f762a5ed36ffe08465d96329dafe5d80f65fa95d9438cafe9d7fe6a3dc43c0ed500f8401)))))) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem case5ProductBatch310 : ((((Packed53.product 1397 310 (case5Dot0 0x10000000000000000000000000 0x3c0f00f03c03c0f4010010040040100100400401 0x3791808e7bb1955695af2d20f3001800e77335948aebc9404abf95c8923d70b2d7803c8004002001)) && (Packed53.product 1397 311 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x1))) && ((Packed53.product 1397 312 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x400)) && ((Packed53.product 1397 313 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x100000)) && (Packed53.product 1397 314 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x40000000))))) && (((Packed53.product 1397 315 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x10000000000)) && (Packed53.product 1397 316 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x4000000000000))) && ((Packed53.product 1397 317 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x1000000000000000)) && ((Packed53.product 1397 318 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x400000000000000000)) && (Packed53.product 1397 319 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x100000000000000000000)))))) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem case5ProductBatch320 : ((((Packed53.product 1397 320 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x40000000000000000000000)) && (Packed53.product 1397 321 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x10000000000000000000000000))) && ((Packed53.product 1397 322 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x4000000000000000000000000000)) && ((Packed53.product 1397 323 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x1000000000000000000000000000000)) && (Packed53.product 1397 324 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x400000000000000000000000000000000))))) && (((Packed53.product 1397 325 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x100000000000000000000000000000000000)) && (Packed53.product 1397 326 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x40000000000000000000000000000000000000))) && ((Packed53.product 1397 327 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x10000000000000000000000000000000000000000)) && ((Packed53.product 1397 328 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x4000000000000000000000000000000000000000000)) && (Packed53.product 1397 329 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x1000000000000000000000000000000000000000000000)))))) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem case5ProductBatch330 : ((((Packed53.product 1397 330 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x400000000000000000000000000000000000000000000000)) && (Packed53.product 1397 331 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x100000000000000000000000000000000000000000000000000))) && ((Packed53.product 1397 332 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x40000000000000000000000000000000000000000000000000000)) && ((Packed53.product 1397 333 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100401c07 0x3cba71467a99d942e52e6c7d9fc02a3f9af0f1fbe21766d35b3daff12ba05dd8a97738b0e4006001)) && (Packed53.product 1397 334 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100401c07 0xb759c38043ccb0679d2e727dbdc8231d44788d528d432113a65b6e4463d6b925b1532ab3c3000400))))) && (((Packed53.product 1397 335 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100401c07 0x5314d74d6159d15bb1b7bd26dda0a12ab77d5de45dddc044ac089875ffae954fc01dad1200100000)) && (Packed53.product 1397 336 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100401c07 0x67a7a0c69476efd49febb56a51db1de34550d3df5aaf066488be65cca2479300eb2c600040000000))) && ((Packed53.product 1397 337 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100401c07 0x5d768bb52a5cd9474d3a1b689e25fda40ea6b1b7c8b9f6e909a30028aca7846381e0010000000000)) && ((Packed53.product 1397 338 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100401c07 0xbf5ca1ca99c072e8c6d55abbbe7e5e1494a143b8bef42ac56266065e28f1f9490004000000000000)) && (Packed53.product 1397 339 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100401c07 0x323a04f829f19d289b7c897419fb2090f055d6110fa7bff30045f5d8be12a001000000000000000)))))) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem case5ProductBatch340 : ((((Packed53.product 1397 340 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100401c07 0x36a926560e9237aafc0be9a64cd0f736f728e40968a0d12b7e7cc548b0c000400000000000000000)) && (Packed53.product 1397 341 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100401c07 0xc42fa2341a39607a67103d8ed4382b52413e1b4497a7aae0f49b2b73600100000000000000000000))) && ((Packed53.product 1397 342 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100401c07 0xea9e2f46a003acb1e1fb712568bd7150d182b97e0cbc8d74514f5968adc5907e82f44398d1e0c001)) && ((Packed53.product 1397 343 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100401c07 0xcc0314f5882185d8def69f4beab99644c696e32062bbb0b3096b9f90a644ec87d53daad686000400)) && (Packed53.product 1397 344 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100401c07 0x3c7b152dc0b1b8412efb792c9a20367f67776674b5689f4df634a0a8917e321619aa2cb3c9003001))))) && (((Packed53.product 1397 345 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100401c07 0x8b51dd2c5153ade46053fc821f45ade9ba929f5a3a4d761f6ae5b366e4f716a9beb5a6c01800400)) && (Packed53.product 1397 346 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100401c07 0x88c8fadca716f02e44217996eec73c28ce5b5cbbdd9153b092dbc2522723d990c1ff600900100000))) && ((Packed53.product 1397 347 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100401c07 0xc978043601db0b144f5dc536cbbd9e1a54660d615e2fdf25e97631961d2e484fe6bc300040000000)) && ((Packed53.product 1397 348 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100401c07 0xc03b1a99c04af84e9afb836c95a4367d2778627447289079f6c7e0a7357eca56161e2c48890f9401)) && (Packed53.product 1397 349 (case5Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100401c07 0x88a0dd12c15044e45ec3ff6f1f797dea37929fca39a4761fbae63e66da271548be8976c3d900400)))))) = true := by decide +kernel

def case5MRow_300 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_300_bind : case5MRow_300 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 300 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_300_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 300 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_300_ok : checkLimbsB 32 4294967296 1009 1397 300 0 (spComb 0 case5MRow_300 case5NPacked) = true := case5ProductAt case5Segment1 140 (by decide) ⟨0, 8, 0, false, 1, 1, -16, 1, 1⟩ rfl case5Factor0_299 case5Factor1_0 case5Factor2_23 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch300).1).1).1

def case5MRow_301 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_301_bind : case5MRow_301 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 301 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_301_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 301 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_301_ok : checkLimbsB 32 4294967296 1009 1397 301 0 (spComb 0 case5MRow_301 case5NPacked) = true := case5ProductAt case5Segment1 141 (by decide) ⟨0, 8, 0, false, 1, 1, -16, 1, 2⟩ rfl case5Factor0_299 case5Factor1_0 case5Factor2_24 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch300).1).1).2

def case5MRow_302 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_302_bind : case5MRow_302 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 302 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_302_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 302 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_302_ok : checkLimbsB 32 4294967296 1009 1397 302 0 (spComb 0 case5MRow_302 case5NPacked) = true := case5ProductAt case5Segment1 142 (by decide) ⟨0, 8, 1, false, 1, 1, -16, 1, 0⟩ rfl case5Factor0_299 case5Factor1_22 case5Factor2_22 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch300).1).2).1

def case5MRow_303 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_303_bind : case5MRow_303 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 303 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_303_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 303 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_303_ok : checkLimbsB 32 4294967296 1009 1397 303 0 (spComb 0 case5MRow_303 case5NPacked) = true := case5ProductAt case5Segment1 143 (by decide) ⟨0, 8, 5, true, 1, 1, 8, 1, 0⟩ rfl case5Factor0_299 case5Factor1_86 case5Factor2_37 (case5BatchSplit (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch300).1).2).2).1

def case5MRow_304 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_304_bind : case5MRow_304 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 304 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_304_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 304 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_304_ok : checkLimbsB 32 4294967296 1009 1397 304 0 (spComb 0 case5MRow_304 case5NPacked) = true := case5ProductAt case5Segment1 144 (by decide) ⟨0, 8, 6, true, 1, 1, 8, 1, 0⟩ rfl case5Factor0_299 case5Factor1_102 case5Factor2_37 (case5BatchSplit (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch300).1).2).2).2

def case5MRow_305 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_305_bind : case5MRow_305 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 305 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_305_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 305 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_305_ok : checkLimbsB 32 4294967296 1009 1397 305 0 (spComb 0 case5MRow_305 case5NPacked) = true := case5ProductAt case5Segment1 145 (by decide) ⟨0, 8, 6, true, 1, 1, 8, 1, 1⟩ rfl case5Factor0_299 case5Factor1_102 case5Factor2_38 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch300).2).1).1

def case5MRow_306 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_306_bind : case5MRow_306 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 306 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_306_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 306 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_306_ok : checkLimbsB 32 4294967296 1009 1397 306 0 (spComb 0 case5MRow_306 case5NPacked) = true := case5ProductAt case5Segment1 146 (by decide) ⟨0, 8, 7, true, 1, 1, 8, 1, 0⟩ rfl case5Factor0_299 case5Factor1_121 case5Factor2_37 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch300).2).1).2

def case5MRow_307 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_307_bind : case5MRow_307 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 307 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_307_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 307 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_307_ok : checkLimbsB 32 4294967296 1009 1397 307 0 (spComb 0 case5MRow_307 case5NPacked) = true := case5ProductAt case5Segment1 147 (by decide) ⟨0, 8, 7, true, 1, 1, 8, 1, 1⟩ rfl case5Factor0_299 case5Factor1_121 case5Factor2_38 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch300).2).2).1

def case5MRow_308 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_308_bind : case5MRow_308 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 308 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_308_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 308 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_308_ok : checkLimbsB 32 4294967296 1009 1397 308 0 (spComb 0 case5MRow_308 case5NPacked) = true := case5ProductAt case5Segment1 148 (by decide) ⟨0, 8, 7, true, 1, 1, 8, 1, 2⟩ rfl case5Factor0_299 case5Factor1_121 case5Factor2_39 (case5BatchSplit (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch300).2).2).2).1

def case5MRow_309 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_309_bind : case5MRow_309 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 309 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_309_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 309 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_309_ok : checkLimbsB 32 4294967296 1009 1397 309 0 (spComb 0 case5MRow_309 case5NPacked) = true := case5ProductAt case5Segment1 149 (by decide) ⟨0, 10, 0, false, 1, 1, -16, 1, 0⟩ rfl case5Factor0_309 case5Factor1_0 case5Factor2_22 (case5BatchSplit (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch300).2).2).2).2

def case5MRow_310 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_310_bind : case5MRow_310 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 310 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_310_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 310 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_310_ok : checkLimbsB 32 4294967296 1009 1397 310 0 (spComb 0 case5MRow_310 case5NPacked) = true := case5ProductAt case5Segment1 150 (by decide) ⟨0, 10, 7, true, 1, 1, 8, 1, 0⟩ rfl case5Factor0_309 case5Factor1_121 case5Factor2_37 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch310).1).1).1

def case5MRow_311 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_311_bind : case5MRow_311 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 311 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_311_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 311 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_311_ok : checkLimbsB 32 4294967296 1009 1397 311 0 (spComb 0 case5MRow_311 case5NPacked) = true := case5ProductAt case5Segment1 151 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 0⟩ rfl case5Factor0_311 case5Factor1_0 case5Factor2_0 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch310).1).1).2

def case5MRow_312 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_312_bind : case5MRow_312 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 312 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_312_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 312 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_312_ok : checkLimbsB 32 4294967296 1009 1397 312 0 (spComb 0 case5MRow_312 case5NPacked) = true := case5ProductAt case5Segment1 152 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 1⟩ rfl case5Factor0_311 case5Factor1_0 case5Factor2_1 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch310).1).2).1

def case5MRow_313 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_313_bind : case5MRow_313 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 313 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_313_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 313 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_313_ok : checkLimbsB 32 4294967296 1009 1397 313 0 (spComb 0 case5MRow_313 case5NPacked) = true := case5ProductAt case5Segment1 153 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 2⟩ rfl case5Factor0_311 case5Factor1_0 case5Factor2_2 (case5BatchSplit (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch310).1).2).2).1

def case5MRow_314 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_314_bind : case5MRow_314 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 314 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_314_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 314 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_314_ok : checkLimbsB 32 4294967296 1009 1397 314 0 (spComb 0 case5MRow_314 case5NPacked) = true := case5ProductAt case5Segment1 154 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 3⟩ rfl case5Factor0_311 case5Factor1_0 case5Factor2_3 (case5BatchSplit (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch310).1).2).2).2

def case5MRow_315 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_315_bind : case5MRow_315 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 315 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_315_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 315 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_315_ok : checkLimbsB 32 4294967296 1009 1397 315 0 (spComb 0 case5MRow_315 case5NPacked) = true := case5ProductAt case5Segment1 155 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 4⟩ rfl case5Factor0_311 case5Factor1_0 case5Factor2_4 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch310).2).1).1

def case5MRow_316 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_316_bind : case5MRow_316 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 316 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_316_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 316 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_316_ok : checkLimbsB 32 4294967296 1009 1397 316 0 (spComb 0 case5MRow_316 case5NPacked) = true := case5ProductAt case5Segment1 156 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 5⟩ rfl case5Factor0_311 case5Factor1_0 case5Factor2_5 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch310).2).1).2

def case5MRow_317 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_317_bind : case5MRow_317 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 317 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_317_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 317 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_317_ok : checkLimbsB 32 4294967296 1009 1397 317 0 (spComb 0 case5MRow_317 case5NPacked) = true := case5ProductAt case5Segment1 157 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 6⟩ rfl case5Factor0_311 case5Factor1_0 case5Factor2_6 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch310).2).2).1

def case5MRow_318 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_318_bind : case5MRow_318 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 318 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_318_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 318 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_318_ok : checkLimbsB 32 4294967296 1009 1397 318 0 (spComb 0 case5MRow_318 case5NPacked) = true := case5ProductAt case5Segment1 158 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 7⟩ rfl case5Factor0_311 case5Factor1_0 case5Factor2_7 (case5BatchSplit (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch310).2).2).2).1

def case5MRow_319 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_319_bind : case5MRow_319 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 319 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_319_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 319 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_319_ok : checkLimbsB 32 4294967296 1009 1397 319 0 (spComb 0 case5MRow_319 case5NPacked) = true := case5ProductAt case5Segment1 159 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 8⟩ rfl case5Factor0_311 case5Factor1_0 case5Factor2_8 (case5BatchSplit (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch310).2).2).2).2

def case5MRow_320 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_320_bind : case5MRow_320 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 320 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_320_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 320 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_320_ok : checkLimbsB 32 4294967296 1009 1397 320 0 (spComb 0 case5MRow_320 case5NPacked) = true := case5ProductAt case5Segment2 0 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 9⟩ rfl case5Factor0_311 case5Factor1_0 case5Factor2_9 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch320).1).1).1

def case5MRow_321 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_321_bind : case5MRow_321 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 321 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_321_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 321 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_321_ok : checkLimbsB 32 4294967296 1009 1397 321 0 (spComb 0 case5MRow_321 case5NPacked) = true := case5ProductAt case5Segment2 1 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 10⟩ rfl case5Factor0_311 case5Factor1_0 case5Factor2_10 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch320).1).1).2

def case5MRow_322 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_322_bind : case5MRow_322 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 322 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_322_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 322 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_322_ok : checkLimbsB 32 4294967296 1009 1397 322 0 (spComb 0 case5MRow_322 case5NPacked) = true := case5ProductAt case5Segment2 2 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 11⟩ rfl case5Factor0_311 case5Factor1_0 case5Factor2_11 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch320).1).2).1

def case5MRow_323 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_323_bind : case5MRow_323 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 323 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_323_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 323 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_323_ok : checkLimbsB 32 4294967296 1009 1397 323 0 (spComb 0 case5MRow_323 case5NPacked) = true := case5ProductAt case5Segment2 3 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 12⟩ rfl case5Factor0_311 case5Factor1_0 case5Factor2_12 (case5BatchSplit (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch320).1).2).2).1

def case5MRow_324 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_324_bind : case5MRow_324 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 324 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_324_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 324 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_324_ok : checkLimbsB 32 4294967296 1009 1397 324 0 (spComb 0 case5MRow_324 case5NPacked) = true := case5ProductAt case5Segment2 4 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 13⟩ rfl case5Factor0_311 case5Factor1_0 case5Factor2_13 (case5BatchSplit (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch320).1).2).2).2

def case5MRow_325 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_325_bind : case5MRow_325 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 325 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_325_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 325 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_325_ok : checkLimbsB 32 4294967296 1009 1397 325 0 (spComb 0 case5MRow_325 case5NPacked) = true := case5ProductAt case5Segment2 5 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 14⟩ rfl case5Factor0_311 case5Factor1_0 case5Factor2_14 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch320).2).1).1

def case5MRow_326 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_326_bind : case5MRow_326 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_326_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 326 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_326_ok : checkLimbsB 32 4294967296 1009 1397 326 0 (spComb 0 case5MRow_326 case5NPacked) = true := case5ProductAt case5Segment2 6 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 15⟩ rfl case5Factor0_311 case5Factor1_0 case5Factor2_15 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch320).2).1).2

def case5MRow_327 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_327_bind : case5MRow_327 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_327_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 327 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_327_ok : checkLimbsB 32 4294967296 1009 1397 327 0 (spComb 0 case5MRow_327 case5NPacked) = true := case5ProductAt case5Segment2 7 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 16⟩ rfl case5Factor0_311 case5Factor1_0 case5Factor2_16 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch320).2).2).1

def case5MRow_328 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_328_bind : case5MRow_328 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_328_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 328 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_328_ok : checkLimbsB 32 4294967296 1009 1397 328 0 (spComb 0 case5MRow_328 case5NPacked) = true := case5ProductAt case5Segment2 8 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 17⟩ rfl case5Factor0_311 case5Factor1_0 case5Factor2_17 (case5BatchSplit (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch320).2).2).2).1

def case5MRow_329 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_329_bind : case5MRow_329 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_329_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 329 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_329_ok : checkLimbsB 32 4294967296 1009 1397 329 0 (spComb 0 case5MRow_329 case5NPacked) = true := case5ProductAt case5Segment2 9 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 18⟩ rfl case5Factor0_311 case5Factor1_0 case5Factor2_18 (case5BatchSplit (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch320).2).2).2).2

def case5MRow_330 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_330_bind : case5MRow_330 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_330_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 330 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_330_ok : checkLimbsB 32 4294967296 1009 1397 330 0 (spComb 0 case5MRow_330 case5NPacked) = true := case5ProductAt case5Segment2 10 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 19⟩ rfl case5Factor0_311 case5Factor1_0 case5Factor2_19 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch330).1).1).1

def case5MRow_331 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_331_bind : case5MRow_331 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_331_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 331 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_331_ok : checkLimbsB 32 4294967296 1009 1397 331 0 (spComb 0 case5MRow_331 case5NPacked) = true := case5ProductAt case5Segment2 11 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 20⟩ rfl case5Factor0_311 case5Factor1_0 case5Factor2_20 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch330).1).1).2

def case5MRow_332 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_332_bind : case5MRow_332 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_332_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 332 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_332_ok : checkLimbsB 32 4294967296 1009 1397 332 0 (spComb 0 case5MRow_332 case5NPacked) = true := case5ProductAt case5Segment2 12 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 21⟩ rfl case5Factor0_311 case5Factor1_0 case5Factor2_21 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch330).1).2).1

def case5MRow_333 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_333_bind : case5MRow_333 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_333_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 333 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_333_ok : checkLimbsB 32 4294967296 1009 1397 333 0 (spComb 0 case5MRow_333 case5NPacked) = true := case5ProductAt case5Segment2 13 (by decide) ⟨1, 0, 1, false, 1, 1, 24, 1, 0⟩ rfl case5Factor0_311 case5Factor1_22 case5Factor2_333 (case5BatchSplit (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch330).1).2).2).1

def case5MRow_334 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_334_bind : case5MRow_334 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_334_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 334 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_334_ok : checkLimbsB 32 4294967296 1009 1397 334 0 (spComb 0 case5MRow_334 case5NPacked) = true := case5ProductAt case5Segment2 14 (by decide) ⟨1, 0, 1, false, 1, 1, 24, 1, 1⟩ rfl case5Factor0_311 case5Factor1_22 case5Factor2_334 (case5BatchSplit (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch330).1).2).2).2

def case5MRow_335 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_335_bind : case5MRow_335 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_335_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 335 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_335_ok : checkLimbsB 32 4294967296 1009 1397 335 0 (spComb 0 case5MRow_335 case5NPacked) = true := case5ProductAt case5Segment2 15 (by decide) ⟨1, 0, 1, false, 1, 1, 24, 1, 2⟩ rfl case5Factor0_311 case5Factor1_22 case5Factor2_335 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch330).2).1).1

def case5MRow_336 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_336_bind : case5MRow_336 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_336_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 336 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_336_ok : checkLimbsB 32 4294967296 1009 1397 336 0 (spComb 0 case5MRow_336 case5NPacked) = true := case5ProductAt case5Segment2 16 (by decide) ⟨1, 0, 1, false, 1, 1, 24, 1, 3⟩ rfl case5Factor0_311 case5Factor1_22 case5Factor2_336 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch330).2).1).2

def case5MRow_337 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_337_bind : case5MRow_337 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_337_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 337 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_337_ok : checkLimbsB 32 4294967296 1009 1397 337 0 (spComb 0 case5MRow_337 case5NPacked) = true := case5ProductAt case5Segment2 17 (by decide) ⟨1, 0, 1, false, 1, 1, 24, 1, 4⟩ rfl case5Factor0_311 case5Factor1_22 case5Factor2_337 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch330).2).2).1

def case5MRow_338 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_338_bind : case5MRow_338 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_338_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 338 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_338_ok : checkLimbsB 32 4294967296 1009 1397 338 0 (spComb 0 case5MRow_338 case5NPacked) = true := case5ProductAt case5Segment2 18 (by decide) ⟨1, 0, 1, false, 1, 1, 24, 1, 5⟩ rfl case5Factor0_311 case5Factor1_22 case5Factor2_338 (case5BatchSplit (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch330).2).2).2).1

def case5MRow_339 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_339_bind : case5MRow_339 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_339_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 339 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_339_ok : checkLimbsB 32 4294967296 1009 1397 339 0 (spComb 0 case5MRow_339 case5NPacked) = true := case5ProductAt case5Segment2 19 (by decide) ⟨1, 0, 1, false, 1, 1, 24, 1, 6⟩ rfl case5Factor0_311 case5Factor1_22 case5Factor2_339 (case5BatchSplit (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch330).2).2).2).2

def case5MRow_340 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_340_bind : case5MRow_340 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_340_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 340 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_340_ok : checkLimbsB 32 4294967296 1009 1397 340 0 (spComb 0 case5MRow_340 case5NPacked) = true := case5ProductAt case5Segment2 20 (by decide) ⟨1, 0, 1, false, 1, 1, 24, 1, 7⟩ rfl case5Factor0_311 case5Factor1_22 case5Factor2_340 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch340).1).1).1

def case5MRow_341 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_341_bind : case5MRow_341 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_341_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 341 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_341_ok : checkLimbsB 32 4294967296 1009 1397 341 0 (spComb 0 case5MRow_341 case5NPacked) = true := case5ProductAt case5Segment2 21 (by decide) ⟨1, 0, 1, false, 1, 1, 24, 1, 8⟩ rfl case5Factor0_311 case5Factor1_22 case5Factor2_341 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch340).1).1).2

def case5MRow_342 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_342_bind : case5MRow_342 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_342_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 342 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_342_ok : checkLimbsB 32 4294967296 1009 1397 342 0 (spComb 0 case5MRow_342 case5NPacked) = true := case5ProductAt case5Segment2 22 (by decide) ⟨1, 0, 1, false, 1, 2, 48, 1, 0⟩ rfl case5Factor0_311 case5Factor1_22 case5Factor2_342 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch340).1).2).1

def case5MRow_343 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_343_bind : case5MRow_343 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_343_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 343 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_343_ok : checkLimbsB 32 4294967296 1009 1397 343 0 (spComb 0 case5MRow_343 case5NPacked) = true := case5ProductAt case5Segment2 23 (by decide) ⟨1, 0, 1, false, 1, 2, 48, 1, 1⟩ rfl case5Factor0_311 case5Factor1_22 case5Factor2_343 (case5BatchSplit (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch340).1).2).2).1

def case5MRow_344 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_344_bind : case5MRow_344 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_344_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 344 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_344_ok : checkLimbsB 32 4294967296 1009 1397 344 0 (spComb 0 case5MRow_344 case5NPacked) = true := case5ProductAt case5Segment2 24 (by decide) ⟨1, 0, 1, false, 2, 1, 12, 1, 0⟩ rfl case5Factor0_311 case5Factor1_22 case5Factor2_344 (case5BatchSplit (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch340).1).2).2).2

def case5MRow_345 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_345_bind : case5MRow_345 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_345_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 345 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_345_ok : checkLimbsB 32 4294967296 1009 1397 345 0 (spComb 0 case5MRow_345 case5NPacked) = true := case5ProductAt case5Segment2 25 (by decide) ⟨1, 0, 1, false, 2, 1, 12, 1, 1⟩ rfl case5Factor0_311 case5Factor1_22 case5Factor2_345 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch340).2).1).1

def case5MRow_346 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_346_bind : case5MRow_346 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_346_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 346 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_346_ok : checkLimbsB 32 4294967296 1009 1397 346 0 (spComb 0 case5MRow_346 case5NPacked) = true := case5ProductAt case5Segment2 26 (by decide) ⟨1, 0, 1, false, 2, 1, 12, 1, 2⟩ rfl case5Factor0_311 case5Factor1_22 case5Factor2_346 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch340).2).1).2

def case5MRow_347 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_347_bind : case5MRow_347 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_347_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 347 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_347_ok : checkLimbsB 32 4294967296 1009 1397 347 0 (spComb 0 case5MRow_347 case5NPacked) = true := case5ProductAt case5Segment2 27 (by decide) ⟨1, 0, 1, false, 2, 1, 12, 1, 3⟩ rfl case5Factor0_311 case5Factor1_22 case5Factor2_347 (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch340).2).2).1

def case5MRow_348 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_348_bind : case5MRow_348 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_348_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 348 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_348_ok : checkLimbsB 32 4294967296 1009 1397 348 0 (spComb 0 case5MRow_348 case5NPacked) = true := case5ProductAt case5Segment2 28 (by decide) ⟨1, 0, 1, true, 1, 1, -12, 1, 0⟩ rfl case5Factor0_311 case5Factor1_22 case5Factor2_348 (case5BatchSplit (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch340).2).2).2).1

def case5MRow_349 : List ℕ := case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case5MRow_349_bind : case5MRow_349 = case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD 349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case5NBound_349_ok : checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD 349 0) = true := Packed53.bound_at case5InverseBounds case5NPacked_length (by decide)
theorem case5Row_349_ok : checkLimbsB 32 4294967296 1009 1397 349 0 (spComb 0 case5MRow_349 case5NPacked) = true := case5ProductAt case5Segment2 29 (by decide) ⟨1, 0, 1, true, 1, 1, -12, 1, 1⟩ rfl case5Factor0_311 case5Factor1_22 case5Factor2_349 (case5BatchSplit (case5BatchSplit (case5BatchSplit (case5BatchSplit case5ProductBatch340).2).2).2).2

def case5MRows_6 : List (List ℕ) := [
  case5MRow_300, case5MRow_301, case5MRow_302, case5MRow_303, case5MRow_304, case5MRow_305, case5MRow_306, case5MRow_307,
  case5MRow_308, case5MRow_309, case5MRow_310, case5MRow_311, case5MRow_312, case5MRow_313, case5MRow_314, case5MRow_315,
  case5MRow_316, case5MRow_317, case5MRow_318, case5MRow_319, case5MRow_320, case5MRow_321, case5MRow_322, case5MRow_323,
  case5MRow_324, case5MRow_325, case5MRow_326, case5MRow_327, case5MRow_328, case5MRow_329, case5MRow_330, case5MRow_331,
  case5MRow_332, case5MRow_333, case5MRow_334, case5MRow_335, case5MRow_336, case5MRow_337, case5MRow_338, case5MRow_339,
  case5MRow_340, case5MRow_341, case5MRow_342, case5MRow_343, case5MRow_344, case5MRow_345, case5MRow_346, case5MRow_347,
  case5MRow_348, case5MRow_349
]
theorem case5MRows_6_len : case5MRows_6.length = 50 := by simp only [case5MRows_6, List.length_cons, List.length_nil]

theorem case5NBound_c6 (i : ℕ) (h1 : 300 ≤ i) (h2 : i < 350) :
    checkLimbBoundB 32 4294967296 1009 1397 (case5NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 325
    (Packed53.rangeSplit 312
      (Packed53.rangeSplit 306
        (Packed53.rangeSplit 303
          (Packed53.rangeSplit 301
            (Packed53.rangeOne case5NBound_300_ok)
            (Packed53.rangeSplit 302
              (Packed53.rangeOne case5NBound_301_ok)
              (Packed53.rangeOne case5NBound_302_ok)))
          (Packed53.rangeSplit 304
            (Packed53.rangeOne case5NBound_303_ok)
            (Packed53.rangeSplit 305
              (Packed53.rangeOne case5NBound_304_ok)
              (Packed53.rangeOne case5NBound_305_ok))))
        (Packed53.rangeSplit 309
          (Packed53.rangeSplit 307
            (Packed53.rangeOne case5NBound_306_ok)
            (Packed53.rangeSplit 308
              (Packed53.rangeOne case5NBound_307_ok)
              (Packed53.rangeOne case5NBound_308_ok)))
          (Packed53.rangeSplit 310
            (Packed53.rangeOne case5NBound_309_ok)
            (Packed53.rangeSplit 311
              (Packed53.rangeOne case5NBound_310_ok)
              (Packed53.rangeOne case5NBound_311_ok)))))
      (Packed53.rangeSplit 318
        (Packed53.rangeSplit 315
          (Packed53.rangeSplit 313
            (Packed53.rangeOne case5NBound_312_ok)
            (Packed53.rangeSplit 314
              (Packed53.rangeOne case5NBound_313_ok)
              (Packed53.rangeOne case5NBound_314_ok)))
          (Packed53.rangeSplit 316
            (Packed53.rangeOne case5NBound_315_ok)
            (Packed53.rangeSplit 317
              (Packed53.rangeOne case5NBound_316_ok)
              (Packed53.rangeOne case5NBound_317_ok))))
        (Packed53.rangeSplit 321
          (Packed53.rangeSplit 319
            (Packed53.rangeOne case5NBound_318_ok)
            (Packed53.rangeSplit 320
              (Packed53.rangeOne case5NBound_319_ok)
              (Packed53.rangeOne case5NBound_320_ok)))
          (Packed53.rangeSplit 323
            (Packed53.rangeSplit 322
              (Packed53.rangeOne case5NBound_321_ok)
              (Packed53.rangeOne case5NBound_322_ok))
            (Packed53.rangeSplit 324
              (Packed53.rangeOne case5NBound_323_ok)
              (Packed53.rangeOne case5NBound_324_ok))))))
    (Packed53.rangeSplit 337
      (Packed53.rangeSplit 331
        (Packed53.rangeSplit 328
          (Packed53.rangeSplit 326
            (Packed53.rangeOne case5NBound_325_ok)
            (Packed53.rangeSplit 327
              (Packed53.rangeOne case5NBound_326_ok)
              (Packed53.rangeOne case5NBound_327_ok)))
          (Packed53.rangeSplit 329
            (Packed53.rangeOne case5NBound_328_ok)
            (Packed53.rangeSplit 330
              (Packed53.rangeOne case5NBound_329_ok)
              (Packed53.rangeOne case5NBound_330_ok))))
        (Packed53.rangeSplit 334
          (Packed53.rangeSplit 332
            (Packed53.rangeOne case5NBound_331_ok)
            (Packed53.rangeSplit 333
              (Packed53.rangeOne case5NBound_332_ok)
              (Packed53.rangeOne case5NBound_333_ok)))
          (Packed53.rangeSplit 335
            (Packed53.rangeOne case5NBound_334_ok)
            (Packed53.rangeSplit 336
              (Packed53.rangeOne case5NBound_335_ok)
              (Packed53.rangeOne case5NBound_336_ok)))))
      (Packed53.rangeSplit 343
        (Packed53.rangeSplit 340
          (Packed53.rangeSplit 338
            (Packed53.rangeOne case5NBound_337_ok)
            (Packed53.rangeSplit 339
              (Packed53.rangeOne case5NBound_338_ok)
              (Packed53.rangeOne case5NBound_339_ok)))
          (Packed53.rangeSplit 341
            (Packed53.rangeOne case5NBound_340_ok)
            (Packed53.rangeSplit 342
              (Packed53.rangeOne case5NBound_341_ok)
              (Packed53.rangeOne case5NBound_342_ok))))
        (Packed53.rangeSplit 346
          (Packed53.rangeSplit 344
            (Packed53.rangeOne case5NBound_343_ok)
            (Packed53.rangeSplit 345
              (Packed53.rangeOne case5NBound_344_ok)
              (Packed53.rangeOne case5NBound_345_ok)))
          (Packed53.rangeSplit 348
            (Packed53.rangeSplit 347
              (Packed53.rangeOne case5NBound_346_ok)
              (Packed53.rangeOne case5NBound_347_ok))
            (Packed53.rangeSplit 349
              (Packed53.rangeOne case5NBound_348_ok)
              (Packed53.rangeOne case5NBound_349_ok)))))))

theorem case5MRow_bind_c6 (i : ℕ) (h1 : 300 ≤ i) (h2 : i < 350) :
    case5MRows_6.getD (i - 300) [] =
      case5PivLow.map (entryMod53 1009 21 7 (case5Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 325
    (Packed53.rangeSplit 312
      (Packed53.rangeSplit 306
        (Packed53.rangeSplit 303
          (Packed53.rangeSplit 301
            (Packed53.rangeOne case5MRow_300_bind)
            (Packed53.rangeSplit 302
              (Packed53.rangeOne case5MRow_301_bind)
              (Packed53.rangeOne case5MRow_302_bind)))
          (Packed53.rangeSplit 304
            (Packed53.rangeOne case5MRow_303_bind)
            (Packed53.rangeSplit 305
              (Packed53.rangeOne case5MRow_304_bind)
              (Packed53.rangeOne case5MRow_305_bind))))
        (Packed53.rangeSplit 309
          (Packed53.rangeSplit 307
            (Packed53.rangeOne case5MRow_306_bind)
            (Packed53.rangeSplit 308
              (Packed53.rangeOne case5MRow_307_bind)
              (Packed53.rangeOne case5MRow_308_bind)))
          (Packed53.rangeSplit 310
            (Packed53.rangeOne case5MRow_309_bind)
            (Packed53.rangeSplit 311
              (Packed53.rangeOne case5MRow_310_bind)
              (Packed53.rangeOne case5MRow_311_bind)))))
      (Packed53.rangeSplit 318
        (Packed53.rangeSplit 315
          (Packed53.rangeSplit 313
            (Packed53.rangeOne case5MRow_312_bind)
            (Packed53.rangeSplit 314
              (Packed53.rangeOne case5MRow_313_bind)
              (Packed53.rangeOne case5MRow_314_bind)))
          (Packed53.rangeSplit 316
            (Packed53.rangeOne case5MRow_315_bind)
            (Packed53.rangeSplit 317
              (Packed53.rangeOne case5MRow_316_bind)
              (Packed53.rangeOne case5MRow_317_bind))))
        (Packed53.rangeSplit 321
          (Packed53.rangeSplit 319
            (Packed53.rangeOne case5MRow_318_bind)
            (Packed53.rangeSplit 320
              (Packed53.rangeOne case5MRow_319_bind)
              (Packed53.rangeOne case5MRow_320_bind)))
          (Packed53.rangeSplit 323
            (Packed53.rangeSplit 322
              (Packed53.rangeOne case5MRow_321_bind)
              (Packed53.rangeOne case5MRow_322_bind))
            (Packed53.rangeSplit 324
              (Packed53.rangeOne case5MRow_323_bind)
              (Packed53.rangeOne case5MRow_324_bind))))))
    (Packed53.rangeSplit 337
      (Packed53.rangeSplit 331
        (Packed53.rangeSplit 328
          (Packed53.rangeSplit 326
            (Packed53.rangeOne case5MRow_325_bind)
            (Packed53.rangeSplit 327
              (Packed53.rangeOne case5MRow_326_bind)
              (Packed53.rangeOne case5MRow_327_bind)))
          (Packed53.rangeSplit 329
            (Packed53.rangeOne case5MRow_328_bind)
            (Packed53.rangeSplit 330
              (Packed53.rangeOne case5MRow_329_bind)
              (Packed53.rangeOne case5MRow_330_bind))))
        (Packed53.rangeSplit 334
          (Packed53.rangeSplit 332
            (Packed53.rangeOne case5MRow_331_bind)
            (Packed53.rangeSplit 333
              (Packed53.rangeOne case5MRow_332_bind)
              (Packed53.rangeOne case5MRow_333_bind)))
          (Packed53.rangeSplit 335
            (Packed53.rangeOne case5MRow_334_bind)
            (Packed53.rangeSplit 336
              (Packed53.rangeOne case5MRow_335_bind)
              (Packed53.rangeOne case5MRow_336_bind)))))
      (Packed53.rangeSplit 343
        (Packed53.rangeSplit 340
          (Packed53.rangeSplit 338
            (Packed53.rangeOne case5MRow_337_bind)
            (Packed53.rangeSplit 339
              (Packed53.rangeOne case5MRow_338_bind)
              (Packed53.rangeOne case5MRow_339_bind)))
          (Packed53.rangeSplit 341
            (Packed53.rangeOne case5MRow_340_bind)
            (Packed53.rangeSplit 342
              (Packed53.rangeOne case5MRow_341_bind)
              (Packed53.rangeOne case5MRow_342_bind))))
        (Packed53.rangeSplit 346
          (Packed53.rangeSplit 344
            (Packed53.rangeOne case5MRow_343_bind)
            (Packed53.rangeSplit 345
              (Packed53.rangeOne case5MRow_344_bind)
              (Packed53.rangeOne case5MRow_345_bind)))
          (Packed53.rangeSplit 348
            (Packed53.rangeSplit 347
              (Packed53.rangeOne case5MRow_346_bind)
              (Packed53.rangeOne case5MRow_347_bind))
            (Packed53.rangeSplit 349
              (Packed53.rangeOne case5MRow_348_bind)
              (Packed53.rangeOne case5MRow_349_bind)))))))

theorem case5Row_ok_c6 (i : ℕ) (h1 : 300 ≤ i) (h2 : i < 350) :
    checkLimbsB 32 4294967296 1009 1397 i 0 (spComb 0 (case5MRows_6.getD (i - 300) []) case5NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 325
    (Packed53.rangeSplit 312
      (Packed53.rangeSplit 306
        (Packed53.rangeSplit 303
          (Packed53.rangeSplit 301
            (Packed53.rangeOne case5Row_300_ok)
            (Packed53.rangeSplit 302
              (Packed53.rangeOne case5Row_301_ok)
              (Packed53.rangeOne case5Row_302_ok)))
          (Packed53.rangeSplit 304
            (Packed53.rangeOne case5Row_303_ok)
            (Packed53.rangeSplit 305
              (Packed53.rangeOne case5Row_304_ok)
              (Packed53.rangeOne case5Row_305_ok))))
        (Packed53.rangeSplit 309
          (Packed53.rangeSplit 307
            (Packed53.rangeOne case5Row_306_ok)
            (Packed53.rangeSplit 308
              (Packed53.rangeOne case5Row_307_ok)
              (Packed53.rangeOne case5Row_308_ok)))
          (Packed53.rangeSplit 310
            (Packed53.rangeOne case5Row_309_ok)
            (Packed53.rangeSplit 311
              (Packed53.rangeOne case5Row_310_ok)
              (Packed53.rangeOne case5Row_311_ok)))))
      (Packed53.rangeSplit 318
        (Packed53.rangeSplit 315
          (Packed53.rangeSplit 313
            (Packed53.rangeOne case5Row_312_ok)
            (Packed53.rangeSplit 314
              (Packed53.rangeOne case5Row_313_ok)
              (Packed53.rangeOne case5Row_314_ok)))
          (Packed53.rangeSplit 316
            (Packed53.rangeOne case5Row_315_ok)
            (Packed53.rangeSplit 317
              (Packed53.rangeOne case5Row_316_ok)
              (Packed53.rangeOne case5Row_317_ok))))
        (Packed53.rangeSplit 321
          (Packed53.rangeSplit 319
            (Packed53.rangeOne case5Row_318_ok)
            (Packed53.rangeSplit 320
              (Packed53.rangeOne case5Row_319_ok)
              (Packed53.rangeOne case5Row_320_ok)))
          (Packed53.rangeSplit 323
            (Packed53.rangeSplit 322
              (Packed53.rangeOne case5Row_321_ok)
              (Packed53.rangeOne case5Row_322_ok))
            (Packed53.rangeSplit 324
              (Packed53.rangeOne case5Row_323_ok)
              (Packed53.rangeOne case5Row_324_ok))))))
    (Packed53.rangeSplit 337
      (Packed53.rangeSplit 331
        (Packed53.rangeSplit 328
          (Packed53.rangeSplit 326
            (Packed53.rangeOne case5Row_325_ok)
            (Packed53.rangeSplit 327
              (Packed53.rangeOne case5Row_326_ok)
              (Packed53.rangeOne case5Row_327_ok)))
          (Packed53.rangeSplit 329
            (Packed53.rangeOne case5Row_328_ok)
            (Packed53.rangeSplit 330
              (Packed53.rangeOne case5Row_329_ok)
              (Packed53.rangeOne case5Row_330_ok))))
        (Packed53.rangeSplit 334
          (Packed53.rangeSplit 332
            (Packed53.rangeOne case5Row_331_ok)
            (Packed53.rangeSplit 333
              (Packed53.rangeOne case5Row_332_ok)
              (Packed53.rangeOne case5Row_333_ok)))
          (Packed53.rangeSplit 335
            (Packed53.rangeOne case5Row_334_ok)
            (Packed53.rangeSplit 336
              (Packed53.rangeOne case5Row_335_ok)
              (Packed53.rangeOne case5Row_336_ok)))))
      (Packed53.rangeSplit 343
        (Packed53.rangeSplit 340
          (Packed53.rangeSplit 338
            (Packed53.rangeOne case5Row_337_ok)
            (Packed53.rangeSplit 339
              (Packed53.rangeOne case5Row_338_ok)
              (Packed53.rangeOne case5Row_339_ok)))
          (Packed53.rangeSplit 341
            (Packed53.rangeOne case5Row_340_ok)
            (Packed53.rangeSplit 342
              (Packed53.rangeOne case5Row_341_ok)
              (Packed53.rangeOne case5Row_342_ok))))
        (Packed53.rangeSplit 346
          (Packed53.rangeSplit 344
            (Packed53.rangeOne case5Row_343_ok)
            (Packed53.rangeSplit 345
              (Packed53.rangeOne case5Row_344_ok)
              (Packed53.rangeOne case5Row_345_ok)))
          (Packed53.rangeSplit 348
            (Packed53.rangeSplit 347
              (Packed53.rangeOne case5Row_346_ok)
              (Packed53.rangeOne case5Row_347_ok))
            (Packed53.rangeSplit 349
              (Packed53.rangeOne case5Row_348_ok)
              (Packed53.rangeOne case5Row_349_ok)))))))

end Conjectures.Erdos.P931
