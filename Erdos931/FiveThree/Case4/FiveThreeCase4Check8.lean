module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case4.FiveThreeCase4NAll

@[expose] public section
namespace Conjectures.Erdos.P931
set_option maxHeartbeats 2000000 in
theorem case4ProductBatch360 : ((((Packed53.product 1664 360 (case4Dot0 0x100000000000000000000 0x3c0f01e0780b42d03c0f50140180600701c02008 0x980293f6c51fb58ab51c034bc7e03cdea97cbb28668d8f086fc85b31c23da1b5e4b01e3001000400)) && (Packed53.product 1664 361 (case4Dot0 0x100000000000000000000 0x3c0f01e0780b42d03c0f50140180600701c02008 0x20f00adef37274182c9c241f39db3cbb507cb8fd98ea836702dbe300e236f9f8412d800600100000))) && ((Packed53.product 1664 362 (case4Dot0 0x100000000000000000000 0xf03c03c0f00f03c03c0f4010010040040100100400401 0x3791808e7bb1955695af2d20f3001800e77335948aebc9404abf95c8923d70b2d7803c8004002001)) && ((Packed53.product 1664 363 (case4Dot0 0x100000000000000000000 0xf03c03c0f00f03c03c0f4010010040040100100400401 0x980293f6c51fb58ab51c034bc7e03cdea97cbb28668d8f086fc85b31c23da1b5e4b01e3001000400)) && (Packed53.product 1664 364 (case4Dot0 0x100000000000000000000 0xf03c03c0f00f03c03c0f4010010040040100100400401 0x20f00adef37274182c9c241f39db3cbb507cb8fd98ea836702dbe300e236f9f8412d800600100000))))) && (((Packed53.product 1664 365 (case4Dot0 0x100000000000000000000 0xf03c03c0f00f03c03c0f4010010040040100100400401 0xda780e33866cb4148c8f1fa48bbe6df8750be6385d554a19e9b120bac68614896a00200040000000)) && (Packed53.product 1664 366 (case4Dot0 0x10000000000000000000000000 0x401 0xdaa40f36f762a5ed36ffe08465d96329dafe5d80f65fa95d9438cafe9d7fe6a3dc43c0ed500f8401))) && ((Packed53.product 1664 367 (case4Dot0 0x10000000000000000000000000 0x3c0f01e0780b42d03c0f50140180600701c02008 0x3791808e7bb1955695af2d20f3001800e77335948aebc9404abf95c8923d70b2d7803c8004002001)) && ((Packed53.product 1664 368 (case4Dot0 0x10000000000000000000000000 0xf03c03c0f00f03c03c0f4010010040040100100400401 0x3791808e7bb1955695af2d20f3001800e77335948aebc9404abf95c8923d70b2d7803c8004002001)) && (Packed53.product 1664 369 (case4Dot0 0x10000000000000000000000000 0xf03c03c0f00f03c03c0f4010010040040100100400401 0x980293f6c51fb58ab51c034bc7e03cdea97cbb28668d8f086fc85b31c23da1b5e4b01e3001000400)))))) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem case4ProductBatch370 : ((((Packed53.product 1664 370 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x1)) && (Packed53.product 1664 371 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x400))) && ((Packed53.product 1664 372 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x100000)) && ((Packed53.product 1664 373 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x40000000)) && (Packed53.product 1664 374 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x10000000000))))) && (((Packed53.product 1664 375 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x4000000000000)) && (Packed53.product 1664 376 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x1000000000000000))) && ((Packed53.product 1664 377 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x400000000000000000)) && ((Packed53.product 1664 378 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x100000000000000000000)) && (Packed53.product 1664 379 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x40000000000000000000000)))))) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem case4ProductBatch380 : ((((Packed53.product 1664 380 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x10000000000000000000000000)) && (Packed53.product 1664 381 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x4000000000000000000000000000))) && ((Packed53.product 1664 382 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x1000000000000000000000000000000)) && ((Packed53.product 1664 383 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x400000000000000000000000000000000)) && (Packed53.product 1664 384 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x100000000000000000000000000000000000))))) && (((Packed53.product 1664 385 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x40000000000000000000000000000000000000)) && (Packed53.product 1664 386 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x10000000000000000000000000000000000000000))) && ((Packed53.product 1664 387 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x4000000000000000000000000000000000000000000)) && ((Packed53.product 1664 388 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x1000000000000000000000000000000000000000000000)) && (Packed53.product 1664 389 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x400000000000000000000000000000000000000000000000)))))) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem case4ProductBatch390 : ((((Packed53.product 1664 390 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x100000000000000000000000000000000000000000000000000)) && (Packed53.product 1664 391 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x40000000000000000000000000000000000000000000000000000))) && ((Packed53.product 1664 392 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x401 0x10000000000000000000000000000000000000000000000000000000)) && ((Packed53.product 1664 393 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100402008 0x3cba71467a99d942e52e6c7d9fc02a3f9af0f1fbe21766d35b3daff12ba05dd8a97738b0e4006001)) && (Packed53.product 1664 394 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100402008 0xb759c38043ccb0679d2e727dbdc8231d44788d528d432113a65b6e4463d6b925b1532ab3c3000400))))) && (((Packed53.product 1664 395 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100402008 0x5314d74d6159d15bb1b7bd26dda0a12ab77d5de45dddc044ac089875ffae954fc01dad1200100000)) && (Packed53.product 1664 396 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100402008 0x67a7a0c69476efd49febb56a51db1de34550d3df5aaf066488be65cca2479300eb2c600040000000))) && ((Packed53.product 1664 397 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100402008 0x5d768bb52a5cd9474d3a1b689e25fda40ea6b1b7c8b9f6e909a30028aca7846381e0010000000000)) && ((Packed53.product 1664 398 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100402008 0xbf5ca1ca99c072e8c6d55abbbe7e5e1494a143b8bef42ac56266065e28f1f9490004000000000000)) && (Packed53.product 1664 399 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100402008 0x323a04f829f19d289b7c897419fb2090f055d6110fa7bff30045f5d8be12a001000000000000000)))))) = true := by decide +kernel
set_option maxHeartbeats 2000000 in
theorem case4ProductBatch400 : (((Packed53.product 1664 400 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100402008 0x36a926560e9237aafc0be9a64cd0f736f728e40968a0d12b7e7cc548b0c000400000000000000000)) && (Packed53.product 1664 401 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100402008 0xc42fa2341a39607a67103d8ed4382b52413e1b4497a7aae0f49b2b73600100000000000000000000))) && ((Packed53.product 1664 402 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100402008 0xea9e2f46a003acb1e1fb712568bd7150d182b97e0cbc8d74514f5968adc5907e82f44398d1e0c001)) && ((Packed53.product 1664 403 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100402008 0x3c7b152dc0b1b8412efb792c9a20367f67776674b5689f4df634a0a8917e321619aa2cb3c9003001)) && (Packed53.product 1664 404 (case4Dot0 0x300600c0180300600dfa3f677cd19a3365fca194328658af0e61ebc578af941282504a0960bbf97fae15c2b857891122263dc5f84708e19a72de3fc0780f01e03c0780f8010020040080100200400801 0x100402008 0x8b51dd2c5153ade46053fc821f45ade9ba929f5a3a4d761f6ae5b366e4f716a9beb5a6c01800400))))) = true := by decide +kernel

def case4MRow_360 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_360_bind : case4MRow_360 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_360_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 360 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_360_ok : checkLimbsB 32 4294967296 1009 1664 360 0 (spComb 0 case4MRow_360 case4NPacked) = true := case4ProductAt case4Segment2 40 (by decide) ⟨0, 8, 7, true, 1, 1, 8, 1, 1⟩ rfl case4Factor0_352 case4Factor1_119 case4Factor2_38 (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch360).1).1).1

def case4MRow_361 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_361_bind : case4MRow_361 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_361_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 361 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_361_ok : checkLimbsB 32 4294967296 1009 1664 361 0 (spComb 0 case4MRow_361 case4NPacked) = true := case4ProductAt case4Segment2 41 (by decide) ⟨0, 8, 7, true, 1, 1, 8, 1, 2⟩ rfl case4Factor0_352 case4Factor1_119 case4Factor2_39 (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch360).1).1).2

def case4MRow_362 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_362_bind : case4MRow_362 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_362_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 362 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_362_ok : checkLimbsB 32 4294967296 1009 1664 362 0 (spComb 0 case4MRow_362 case4NPacked) = true := case4ProductAt case4Segment2 42 (by decide) ⟨0, 8, 8, true, 1, 1, 8, 1, 0⟩ rfl case4Factor0_352 case4Factor1_142 case4Factor2_37 (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch360).1).2).1

def case4MRow_363 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_363_bind : case4MRow_363 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 363 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_363_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 363 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_363_ok : checkLimbsB 32 4294967296 1009 1664 363 0 (spComb 0 case4MRow_363 case4NPacked) = true := case4ProductAt case4Segment2 43 (by decide) ⟨0, 8, 8, true, 1, 1, 8, 1, 1⟩ rfl case4Factor0_352 case4Factor1_142 case4Factor2_38 (case4BatchSplit (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch360).1).2).2).1

def case4MRow_364 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_364_bind : case4MRow_364 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 364 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_364_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 364 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_364_ok : checkLimbsB 32 4294967296 1009 1664 364 0 (spComb 0 case4MRow_364 case4NPacked) = true := case4ProductAt case4Segment2 44 (by decide) ⟨0, 8, 8, true, 1, 1, 8, 1, 2⟩ rfl case4Factor0_352 case4Factor1_142 case4Factor2_39 (case4BatchSplit (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch360).1).2).2).2

def case4MRow_365 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_365_bind : case4MRow_365 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 365 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_365_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 365 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_365_ok : checkLimbsB 32 4294967296 1009 1664 365 0 (spComb 0 case4MRow_365 case4NPacked) = true := case4ProductAt case4Segment2 45 (by decide) ⟨0, 8, 8, true, 1, 1, 8, 1, 3⟩ rfl case4Factor0_352 case4Factor1_142 case4Factor2_40 (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch360).2).1).1

def case4MRow_366 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_366_bind : case4MRow_366 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 366 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_366_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 366 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_366_ok : checkLimbsB 32 4294967296 1009 1664 366 0 (spComb 0 case4MRow_366 case4NPacked) = true := case4ProductAt case4Segment2 46 (by decide) ⟨0, 10, 0, false, 1, 1, -16, 1, 0⟩ rfl case4Factor0_366 case4Factor1_0 case4Factor2_23 (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch360).2).1).2

def case4MRow_367 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_367_bind : case4MRow_367 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 367 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_367_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 367 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_367_ok : checkLimbsB 32 4294967296 1009 1664 367 0 (spComb 0 case4MRow_367 case4NPacked) = true := case4ProductAt case4Segment2 47 (by decide) ⟨0, 10, 7, true, 1, 1, 8, 1, 0⟩ rfl case4Factor0_366 case4Factor1_119 case4Factor2_37 (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch360).2).2).1

def case4MRow_368 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_368_bind : case4MRow_368 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 368 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_368_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 368 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_368_ok : checkLimbsB 32 4294967296 1009 1664 368 0 (spComb 0 case4MRow_368 case4NPacked) = true := case4ProductAt case4Segment2 48 (by decide) ⟨0, 10, 8, true, 1, 1, 8, 1, 0⟩ rfl case4Factor0_366 case4Factor1_142 case4Factor2_37 (case4BatchSplit (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch360).2).2).2).1

def case4MRow_369 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_369_bind : case4MRow_369 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 369 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_369_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 369 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_369_ok : checkLimbsB 32 4294967296 1009 1664 369 0 (spComb 0 case4MRow_369 case4NPacked) = true := case4ProductAt case4Segment2 49 (by decide) ⟨0, 10, 8, true, 1, 1, 8, 1, 1⟩ rfl case4Factor0_366 case4Factor1_142 case4Factor2_38 (case4BatchSplit (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch360).2).2).2).2

def case4MRow_370 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_370_bind : case4MRow_370 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 370 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_370_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 370 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_370_ok : checkLimbsB 32 4294967296 1009 1664 370 0 (spComb 0 case4MRow_370 case4NPacked) = true := case4ProductAt case4Segment2 50 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 0⟩ rfl case4Factor0_370 case4Factor1_0 case4Factor2_0 (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch370).1).1).1

def case4MRow_371 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_371_bind : case4MRow_371 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 371 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_371_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 371 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_371_ok : checkLimbsB 32 4294967296 1009 1664 371 0 (spComb 0 case4MRow_371 case4NPacked) = true := case4ProductAt case4Segment2 51 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 1⟩ rfl case4Factor0_370 case4Factor1_0 case4Factor2_1 (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch370).1).1).2

def case4MRow_372 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 372 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_372_bind : case4MRow_372 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 372 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_372_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 372 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_372_ok : checkLimbsB 32 4294967296 1009 1664 372 0 (spComb 0 case4MRow_372 case4NPacked) = true := case4ProductAt case4Segment2 52 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 2⟩ rfl case4Factor0_370 case4Factor1_0 case4Factor2_2 (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch370).1).2).1

def case4MRow_373 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 373 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_373_bind : case4MRow_373 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 373 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_373_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 373 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_373_ok : checkLimbsB 32 4294967296 1009 1664 373 0 (spComb 0 case4MRow_373 case4NPacked) = true := case4ProductAt case4Segment2 53 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 3⟩ rfl case4Factor0_370 case4Factor1_0 case4Factor2_3 (case4BatchSplit (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch370).1).2).2).1

def case4MRow_374 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 374 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_374_bind : case4MRow_374 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 374 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_374_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 374 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_374_ok : checkLimbsB 32 4294967296 1009 1664 374 0 (spComb 0 case4MRow_374 case4NPacked) = true := case4ProductAt case4Segment2 54 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 4⟩ rfl case4Factor0_370 case4Factor1_0 case4Factor2_4 (case4BatchSplit (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch370).1).2).2).2

def case4MRow_375 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 375 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_375_bind : case4MRow_375 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 375 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_375_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 375 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_375_ok : checkLimbsB 32 4294967296 1009 1664 375 0 (spComb 0 case4MRow_375 case4NPacked) = true := case4ProductAt case4Segment2 55 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 5⟩ rfl case4Factor0_370 case4Factor1_0 case4Factor2_5 (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch370).2).1).1

def case4MRow_376 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 376 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_376_bind : case4MRow_376 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 376 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_376_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 376 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_376_ok : checkLimbsB 32 4294967296 1009 1664 376 0 (spComb 0 case4MRow_376 case4NPacked) = true := case4ProductAt case4Segment2 56 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 6⟩ rfl case4Factor0_370 case4Factor1_0 case4Factor2_6 (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch370).2).1).2

def case4MRow_377 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 377 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_377_bind : case4MRow_377 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 377 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_377_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 377 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_377_ok : checkLimbsB 32 4294967296 1009 1664 377 0 (spComb 0 case4MRow_377 case4NPacked) = true := case4ProductAt case4Segment2 57 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 7⟩ rfl case4Factor0_370 case4Factor1_0 case4Factor2_7 (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch370).2).2).1

def case4MRow_378 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 378 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_378_bind : case4MRow_378 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 378 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_378_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 378 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_378_ok : checkLimbsB 32 4294967296 1009 1664 378 0 (spComb 0 case4MRow_378 case4NPacked) = true := case4ProductAt case4Segment2 58 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 8⟩ rfl case4Factor0_370 case4Factor1_0 case4Factor2_8 (case4BatchSplit (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch370).2).2).2).1

def case4MRow_379 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 379 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_379_bind : case4MRow_379 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 379 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_379_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 379 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_379_ok : checkLimbsB 32 4294967296 1009 1664 379 0 (spComb 0 case4MRow_379 case4NPacked) = true := case4ProductAt case4Segment2 59 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 9⟩ rfl case4Factor0_370 case4Factor1_0 case4Factor2_9 (case4BatchSplit (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch370).2).2).2).2

def case4MRow_380 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 380 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_380_bind : case4MRow_380 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 380 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_380_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 380 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_380_ok : checkLimbsB 32 4294967296 1009 1664 380 0 (spComb 0 case4MRow_380 case4NPacked) = true := case4ProductAt case4Segment2 60 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 10⟩ rfl case4Factor0_370 case4Factor1_0 case4Factor2_10 (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch380).1).1).1

def case4MRow_381 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 381 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_381_bind : case4MRow_381 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 381 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_381_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 381 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_381_ok : checkLimbsB 32 4294967296 1009 1664 381 0 (spComb 0 case4MRow_381 case4NPacked) = true := case4ProductAt case4Segment2 61 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 11⟩ rfl case4Factor0_370 case4Factor1_0 case4Factor2_11 (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch380).1).1).2

def case4MRow_382 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 382 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_382_bind : case4MRow_382 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 382 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_382_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 382 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_382_ok : checkLimbsB 32 4294967296 1009 1664 382 0 (spComb 0 case4MRow_382 case4NPacked) = true := case4ProductAt case4Segment2 62 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 12⟩ rfl case4Factor0_370 case4Factor1_0 case4Factor2_12 (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch380).1).2).1

def case4MRow_383 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 383 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_383_bind : case4MRow_383 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 383 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_383_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 383 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_383_ok : checkLimbsB 32 4294967296 1009 1664 383 0 (spComb 0 case4MRow_383 case4NPacked) = true := case4ProductAt case4Segment2 63 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 13⟩ rfl case4Factor0_370 case4Factor1_0 case4Factor2_13 (case4BatchSplit (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch380).1).2).2).1

def case4MRow_384 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 384 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_384_bind : case4MRow_384 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 384 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_384_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 384 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_384_ok : checkLimbsB 32 4294967296 1009 1664 384 0 (spComb 0 case4MRow_384 case4NPacked) = true := case4ProductAt case4Segment2 64 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 14⟩ rfl case4Factor0_370 case4Factor1_0 case4Factor2_14 (case4BatchSplit (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch380).1).2).2).2

def case4MRow_385 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 385 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_385_bind : case4MRow_385 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 385 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_385_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 385 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_385_ok : checkLimbsB 32 4294967296 1009 1664 385 0 (spComb 0 case4MRow_385 case4NPacked) = true := case4ProductAt case4Segment2 65 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 15⟩ rfl case4Factor0_370 case4Factor1_0 case4Factor2_15 (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch380).2).1).1

def case4MRow_386 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 386 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_386_bind : case4MRow_386 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 386 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_386_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 386 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_386_ok : checkLimbsB 32 4294967296 1009 1664 386 0 (spComb 0 case4MRow_386 case4NPacked) = true := case4ProductAt case4Segment2 66 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 16⟩ rfl case4Factor0_370 case4Factor1_0 case4Factor2_16 (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch380).2).1).2

def case4MRow_387 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 387 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_387_bind : case4MRow_387 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 387 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_387_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 387 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_387_ok : checkLimbsB 32 4294967296 1009 1664 387 0 (spComb 0 case4MRow_387 case4NPacked) = true := case4ProductAt case4Segment2 67 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 17⟩ rfl case4Factor0_370 case4Factor1_0 case4Factor2_17 (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch380).2).2).1

def case4MRow_388 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 388 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_388_bind : case4MRow_388 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 388 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_388_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 388 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_388_ok : checkLimbsB 32 4294967296 1009 1664 388 0 (spComb 0 case4MRow_388 case4NPacked) = true := case4ProductAt case4Segment2 68 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 18⟩ rfl case4Factor0_370 case4Factor1_0 case4Factor2_18 (case4BatchSplit (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch380).2).2).2).1

def case4MRow_389 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 389 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_389_bind : case4MRow_389 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 389 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_389_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 389 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_389_ok : checkLimbsB 32 4294967296 1009 1664 389 0 (spComb 0 case4MRow_389 case4NPacked) = true := case4ProductAt case4Segment2 69 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 19⟩ rfl case4Factor0_370 case4Factor1_0 case4Factor2_19 (case4BatchSplit (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch380).2).2).2).2

def case4MRow_390 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 390 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_390_bind : case4MRow_390 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 390 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_390_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 390 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_390_ok : checkLimbsB 32 4294967296 1009 1664 390 0 (spComb 0 case4MRow_390 case4NPacked) = true := case4ProductAt case4Segment2 70 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 20⟩ rfl case4Factor0_370 case4Factor1_0 case4Factor2_20 (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch390).1).1).1

def case4MRow_391 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 391 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_391_bind : case4MRow_391 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 391 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_391_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 391 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_391_ok : checkLimbsB 32 4294967296 1009 1664 391 0 (spComb 0 case4MRow_391 case4NPacked) = true := case4ProductAt case4Segment2 71 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 21⟩ rfl case4Factor0_370 case4Factor1_0 case4Factor2_21 (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch390).1).1).2

def case4MRow_392 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 392 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_392_bind : case4MRow_392 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 392 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_392_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 392 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_392_ok : checkLimbsB 32 4294967296 1009 1664 392 0 (spComb 0 case4MRow_392 case4NPacked) = true := case4ProductAt case4Segment2 72 (by decide) ⟨1, 0, 0, false, 0, 0, 0, 1, 22⟩ rfl case4Factor0_370 case4Factor1_0 case4Factor2_22 (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch390).1).2).1

def case4MRow_393 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 393 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_393_bind : case4MRow_393 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 393 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_393_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 393 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_393_ok : checkLimbsB 32 4294967296 1009 1664 393 0 (spComb 0 case4MRow_393 case4NPacked) = true := case4ProductAt case4Segment2 73 (by decide) ⟨1, 0, 1, false, 1, 1, 24, 1, 0⟩ rfl case4Factor0_370 case4Factor1_23 case4Factor2_393 (case4BatchSplit (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch390).1).2).2).1

def case4MRow_394 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 394 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_394_bind : case4MRow_394 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 394 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_394_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 394 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_394_ok : checkLimbsB 32 4294967296 1009 1664 394 0 (spComb 0 case4MRow_394 case4NPacked) = true := case4ProductAt case4Segment2 74 (by decide) ⟨1, 0, 1, false, 1, 1, 24, 1, 1⟩ rfl case4Factor0_370 case4Factor1_23 case4Factor2_394 (case4BatchSplit (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch390).1).2).2).2

def case4MRow_395 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 395 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_395_bind : case4MRow_395 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 395 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_395_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 395 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_395_ok : checkLimbsB 32 4294967296 1009 1664 395 0 (spComb 0 case4MRow_395 case4NPacked) = true := case4ProductAt case4Segment2 75 (by decide) ⟨1, 0, 1, false, 1, 1, 24, 1, 2⟩ rfl case4Factor0_370 case4Factor1_23 case4Factor2_395 (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch390).2).1).1

def case4MRow_396 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 396 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_396_bind : case4MRow_396 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 396 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_396_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 396 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_396_ok : checkLimbsB 32 4294967296 1009 1664 396 0 (spComb 0 case4MRow_396 case4NPacked) = true := case4ProductAt case4Segment2 76 (by decide) ⟨1, 0, 1, false, 1, 1, 24, 1, 3⟩ rfl case4Factor0_370 case4Factor1_23 case4Factor2_396 (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch390).2).1).2

def case4MRow_397 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 397 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_397_bind : case4MRow_397 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 397 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_397_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 397 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_397_ok : checkLimbsB 32 4294967296 1009 1664 397 0 (spComb 0 case4MRow_397 case4NPacked) = true := case4ProductAt case4Segment2 77 (by decide) ⟨1, 0, 1, false, 1, 1, 24, 1, 4⟩ rfl case4Factor0_370 case4Factor1_23 case4Factor2_397 (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch390).2).2).1

def case4MRow_398 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 398 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_398_bind : case4MRow_398 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 398 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_398_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 398 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_398_ok : checkLimbsB 32 4294967296 1009 1664 398 0 (spComb 0 case4MRow_398 case4NPacked) = true := case4ProductAt case4Segment2 78 (by decide) ⟨1, 0, 1, false, 1, 1, 24, 1, 5⟩ rfl case4Factor0_370 case4Factor1_23 case4Factor2_398 (case4BatchSplit (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch390).2).2).2).1

def case4MRow_399 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 399 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_399_bind : case4MRow_399 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 399 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_399_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 399 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_399_ok : checkLimbsB 32 4294967296 1009 1664 399 0 (spComb 0 case4MRow_399 case4NPacked) = true := case4ProductAt case4Segment2 79 (by decide) ⟨1, 0, 1, false, 1, 1, 24, 1, 6⟩ rfl case4Factor0_370 case4Factor1_23 case4Factor2_399 (case4BatchSplit (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch390).2).2).2).2

def case4MRow_400 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 400 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_400_bind : case4MRow_400 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 400 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_400_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 400 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_400_ok : checkLimbsB 32 4294967296 1009 1664 400 0 (spComb 0 case4MRow_400 case4NPacked) = true := case4ProductAt case4Segment2 80 (by decide) ⟨1, 0, 1, false, 1, 1, 24, 1, 7⟩ rfl case4Factor0_370 case4Factor1_23 case4Factor2_400 (case4BatchSplit (case4BatchSplit case4ProductBatch400).1).1

def case4MRow_401 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 401 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_401_bind : case4MRow_401 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 401 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_401_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 401 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_401_ok : checkLimbsB 32 4294967296 1009 1664 401 0 (spComb 0 case4MRow_401 case4NPacked) = true := case4ProductAt case4Segment2 81 (by decide) ⟨1, 0, 1, false, 1, 1, 24, 1, 8⟩ rfl case4Factor0_370 case4Factor1_23 case4Factor2_401 (case4BatchSplit (case4BatchSplit case4ProductBatch400).1).2

def case4MRow_402 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 402 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_402_bind : case4MRow_402 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 402 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_402_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 402 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_402_ok : checkLimbsB 32 4294967296 1009 1664 402 0 (spComb 0 case4MRow_402 case4NPacked) = true := case4ProductAt case4Segment2 82 (by decide) ⟨1, 0, 1, false, 1, 2, 48, 1, 0⟩ rfl case4Factor0_370 case4Factor1_23 case4Factor2_402 (case4BatchSplit (case4BatchSplit case4ProductBatch400).2).1

def case4MRow_403 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 403 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_403_bind : case4MRow_403 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 403 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_403_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 403 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_403_ok : checkLimbsB 32 4294967296 1009 1664 403 0 (spComb 0 case4MRow_403 case4NPacked) = true := case4ProductAt case4Segment2 83 (by decide) ⟨1, 0, 1, false, 2, 1, 12, 1, 0⟩ rfl case4Factor0_370 case4Factor1_23 case4Factor2_403 (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch400).2).2).1

def case4MRow_404 : List ℕ := case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 404 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case4MRow_404_bind : case4MRow_404 = case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD 404 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case4NBound_404_ok : checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD 404 0) = true := Packed53.bound_at case4InverseBounds case4NPacked_length (by decide)
theorem case4Row_404_ok : checkLimbsB 32 4294967296 1009 1664 404 0 (spComb 0 case4MRow_404 case4NPacked) = true := case4ProductAt case4Segment2 84 (by decide) ⟨1, 0, 1, false, 2, 1, 12, 1, 1⟩ rfl case4Factor0_370 case4Factor1_23 case4Factor2_404 (case4BatchSplit (case4BatchSplit (case4BatchSplit case4ProductBatch400).2).2).2

def case4MRows_8 : List (List ℕ) := [
  case4MRow_360, case4MRow_361, case4MRow_362, case4MRow_363, case4MRow_364, case4MRow_365, case4MRow_366, case4MRow_367,
  case4MRow_368, case4MRow_369, case4MRow_370, case4MRow_371, case4MRow_372, case4MRow_373, case4MRow_374, case4MRow_375,
  case4MRow_376, case4MRow_377, case4MRow_378, case4MRow_379, case4MRow_380, case4MRow_381, case4MRow_382, case4MRow_383,
  case4MRow_384, case4MRow_385, case4MRow_386, case4MRow_387, case4MRow_388, case4MRow_389, case4MRow_390, case4MRow_391,
  case4MRow_392, case4MRow_393, case4MRow_394, case4MRow_395, case4MRow_396, case4MRow_397, case4MRow_398, case4MRow_399,
  case4MRow_400, case4MRow_401, case4MRow_402, case4MRow_403, case4MRow_404
]
theorem case4MRows_8_len : case4MRows_8.length = 45 := by simp only [case4MRows_8, List.length_cons, List.length_nil]

theorem case4NBound_c8 (i : ℕ) (h1 : 360 ≤ i) (h2 : i < 405) :
    checkLimbBoundB 32 4294967296 1009 1664 (case4NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 382
    (Packed53.rangeSplit 371
      (Packed53.rangeSplit 365
        (Packed53.rangeSplit 362
          (Packed53.rangeSplit 361
            (Packed53.rangeOne case4NBound_360_ok)
            (Packed53.rangeOne case4NBound_361_ok))
          (Packed53.rangeSplit 363
            (Packed53.rangeOne case4NBound_362_ok)
            (Packed53.rangeSplit 364
              (Packed53.rangeOne case4NBound_363_ok)
              (Packed53.rangeOne case4NBound_364_ok))))
        (Packed53.rangeSplit 368
          (Packed53.rangeSplit 366
            (Packed53.rangeOne case4NBound_365_ok)
            (Packed53.rangeSplit 367
              (Packed53.rangeOne case4NBound_366_ok)
              (Packed53.rangeOne case4NBound_367_ok)))
          (Packed53.rangeSplit 369
            (Packed53.rangeOne case4NBound_368_ok)
            (Packed53.rangeSplit 370
              (Packed53.rangeOne case4NBound_369_ok)
              (Packed53.rangeOne case4NBound_370_ok)))))
      (Packed53.rangeSplit 376
        (Packed53.rangeSplit 373
          (Packed53.rangeSplit 372
            (Packed53.rangeOne case4NBound_371_ok)
            (Packed53.rangeOne case4NBound_372_ok))
          (Packed53.rangeSplit 374
            (Packed53.rangeOne case4NBound_373_ok)
            (Packed53.rangeSplit 375
              (Packed53.rangeOne case4NBound_374_ok)
              (Packed53.rangeOne case4NBound_375_ok))))
        (Packed53.rangeSplit 379
          (Packed53.rangeSplit 377
            (Packed53.rangeOne case4NBound_376_ok)
            (Packed53.rangeSplit 378
              (Packed53.rangeOne case4NBound_377_ok)
              (Packed53.rangeOne case4NBound_378_ok)))
          (Packed53.rangeSplit 380
            (Packed53.rangeOne case4NBound_379_ok)
            (Packed53.rangeSplit 381
              (Packed53.rangeOne case4NBound_380_ok)
              (Packed53.rangeOne case4NBound_381_ok))))))
    (Packed53.rangeSplit 393
      (Packed53.rangeSplit 387
        (Packed53.rangeSplit 384
          (Packed53.rangeSplit 383
            (Packed53.rangeOne case4NBound_382_ok)
            (Packed53.rangeOne case4NBound_383_ok))
          (Packed53.rangeSplit 385
            (Packed53.rangeOne case4NBound_384_ok)
            (Packed53.rangeSplit 386
              (Packed53.rangeOne case4NBound_385_ok)
              (Packed53.rangeOne case4NBound_386_ok))))
        (Packed53.rangeSplit 390
          (Packed53.rangeSplit 388
            (Packed53.rangeOne case4NBound_387_ok)
            (Packed53.rangeSplit 389
              (Packed53.rangeOne case4NBound_388_ok)
              (Packed53.rangeOne case4NBound_389_ok)))
          (Packed53.rangeSplit 391
            (Packed53.rangeOne case4NBound_390_ok)
            (Packed53.rangeSplit 392
              (Packed53.rangeOne case4NBound_391_ok)
              (Packed53.rangeOne case4NBound_392_ok)))))
      (Packed53.rangeSplit 399
        (Packed53.rangeSplit 396
          (Packed53.rangeSplit 394
            (Packed53.rangeOne case4NBound_393_ok)
            (Packed53.rangeSplit 395
              (Packed53.rangeOne case4NBound_394_ok)
              (Packed53.rangeOne case4NBound_395_ok)))
          (Packed53.rangeSplit 397
            (Packed53.rangeOne case4NBound_396_ok)
            (Packed53.rangeSplit 398
              (Packed53.rangeOne case4NBound_397_ok)
              (Packed53.rangeOne case4NBound_398_ok))))
        (Packed53.rangeSplit 402
          (Packed53.rangeSplit 400
            (Packed53.rangeOne case4NBound_399_ok)
            (Packed53.rangeSplit 401
              (Packed53.rangeOne case4NBound_400_ok)
              (Packed53.rangeOne case4NBound_401_ok)))
          (Packed53.rangeSplit 403
            (Packed53.rangeOne case4NBound_402_ok)
            (Packed53.rangeSplit 404
              (Packed53.rangeOne case4NBound_403_ok)
              (Packed53.rangeOne case4NBound_404_ok)))))))

theorem case4MRow_bind_c8 (i : ℕ) (h1 : 360 ≤ i) (h2 : i < 405) :
    case4MRows_8.getD (i - 360) [] =
      case4PivLow.map (entryMod53 1009 22 8 (case4Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 382
    (Packed53.rangeSplit 371
      (Packed53.rangeSplit 365
        (Packed53.rangeSplit 362
          (Packed53.rangeSplit 361
            (Packed53.rangeOne case4MRow_360_bind)
            (Packed53.rangeOne case4MRow_361_bind))
          (Packed53.rangeSplit 363
            (Packed53.rangeOne case4MRow_362_bind)
            (Packed53.rangeSplit 364
              (Packed53.rangeOne case4MRow_363_bind)
              (Packed53.rangeOne case4MRow_364_bind))))
        (Packed53.rangeSplit 368
          (Packed53.rangeSplit 366
            (Packed53.rangeOne case4MRow_365_bind)
            (Packed53.rangeSplit 367
              (Packed53.rangeOne case4MRow_366_bind)
              (Packed53.rangeOne case4MRow_367_bind)))
          (Packed53.rangeSplit 369
            (Packed53.rangeOne case4MRow_368_bind)
            (Packed53.rangeSplit 370
              (Packed53.rangeOne case4MRow_369_bind)
              (Packed53.rangeOne case4MRow_370_bind)))))
      (Packed53.rangeSplit 376
        (Packed53.rangeSplit 373
          (Packed53.rangeSplit 372
            (Packed53.rangeOne case4MRow_371_bind)
            (Packed53.rangeOne case4MRow_372_bind))
          (Packed53.rangeSplit 374
            (Packed53.rangeOne case4MRow_373_bind)
            (Packed53.rangeSplit 375
              (Packed53.rangeOne case4MRow_374_bind)
              (Packed53.rangeOne case4MRow_375_bind))))
        (Packed53.rangeSplit 379
          (Packed53.rangeSplit 377
            (Packed53.rangeOne case4MRow_376_bind)
            (Packed53.rangeSplit 378
              (Packed53.rangeOne case4MRow_377_bind)
              (Packed53.rangeOne case4MRow_378_bind)))
          (Packed53.rangeSplit 380
            (Packed53.rangeOne case4MRow_379_bind)
            (Packed53.rangeSplit 381
              (Packed53.rangeOne case4MRow_380_bind)
              (Packed53.rangeOne case4MRow_381_bind))))))
    (Packed53.rangeSplit 393
      (Packed53.rangeSplit 387
        (Packed53.rangeSplit 384
          (Packed53.rangeSplit 383
            (Packed53.rangeOne case4MRow_382_bind)
            (Packed53.rangeOne case4MRow_383_bind))
          (Packed53.rangeSplit 385
            (Packed53.rangeOne case4MRow_384_bind)
            (Packed53.rangeSplit 386
              (Packed53.rangeOne case4MRow_385_bind)
              (Packed53.rangeOne case4MRow_386_bind))))
        (Packed53.rangeSplit 390
          (Packed53.rangeSplit 388
            (Packed53.rangeOne case4MRow_387_bind)
            (Packed53.rangeSplit 389
              (Packed53.rangeOne case4MRow_388_bind)
              (Packed53.rangeOne case4MRow_389_bind)))
          (Packed53.rangeSplit 391
            (Packed53.rangeOne case4MRow_390_bind)
            (Packed53.rangeSplit 392
              (Packed53.rangeOne case4MRow_391_bind)
              (Packed53.rangeOne case4MRow_392_bind)))))
      (Packed53.rangeSplit 399
        (Packed53.rangeSplit 396
          (Packed53.rangeSplit 394
            (Packed53.rangeOne case4MRow_393_bind)
            (Packed53.rangeSplit 395
              (Packed53.rangeOne case4MRow_394_bind)
              (Packed53.rangeOne case4MRow_395_bind)))
          (Packed53.rangeSplit 397
            (Packed53.rangeOne case4MRow_396_bind)
            (Packed53.rangeSplit 398
              (Packed53.rangeOne case4MRow_397_bind)
              (Packed53.rangeOne case4MRow_398_bind))))
        (Packed53.rangeSplit 402
          (Packed53.rangeSplit 400
            (Packed53.rangeOne case4MRow_399_bind)
            (Packed53.rangeSplit 401
              (Packed53.rangeOne case4MRow_400_bind)
              (Packed53.rangeOne case4MRow_401_bind)))
          (Packed53.rangeSplit 403
            (Packed53.rangeOne case4MRow_402_bind)
            (Packed53.rangeSplit 404
              (Packed53.rangeOne case4MRow_403_bind)
              (Packed53.rangeOne case4MRow_404_bind)))))))

theorem case4Row_ok_c8 (i : ℕ) (h1 : 360 ≤ i) (h2 : i < 405) :
    checkLimbsB 32 4294967296 1009 1664 i 0 (spComb 0 (case4MRows_8.getD (i - 360) []) case4NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 382
    (Packed53.rangeSplit 371
      (Packed53.rangeSplit 365
        (Packed53.rangeSplit 362
          (Packed53.rangeSplit 361
            (Packed53.rangeOne case4Row_360_ok)
            (Packed53.rangeOne case4Row_361_ok))
          (Packed53.rangeSplit 363
            (Packed53.rangeOne case4Row_362_ok)
            (Packed53.rangeSplit 364
              (Packed53.rangeOne case4Row_363_ok)
              (Packed53.rangeOne case4Row_364_ok))))
        (Packed53.rangeSplit 368
          (Packed53.rangeSplit 366
            (Packed53.rangeOne case4Row_365_ok)
            (Packed53.rangeSplit 367
              (Packed53.rangeOne case4Row_366_ok)
              (Packed53.rangeOne case4Row_367_ok)))
          (Packed53.rangeSplit 369
            (Packed53.rangeOne case4Row_368_ok)
            (Packed53.rangeSplit 370
              (Packed53.rangeOne case4Row_369_ok)
              (Packed53.rangeOne case4Row_370_ok)))))
      (Packed53.rangeSplit 376
        (Packed53.rangeSplit 373
          (Packed53.rangeSplit 372
            (Packed53.rangeOne case4Row_371_ok)
            (Packed53.rangeOne case4Row_372_ok))
          (Packed53.rangeSplit 374
            (Packed53.rangeOne case4Row_373_ok)
            (Packed53.rangeSplit 375
              (Packed53.rangeOne case4Row_374_ok)
              (Packed53.rangeOne case4Row_375_ok))))
        (Packed53.rangeSplit 379
          (Packed53.rangeSplit 377
            (Packed53.rangeOne case4Row_376_ok)
            (Packed53.rangeSplit 378
              (Packed53.rangeOne case4Row_377_ok)
              (Packed53.rangeOne case4Row_378_ok)))
          (Packed53.rangeSplit 380
            (Packed53.rangeOne case4Row_379_ok)
            (Packed53.rangeSplit 381
              (Packed53.rangeOne case4Row_380_ok)
              (Packed53.rangeOne case4Row_381_ok))))))
    (Packed53.rangeSplit 393
      (Packed53.rangeSplit 387
        (Packed53.rangeSplit 384
          (Packed53.rangeSplit 383
            (Packed53.rangeOne case4Row_382_ok)
            (Packed53.rangeOne case4Row_383_ok))
          (Packed53.rangeSplit 385
            (Packed53.rangeOne case4Row_384_ok)
            (Packed53.rangeSplit 386
              (Packed53.rangeOne case4Row_385_ok)
              (Packed53.rangeOne case4Row_386_ok))))
        (Packed53.rangeSplit 390
          (Packed53.rangeSplit 388
            (Packed53.rangeOne case4Row_387_ok)
            (Packed53.rangeSplit 389
              (Packed53.rangeOne case4Row_388_ok)
              (Packed53.rangeOne case4Row_389_ok)))
          (Packed53.rangeSplit 391
            (Packed53.rangeOne case4Row_390_ok)
            (Packed53.rangeSplit 392
              (Packed53.rangeOne case4Row_391_ok)
              (Packed53.rangeOne case4Row_392_ok)))))
      (Packed53.rangeSplit 399
        (Packed53.rangeSplit 396
          (Packed53.rangeSplit 394
            (Packed53.rangeOne case4Row_393_ok)
            (Packed53.rangeSplit 395
              (Packed53.rangeOne case4Row_394_ok)
              (Packed53.rangeOne case4Row_395_ok)))
          (Packed53.rangeSplit 397
            (Packed53.rangeOne case4Row_396_ok)
            (Packed53.rangeSplit 398
              (Packed53.rangeOne case4Row_397_ok)
              (Packed53.rangeOne case4Row_398_ok))))
        (Packed53.rangeSplit 402
          (Packed53.rangeSplit 400
            (Packed53.rangeOne case4Row_399_ok)
            (Packed53.rangeSplit 401
              (Packed53.rangeOne case4Row_400_ok)
              (Packed53.rangeOne case4Row_401_ok)))
          (Packed53.rangeSplit 403
            (Packed53.rangeOne case4Row_402_ok)
            (Packed53.rangeSplit 404
              (Packed53.rangeOne case4Row_403_ok)
              (Packed53.rangeOne case4Row_404_ok)))))))

end Conjectures.Erdos.P931
