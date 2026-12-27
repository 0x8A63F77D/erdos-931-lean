module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931
set_option maxHeartbeats 2000000 in
theorem case9ProductBatch1910 : ((((Packed53.product 1919 1910 (case9Dot0 0xa6cd7dc0ab7dfa8a2ad15d198156bfb9b613f4864dc8a460380e4177ae4cc6edff2b4607c313bf659f7afece2275e471a7385f5839ae99a4de56dc6f9cf0166fc3dc0280040000000000000000000000 0x3c0f00f03c03c0f4010010040040100100400401 0xcc0314f5882185d8def69f4beab99644c696e32062bbb0b3096b9f90a644ec87d53daad686000400)) && (Packed53.product 1919 1911 (case9Dot0 0xa6cd7dc0ab7dfa8a2ad15d198156bfb9b613f4864dc8a460380e4177ae4cc6edff2b4607c313bf659f7afece2275e471a7385f5839ae99a4de56dc6f9cf0166fc3dc0280040000000000000000000000 0x3c0f00f03c03c0f4010010040040100100400401 0x3fecf9ff63bbd3462a4529de338edc7b7a5ba87d971347fa323fccd942f5ebbed0e2c32400100000))) && ((Packed53.product 1919 1912 (case9Dot0 0xd499b21fe8dc6e7c310b389cb958e2dc1003f51a3d5173f031fbcf62fc9956293a9ecda919988da831f37f486ca69110a935f7c97df135687e0dfcc4a27d32382f0b0010000000000000000000000000 0x401 0xf60f282fb7640a4b27a0a5d93af11f7ae67e31c5360fa97f38910245ebaeca9b10183f27487e4401)) && (Packed53.product 1919 1913 (case9Dot0 0xd499b21fe8dc6e7c310b389cb958e2dc1003f51a3d5173f031fbcf62fc9956293a9ecda919988da831f37f486ca69110a935f7c97df135687e0dfcc4a27d32382f0b0010000000000000000000000000 0x401 0x6de2b5406562178fab092f109f5ae3928c89f9adb4daa9bb8a632f1659aa010244ee746573100400)))) && (((Packed53.product 1919 1914 (case9Dot0 0xd499b21fe8dc6e7c310b389cb958e2dc1003f51a3d5173f031fbcf62fc9956293a9ecda919988da831f37f486ca69110a935f7c97df135687e0dfcc4a27d32382f0b0010000000000000000000000000 0xf03c0781ec030040100140500601801c07 0xea9e2f46a003acb1e1fb712568bd7150d182b97e0cbc8d74514f5968adc5907e82f44398d1e0c001)) && (Packed53.product 1919 1915 (case9Dot0 0xd499b21fe8dc6e7c310b389cb958e2dc1003f51a3d5173f031fbcf62fc9956293a9ecda919988da831f37f486ca69110a935f7c97df135687e0dfcc4a27d32382f0b0010000000000000000000000000 0x3c0f00f03c03c0f4010010040040100100400401 0xea9e2f46a003acb1e1fb712568bd7150d182b97e0cbc8d74514f5968adc5907e82f44398d1e0c001))) && ((Packed53.product 1919 1916 (case9Dot0 0xd499b21fe8dc6e7c310b389cb958e2dc1003f51a3d5173f031fbcf62fc9956293a9ecda919988da831f37f486ca69110a935f7c97df135687e0dfcc4a27d32382f0b0010000000000000000000000000 0x3c0f00f03c03c0f4010010040040100100400401 0xcc0314f5882185d8def69f4beab99644c696e32062bbb0b3096b9f90a644ec87d53daad686000400)) && ((Packed53.product 1919 1917 (case9Dot0 0xf498a4f64aaafe28b945455cbb487ccd08df55ab89940047e97df35a5b7421f6e4ba8dbbe4e41cd4be2e53070a070bfc6b6e3830737de38267fec7b0518593bc30004000000000000000000000000000 0x401 0xf60f282fb7640a4b27a0a5d93af11f7ae67e31c5360fa97f38910245ebaeca9b10183f27487e4401)) && (Packed53.product 1919 1918 (case9Dot0 0xf498a4f64aaafe28b945455cbb487ccd08df55ab89940047e97df35a5b7421f6e4ba8dbbe4e41cd4be2e53070a070bfc6b6e3830737de38267fec7b0518593bc30004000000000000000000000000000 0x3c0f00f03c03c0f4010010040040100100400401 0xea9e2f46a003acb1e1fb712568bd7150d182b97e0cbc8d74514f5968adc5907e82f44398d1e0c001)))))) = true := by decide +kernel

def case9MRow_1910 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1910 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1910_bind : case9MRow_1910 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1910 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1910_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1910 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1910_ok : checkLimbsB 32 4294967296 1009 1919 1910 0 (spComb 0 case9MRow_1910 case9NPacked) = true := case9ProductAt case9Segment11 150 (by decide) ⟨2, 9, 7, true, 1, 1, 48, 1, 1⟩ rfl case9Factor0_1902 case9Factor1_142 case9Factor2_615 (case9BatchSplit (case9BatchSplit (case9BatchSplit case9ProductBatch1910).1).1).1

def case9MRow_1911 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1911 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1911_bind : case9MRow_1911 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1911 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1911_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1911 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1911_ok : checkLimbsB 32 4294967296 1009 1919 1911 0 (spComb 0 case9MRow_1911 case9NPacked) = true := case9ProductAt case9Segment11 151 (by decide) ⟨2, 9, 7, true, 1, 1, 48, 1, 2⟩ rfl case9Factor0_1902 case9Factor1_142 case9Factor2_616 (case9BatchSplit (case9BatchSplit (case9BatchSplit case9ProductBatch1910).1).1).2

def case9MRow_1912 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1912 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1912_bind : case9MRow_1912 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1912 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1912_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1912 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1912_ok : checkLimbsB 32 4294967296 1009 1919 1912 0 (spComb 0 case9MRow_1912 case9NPacked) = true := case9ProductAt case9Segment11 152 (by decide) ⟨2, 10, 0, false, 1, 1, -96, 1, 0⟩ rfl case9Factor0_1912 case9Factor1_0 case9Factor2_1213 (case9BatchSplit (case9BatchSplit (case9BatchSplit case9ProductBatch1910).1).2).1

def case9MRow_1913 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1913 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1913_bind : case9MRow_1913 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1913 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1913_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1913 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1913_ok : checkLimbsB 32 4294967296 1009 1919 1913 0 (spComb 0 case9MRow_1913 case9NPacked) = true := case9ProductAt case9Segment11 153 (by decide) ⟨2, 10, 0, false, 1, 1, -96, 1, 1⟩ rfl case9Factor0_1912 case9Factor1_0 case9Factor2_1214 (case9BatchSplit (case9BatchSplit (case9BatchSplit case9ProductBatch1910).1).2).2

def case9MRow_1914 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1914 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1914_bind : case9MRow_1914 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1914 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1914_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1914 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1914_ok : checkLimbsB 32 4294967296 1009 1919 1914 0 (spComb 0 case9MRow_1914 case9NPacked) = true := case9ProductAt case9Segment11 154 (by decide) ⟨2, 10, 6, true, 1, 1, 48, 1, 0⟩ rfl case9Factor0_1912 case9Factor1_120 case9Factor2_471 (case9BatchSplit (case9BatchSplit (case9BatchSplit case9ProductBatch1910).2).1).1

def case9MRow_1915 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1915 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1915_bind : case9MRow_1915 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1915 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1915_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1915 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1915_ok : checkLimbsB 32 4294967296 1009 1919 1915 0 (spComb 0 case9MRow_1915 case9NPacked) = true := case9ProductAt case9Segment11 155 (by decide) ⟨2, 10, 7, true, 1, 1, 48, 1, 0⟩ rfl case9Factor0_1912 case9Factor1_142 case9Factor2_471 (case9BatchSplit (case9BatchSplit (case9BatchSplit case9ProductBatch1910).2).1).2

def case9MRow_1916 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1916 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1916_bind : case9MRow_1916 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1916 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1916_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1916 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1916_ok : checkLimbsB 32 4294967296 1009 1919 1916 0 (spComb 0 case9MRow_1916 case9NPacked) = true := case9ProductAt case9Segment11 156 (by decide) ⟨2, 10, 7, true, 1, 1, 48, 1, 1⟩ rfl case9Factor0_1912 case9Factor1_142 case9Factor2_615 (case9BatchSplit (case9BatchSplit (case9BatchSplit case9ProductBatch1910).2).2).1

def case9MRow_1917 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1917 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1917_bind : case9MRow_1917 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1917 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1917_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1917 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1917_ok : checkLimbsB 32 4294967296 1009 1919 1917 0 (spComb 0 case9MRow_1917 case9NPacked) = true := case9ProductAt case9Segment11 157 (by decide) ⟨2, 11, 0, false, 1, 1, -96, 1, 0⟩ rfl case9Factor0_1917 case9Factor1_0 case9Factor2_1213 (case9BatchSplit (case9BatchSplit (case9BatchSplit (case9BatchSplit case9ProductBatch1910).2).2).2).1

def case9MRow_1918 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1918 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_1918_bind : case9MRow_1918 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 1918 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_1918_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 1918 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_1918_ok : checkLimbsB 32 4294967296 1009 1919 1918 0 (spComb 0 case9MRow_1918 case9NPacked) = true := case9ProductAt case9Segment11 158 (by decide) ⟨2, 11, 7, true, 1, 1, 48, 1, 0⟩ rfl case9Factor0_1917 case9Factor1_142 case9Factor2_471 (case9BatchSplit (case9BatchSplit (case9BatchSplit (case9BatchSplit case9ProductBatch1910).2).2).2).2

end Conjectures.Erdos.P931
