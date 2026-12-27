module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case2.FiveThreeCase2NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case2MRow_90 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 90 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_90_bind : case2MRow_90 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 90 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_90_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 90 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_90_ok : checkLimbsB 32 4294967296 1009 1050 90 0 (spComb 0 case2MRow_90 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_91 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 91 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_91_bind : case2MRow_91 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 91 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_91_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 91 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_91_ok : checkLimbsB 32 4294967296 1009 1050 91 0 (spComb 0 case2MRow_91 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_92 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 92 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_92_bind : case2MRow_92 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 92 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_92_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 92 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_92_ok : checkLimbsB 32 4294967296 1009 1050 92 0 (spComb 0 case2MRow_92 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_93 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 93 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_93_bind : case2MRow_93 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 93 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_93_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 93 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_93_ok : checkLimbsB 32 4294967296 1009 1050 93 0 (spComb 0 case2MRow_93 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_94 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 94 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_94_bind : case2MRow_94 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 94 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_94_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 94 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_94_ok : checkLimbsB 32 4294967296 1009 1050 94 0 (spComb 0 case2MRow_94 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_95 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 95 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_95_bind : case2MRow_95 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 95 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_95_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 95 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_95_ok : checkLimbsB 32 4294967296 1009 1050 95 0 (spComb 0 case2MRow_95 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_96 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 96 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_96_bind : case2MRow_96 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 96 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_96_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 96 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_96_ok : checkLimbsB 32 4294967296 1009 1050 96 0 (spComb 0 case2MRow_96 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_97 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 97 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_97_bind : case2MRow_97 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 97 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_97_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 97 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_97_ok : checkLimbsB 32 4294967296 1009 1050 97 0 (spComb 0 case2MRow_97 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_98 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 98 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_98_bind : case2MRow_98 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 98 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_98_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 98 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_98_ok : checkLimbsB 32 4294967296 1009 1050 98 0 (spComb 0 case2MRow_98 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_99 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 99 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_99_bind : case2MRow_99 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 99 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_99_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 99 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_99_ok : checkLimbsB 32 4294967296 1009 1050 99 0 (spComb 0 case2MRow_99 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_100 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 100 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_100_bind : case2MRow_100 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 100 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_100_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 100 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_100_ok : checkLimbsB 32 4294967296 1009 1050 100 0 (spComb 0 case2MRow_100 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_101 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 101 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_101_bind : case2MRow_101 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 101 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_101_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 101 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_101_ok : checkLimbsB 32 4294967296 1009 1050 101 0 (spComb 0 case2MRow_101 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_102 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 102 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_102_bind : case2MRow_102 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 102 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_102_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 102 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_102_ok : checkLimbsB 32 4294967296 1009 1050 102 0 (spComb 0 case2MRow_102 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_103 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 103 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_103_bind : case2MRow_103 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 103 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_103_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 103 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_103_ok : checkLimbsB 32 4294967296 1009 1050 103 0 (spComb 0 case2MRow_103 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_104 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 104 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_104_bind : case2MRow_104 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 104 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_104_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 104 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_104_ok : checkLimbsB 32 4294967296 1009 1050 104 0 (spComb 0 case2MRow_104 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_105 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 105 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_105_bind : case2MRow_105 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 105 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_105_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 105 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_105_ok : checkLimbsB 32 4294967296 1009 1050 105 0 (spComb 0 case2MRow_105 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_106 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 106 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_106_bind : case2MRow_106 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 106 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_106_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 106 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_106_ok : checkLimbsB 32 4294967296 1009 1050 106 0 (spComb 0 case2MRow_106 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_107 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 107 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_107_bind : case2MRow_107 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 107 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_107_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 107 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_107_ok : checkLimbsB 32 4294967296 1009 1050 107 0 (spComb 0 case2MRow_107 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_108 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 108 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_108_bind : case2MRow_108 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 108 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_108_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 108 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_108_ok : checkLimbsB 32 4294967296 1009 1050 108 0 (spComb 0 case2MRow_108 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_109 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 109 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_109_bind : case2MRow_109 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 109 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_109_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 109 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_109_ok : checkLimbsB 32 4294967296 1009 1050 109 0 (spComb 0 case2MRow_109 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_110 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 110 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_110_bind : case2MRow_110 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 110 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_110_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 110 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_110_ok : checkLimbsB 32 4294967296 1009 1050 110 0 (spComb 0 case2MRow_110 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_111 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 111 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_111_bind : case2MRow_111 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 111 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_111_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 111 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_111_ok : checkLimbsB 32 4294967296 1009 1050 111 0 (spComb 0 case2MRow_111 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_112 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 112 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_112_bind : case2MRow_112 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 112 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_112_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 112 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_112_ok : checkLimbsB 32 4294967296 1009 1050 112 0 (spComb 0 case2MRow_112 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_113 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 113 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_113_bind : case2MRow_113 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 113 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_113_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 113 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_113_ok : checkLimbsB 32 4294967296 1009 1050 113 0 (spComb 0 case2MRow_113 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_114 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 114 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_114_bind : case2MRow_114 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 114 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_114_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 114 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_114_ok : checkLimbsB 32 4294967296 1009 1050 114 0 (spComb 0 case2MRow_114 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_115 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 115 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_115_bind : case2MRow_115 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 115 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_115_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 115 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_115_ok : checkLimbsB 32 4294967296 1009 1050 115 0 (spComb 0 case2MRow_115 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_116 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 116 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_116_bind : case2MRow_116 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 116 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_116_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 116 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_116_ok : checkLimbsB 32 4294967296 1009 1050 116 0 (spComb 0 case2MRow_116 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_117 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 117 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_117_bind : case2MRow_117 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 117 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_117_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 117 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_117_ok : checkLimbsB 32 4294967296 1009 1050 117 0 (spComb 0 case2MRow_117 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_118 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 118 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_118_bind : case2MRow_118 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 118 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_118_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 118 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_118_ok : checkLimbsB 32 4294967296 1009 1050 118 0 (spComb 0 case2MRow_118 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_119 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 119 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_119_bind : case2MRow_119 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 119 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_119_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 119 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_119_ok : checkLimbsB 32 4294967296 1009 1050 119 0 (spComb 0 case2MRow_119 case2NPacked) = true := case2Product (by decide +kernel)

end Conjectures.Erdos.P931
