module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case2.FiveThreeCase2NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case2MRow_120 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 120 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_120_bind : case2MRow_120 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 120 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_120_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 120 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_120_ok : checkLimbsB 32 4294967296 1009 1050 120 0 (spComb 0 case2MRow_120 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_121 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 121 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_121_bind : case2MRow_121 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 121 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_121_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 121 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_121_ok : checkLimbsB 32 4294967296 1009 1050 121 0 (spComb 0 case2MRow_121 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_122 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 122 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_122_bind : case2MRow_122 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 122 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_122_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 122 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_122_ok : checkLimbsB 32 4294967296 1009 1050 122 0 (spComb 0 case2MRow_122 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_123 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 123 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_123_bind : case2MRow_123 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 123 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_123_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 123 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_123_ok : checkLimbsB 32 4294967296 1009 1050 123 0 (spComb 0 case2MRow_123 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_124 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 124 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_124_bind : case2MRow_124 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 124 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_124_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 124 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_124_ok : checkLimbsB 32 4294967296 1009 1050 124 0 (spComb 0 case2MRow_124 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_125 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 125 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_125_bind : case2MRow_125 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 125 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_125_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 125 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_125_ok : checkLimbsB 32 4294967296 1009 1050 125 0 (spComb 0 case2MRow_125 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_126 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 126 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_126_bind : case2MRow_126 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 126 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_126_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 126 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_126_ok : checkLimbsB 32 4294967296 1009 1050 126 0 (spComb 0 case2MRow_126 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_127 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 127 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_127_bind : case2MRow_127 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 127 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_127_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 127 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_127_ok : checkLimbsB 32 4294967296 1009 1050 127 0 (spComb 0 case2MRow_127 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_128 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 128 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_128_bind : case2MRow_128 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 128 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_128_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 128 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_128_ok : checkLimbsB 32 4294967296 1009 1050 128 0 (spComb 0 case2MRow_128 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_129 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 129 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_129_bind : case2MRow_129 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 129 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_129_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 129 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_129_ok : checkLimbsB 32 4294967296 1009 1050 129 0 (spComb 0 case2MRow_129 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_130 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 130 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_130_bind : case2MRow_130 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 130 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_130_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 130 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_130_ok : checkLimbsB 32 4294967296 1009 1050 130 0 (spComb 0 case2MRow_130 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_131 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 131 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_131_bind : case2MRow_131 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 131 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_131_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 131 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_131_ok : checkLimbsB 32 4294967296 1009 1050 131 0 (spComb 0 case2MRow_131 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_132 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 132 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_132_bind : case2MRow_132 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 132 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_132_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 132 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_132_ok : checkLimbsB 32 4294967296 1009 1050 132 0 (spComb 0 case2MRow_132 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_133 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 133 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_133_bind : case2MRow_133 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 133 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_133_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 133 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_133_ok : checkLimbsB 32 4294967296 1009 1050 133 0 (spComb 0 case2MRow_133 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_134 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 134 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_134_bind : case2MRow_134 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 134 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_134_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 134 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_134_ok : checkLimbsB 32 4294967296 1009 1050 134 0 (spComb 0 case2MRow_134 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_135 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 135 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_135_bind : case2MRow_135 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 135 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_135_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 135 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_135_ok : checkLimbsB 32 4294967296 1009 1050 135 0 (spComb 0 case2MRow_135 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_136 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 136 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_136_bind : case2MRow_136 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 136 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_136_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 136 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_136_ok : checkLimbsB 32 4294967296 1009 1050 136 0 (spComb 0 case2MRow_136 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_137 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 137 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_137_bind : case2MRow_137 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 137 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_137_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 137 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_137_ok : checkLimbsB 32 4294967296 1009 1050 137 0 (spComb 0 case2MRow_137 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_138 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 138 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_138_bind : case2MRow_138 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 138 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_138_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 138 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_138_ok : checkLimbsB 32 4294967296 1009 1050 138 0 (spComb 0 case2MRow_138 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_139 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 139 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_139_bind : case2MRow_139 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 139 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_139_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 139 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_139_ok : checkLimbsB 32 4294967296 1009 1050 139 0 (spComb 0 case2MRow_139 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_140 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 140 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_140_bind : case2MRow_140 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 140 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_140_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 140 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_140_ok : checkLimbsB 32 4294967296 1009 1050 140 0 (spComb 0 case2MRow_140 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_141 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 141 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_141_bind : case2MRow_141 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 141 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_141_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 141 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_141_ok : checkLimbsB 32 4294967296 1009 1050 141 0 (spComb 0 case2MRow_141 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_142 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 142 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_142_bind : case2MRow_142 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 142 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_142_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 142 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_142_ok : checkLimbsB 32 4294967296 1009 1050 142 0 (spComb 0 case2MRow_142 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_143 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 143 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_143_bind : case2MRow_143 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 143 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_143_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 143 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_143_ok : checkLimbsB 32 4294967296 1009 1050 143 0 (spComb 0 case2MRow_143 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_144 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 144 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_144_bind : case2MRow_144 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 144 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_144_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 144 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_144_ok : checkLimbsB 32 4294967296 1009 1050 144 0 (spComb 0 case2MRow_144 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_145 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 145 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_145_bind : case2MRow_145 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 145 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_145_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 145 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_145_ok : checkLimbsB 32 4294967296 1009 1050 145 0 (spComb 0 case2MRow_145 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_146 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 146 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_146_bind : case2MRow_146 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 146 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_146_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 146 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_146_ok : checkLimbsB 32 4294967296 1009 1050 146 0 (spComb 0 case2MRow_146 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_147 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 147 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_147_bind : case2MRow_147 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 147 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_147_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 147 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_147_ok : checkLimbsB 32 4294967296 1009 1050 147 0 (spComb 0 case2MRow_147 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_148 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 148 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_148_bind : case2MRow_148 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 148 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_148_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 148 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_148_ok : checkLimbsB 32 4294967296 1009 1050 148 0 (spComb 0 case2MRow_148 case2NPacked) = true := case2Product (by decide +kernel)

def case2MRow_149 : List ℕ := case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 149 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case2MRow_149_bind : case2MRow_149 = case2PivLow.map (entryMod53 1009 19 9 (case2Rows.getD 149 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case2NBound_149_ok : checkLimbBoundB 32 4294967296 1009 1050 (case2NPacked.getD 149 0) = true := Packed53.bound_at case2InverseBounds case2NPacked_length (by decide)
theorem case2Row_149_ok : checkLimbsB 32 4294967296 1009 1050 149 0 (spComb 0 case2MRow_149 case2NPacked) = true := case2Product (by decide +kernel)

end Conjectures.Erdos.P931
