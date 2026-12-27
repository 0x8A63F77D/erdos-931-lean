module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case10.FiveThreeCase10NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case10MRow_120 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 120 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_120_bind : case10MRow_120 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 120 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_120_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 120 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_120_ok : checkLimbsB 32 4294967296 1009 1017 120 0 (spComb 0 case10MRow_120 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_121 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 121 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_121_bind : case10MRow_121 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 121 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_121_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 121 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_121_ok : checkLimbsB 32 4294967296 1009 1017 121 0 (spComb 0 case10MRow_121 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_122 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 122 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_122_bind : case10MRow_122 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 122 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_122_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 122 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_122_ok : checkLimbsB 32 4294967296 1009 1017 122 0 (spComb 0 case10MRow_122 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_123 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 123 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_123_bind : case10MRow_123 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 123 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_123_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 123 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_123_ok : checkLimbsB 32 4294967296 1009 1017 123 0 (spComb 0 case10MRow_123 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_124 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 124 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_124_bind : case10MRow_124 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 124 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_124_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 124 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_124_ok : checkLimbsB 32 4294967296 1009 1017 124 0 (spComb 0 case10MRow_124 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_125 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 125 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_125_bind : case10MRow_125 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 125 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_125_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 125 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_125_ok : checkLimbsB 32 4294967296 1009 1017 125 0 (spComb 0 case10MRow_125 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_126 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 126 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_126_bind : case10MRow_126 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 126 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_126_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 126 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_126_ok : checkLimbsB 32 4294967296 1009 1017 126 0 (spComb 0 case10MRow_126 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_127 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 127 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_127_bind : case10MRow_127 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 127 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_127_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 127 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_127_ok : checkLimbsB 32 4294967296 1009 1017 127 0 (spComb 0 case10MRow_127 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_128 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 128 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_128_bind : case10MRow_128 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 128 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_128_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 128 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_128_ok : checkLimbsB 32 4294967296 1009 1017 128 0 (spComb 0 case10MRow_128 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_129 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 129 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_129_bind : case10MRow_129 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 129 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_129_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 129 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_129_ok : checkLimbsB 32 4294967296 1009 1017 129 0 (spComb 0 case10MRow_129 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_130 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 130 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_130_bind : case10MRow_130 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 130 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_130_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 130 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_130_ok : checkLimbsB 32 4294967296 1009 1017 130 0 (spComb 0 case10MRow_130 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_131 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 131 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_131_bind : case10MRow_131 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 131 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_131_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 131 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_131_ok : checkLimbsB 32 4294967296 1009 1017 131 0 (spComb 0 case10MRow_131 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_132 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 132 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_132_bind : case10MRow_132 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 132 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_132_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 132 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_132_ok : checkLimbsB 32 4294967296 1009 1017 132 0 (spComb 0 case10MRow_132 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_133 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 133 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_133_bind : case10MRow_133 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 133 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_133_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 133 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_133_ok : checkLimbsB 32 4294967296 1009 1017 133 0 (spComb 0 case10MRow_133 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_134 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 134 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_134_bind : case10MRow_134 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 134 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_134_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 134 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_134_ok : checkLimbsB 32 4294967296 1009 1017 134 0 (spComb 0 case10MRow_134 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_135 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 135 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_135_bind : case10MRow_135 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 135 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_135_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 135 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_135_ok : checkLimbsB 32 4294967296 1009 1017 135 0 (spComb 0 case10MRow_135 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_136 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 136 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_136_bind : case10MRow_136 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 136 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_136_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 136 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_136_ok : checkLimbsB 32 4294967296 1009 1017 136 0 (spComb 0 case10MRow_136 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_137 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 137 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_137_bind : case10MRow_137 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 137 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_137_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 137 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_137_ok : checkLimbsB 32 4294967296 1009 1017 137 0 (spComb 0 case10MRow_137 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_138 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 138 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_138_bind : case10MRow_138 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 138 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_138_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 138 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_138_ok : checkLimbsB 32 4294967296 1009 1017 138 0 (spComb 0 case10MRow_138 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_139 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 139 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_139_bind : case10MRow_139 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 139 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_139_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 139 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_139_ok : checkLimbsB 32 4294967296 1009 1017 139 0 (spComb 0 case10MRow_139 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_140 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 140 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_140_bind : case10MRow_140 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 140 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_140_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 140 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_140_ok : checkLimbsB 32 4294967296 1009 1017 140 0 (spComb 0 case10MRow_140 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_141 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 141 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_141_bind : case10MRow_141 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 141 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_141_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 141 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_141_ok : checkLimbsB 32 4294967296 1009 1017 141 0 (spComb 0 case10MRow_141 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_142 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 142 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_142_bind : case10MRow_142 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 142 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_142_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 142 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_142_ok : checkLimbsB 32 4294967296 1009 1017 142 0 (spComb 0 case10MRow_142 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_143 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 143 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_143_bind : case10MRow_143 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 143 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_143_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 143 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_143_ok : checkLimbsB 32 4294967296 1009 1017 143 0 (spComb 0 case10MRow_143 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_144 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 144 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_144_bind : case10MRow_144 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 144 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_144_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 144 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_144_ok : checkLimbsB 32 4294967296 1009 1017 144 0 (spComb 0 case10MRow_144 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_145 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 145 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_145_bind : case10MRow_145 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 145 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_145_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 145 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_145_ok : checkLimbsB 32 4294967296 1009 1017 145 0 (spComb 0 case10MRow_145 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_146 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 146 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_146_bind : case10MRow_146 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 146 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_146_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 146 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_146_ok : checkLimbsB 32 4294967296 1009 1017 146 0 (spComb 0 case10MRow_146 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_147 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 147 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_147_bind : case10MRow_147 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 147 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_147_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 147 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_147_ok : checkLimbsB 32 4294967296 1009 1017 147 0 (spComb 0 case10MRow_147 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_148 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 148 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_148_bind : case10MRow_148 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 148 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_148_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 148 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_148_ok : checkLimbsB 32 4294967296 1009 1017 148 0 (spComb 0 case10MRow_148 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_149 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 149 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_149_bind : case10MRow_149 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 149 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_149_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 149 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_149_ok : checkLimbsB 32 4294967296 1009 1017 149 0 (spComb 0 case10MRow_149 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_150 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 150 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_150_bind : case10MRow_150 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 150 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_150_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 150 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_150_ok : checkLimbsB 32 4294967296 1009 1017 150 0 (spComb 0 case10MRow_150 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_151 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 151 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_151_bind : case10MRow_151 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 151 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_151_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 151 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_151_ok : checkLimbsB 32 4294967296 1009 1017 151 0 (spComb 0 case10MRow_151 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_152 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 152 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_152_bind : case10MRow_152 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 152 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_152_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 152 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_152_ok : checkLimbsB 32 4294967296 1009 1017 152 0 (spComb 0 case10MRow_152 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_153 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 153 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_153_bind : case10MRow_153 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 153 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_153_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 153 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_153_ok : checkLimbsB 32 4294967296 1009 1017 153 0 (spComb 0 case10MRow_153 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_154 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 154 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_154_bind : case10MRow_154 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 154 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_154_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 154 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_154_ok : checkLimbsB 32 4294967296 1009 1017 154 0 (spComb 0 case10MRow_154 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_155 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 155 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_155_bind : case10MRow_155 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 155 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_155_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 155 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_155_ok : checkLimbsB 32 4294967296 1009 1017 155 0 (spComb 0 case10MRow_155 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_156 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 156 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_156_bind : case10MRow_156 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 156 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_156_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 156 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_156_ok : checkLimbsB 32 4294967296 1009 1017 156 0 (spComb 0 case10MRow_156 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_157 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 157 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_157_bind : case10MRow_157 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 157 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_157_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 157 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_157_ok : checkLimbsB 32 4294967296 1009 1017 157 0 (spComb 0 case10MRow_157 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_158 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 158 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_158_bind : case10MRow_158 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 158 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_158_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 158 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_158_ok : checkLimbsB 32 4294967296 1009 1017 158 0 (spComb 0 case10MRow_158 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_159 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 159 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_159_bind : case10MRow_159 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 159 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_159_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 159 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_159_ok : checkLimbsB 32 4294967296 1009 1017 159 0 (spComb 0 case10MRow_159 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_160 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 160 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_160_bind : case10MRow_160 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 160 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_160_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 160 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_160_ok : checkLimbsB 32 4294967296 1009 1017 160 0 (spComb 0 case10MRow_160 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_161 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 161 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_161_bind : case10MRow_161 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 161 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_161_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 161 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_161_ok : checkLimbsB 32 4294967296 1009 1017 161 0 (spComb 0 case10MRow_161 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_162 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 162 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_162_bind : case10MRow_162 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 162 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_162_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 162 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_162_ok : checkLimbsB 32 4294967296 1009 1017 162 0 (spComb 0 case10MRow_162 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_163 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 163 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_163_bind : case10MRow_163 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 163 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_163_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 163 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_163_ok : checkLimbsB 32 4294967296 1009 1017 163 0 (spComb 0 case10MRow_163 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_164 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 164 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_164_bind : case10MRow_164 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 164 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_164_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 164 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_164_ok : checkLimbsB 32 4294967296 1009 1017 164 0 (spComb 0 case10MRow_164 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_165 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 165 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_165_bind : case10MRow_165 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 165 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_165_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 165 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_165_ok : checkLimbsB 32 4294967296 1009 1017 165 0 (spComb 0 case10MRow_165 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_166 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 166 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_166_bind : case10MRow_166 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 166 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_166_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 166 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_166_ok : checkLimbsB 32 4294967296 1009 1017 166 0 (spComb 0 case10MRow_166 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_167 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 167 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_167_bind : case10MRow_167 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 167 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_167_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 167 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_167_ok : checkLimbsB 32 4294967296 1009 1017 167 0 (spComb 0 case10MRow_167 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_168 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 168 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_168_bind : case10MRow_168 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 168 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_168_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 168 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_168_ok : checkLimbsB 32 4294967296 1009 1017 168 0 (spComb 0 case10MRow_168 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_169 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 169 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_169_bind : case10MRow_169 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 169 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_169_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 169 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_169_ok : checkLimbsB 32 4294967296 1009 1017 169 0 (spComb 0 case10MRow_169 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_170 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 170 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_170_bind : case10MRow_170 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 170 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_170_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 170 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_170_ok : checkLimbsB 32 4294967296 1009 1017 170 0 (spComb 0 case10MRow_170 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_171 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 171 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_171_bind : case10MRow_171 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 171 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_171_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 171 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_171_ok : checkLimbsB 32 4294967296 1009 1017 171 0 (spComb 0 case10MRow_171 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_172 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 172 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_172_bind : case10MRow_172 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 172 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_172_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 172 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_172_ok : checkLimbsB 32 4294967296 1009 1017 172 0 (spComb 0 case10MRow_172 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_173 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 173 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_173_bind : case10MRow_173 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 173 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_173_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 173 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_173_ok : checkLimbsB 32 4294967296 1009 1017 173 0 (spComb 0 case10MRow_173 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_174 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 174 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_174_bind : case10MRow_174 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 174 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_174_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 174 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_174_ok : checkLimbsB 32 4294967296 1009 1017 174 0 (spComb 0 case10MRow_174 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_175 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 175 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_175_bind : case10MRow_175 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 175 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_175_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 175 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_175_ok : checkLimbsB 32 4294967296 1009 1017 175 0 (spComb 0 case10MRow_175 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_176 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 176 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_176_bind : case10MRow_176 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 176 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_176_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 176 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_176_ok : checkLimbsB 32 4294967296 1009 1017 176 0 (spComb 0 case10MRow_176 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_177 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 177 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_177_bind : case10MRow_177 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 177 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_177_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 177 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_177_ok : checkLimbsB 32 4294967296 1009 1017 177 0 (spComb 0 case10MRow_177 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_178 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 178 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_178_bind : case10MRow_178 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 178 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_178_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 178 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_178_ok : checkLimbsB 32 4294967296 1009 1017 178 0 (spComb 0 case10MRow_178 case10NPacked) = true := case10Product (by decide +kernel)

def case10MRow_179 : List ℕ := case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 179 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case10MRow_179_bind : case10MRow_179 = case10PivLow.map (entryMod53 1009 17 5 (case10Rows.getD 179 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case10NBound_179_ok : checkLimbBoundB 32 4294967296 1009 1017 (case10NPacked.getD 179 0) = true := Packed53.bound_at case10InverseBounds case10NPacked_length (by decide)
theorem case10Row_179_ok : checkLimbsB 32 4294967296 1009 1017 179 0 (spComb 0 case10MRow_179 case10NPacked) = true := case10Product (by decide +kernel)

end Conjectures.Erdos.P931
