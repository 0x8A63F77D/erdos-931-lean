module
public import Erdos931.FiveThree.Case11.FiveThreeCase11Data

@[expose] public section

namespace Conjectures.Erdos.P931
open Packed53.Width30

def case11MRow_116 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 116 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_116_bind : case11MRow_116 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 116 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_116_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 116 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_116_ok : checkLimbsB 30 1073741824 1009 343 116 0 (spComb 0 case11MRow_116 case11NPacked) = true := case11Product (cached tabU8 tabV0 tabS29 (by decide +kernel))

def case11MRow_117 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 117 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_117_bind : case11MRow_117 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 117 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_117_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 117 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_117_ok : checkLimbsB 30 1073741824 1009 343 117 0 (spComb 0 case11MRow_117 case11NPacked) = true := case11Product (cached tabU8 tabV1 tabS77 (by decide +kernel))

def case11MRow_118 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 118 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_118_bind : case11MRow_118 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 118 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_118_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 118 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_118_ok : checkLimbsB 30 1073741824 1009 343 118 0 (spComb 0 case11MRow_118 case11NPacked) = true := case11Product (cached tabU8 tabV1 tabS78 (by decide +kernel))

def case11MRow_119 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 119 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_119_bind : case11MRow_119 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 119 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_119_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 119 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_119_ok : checkLimbsB 30 1073741824 1009 343 119 0 (spComb 0 case11MRow_119 case11NPacked) = true := case11Product (cached tabU8 tabV1 tabS79 (by decide +kernel))

def case11MRow_120 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 120 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_120_bind : case11MRow_120 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 120 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_120_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 120 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_120_ok : checkLimbsB 30 1073741824 1009 343 120 0 (spComb 0 case11MRow_120 case11NPacked) = true := case11Product (cached tabU8 tabV1 tabS27 (by decide +kernel))

def case11MRow_121 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 121 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_121_bind : case11MRow_121 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 121 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_121_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 121 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_121_ok : checkLimbsB 30 1073741824 1009 343 121 0 (spComb 0 case11MRow_121 case11NPacked) = true := case11Product (cached tabU8 tabV1 tabS28 (by decide +kernel))

def case11MRow_122 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 122 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_122_bind : case11MRow_122 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 122 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_122_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 122 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_122_ok : checkLimbsB 30 1073741824 1009 343 122 0 (spComb 0 case11MRow_122 case11NPacked) = true := case11Product (cached tabU8 tabV1 tabS29 (by decide +kernel))

def case11MRow_123 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 123 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_123_bind : case11MRow_123 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 123 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_123_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 123 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_123_ok : checkLimbsB 30 1073741824 1009 343 123 0 (spComb 0 case11MRow_123 case11NPacked) = true := case11Product (cached tabU8 tabV1 tabS30 (by decide +kernel))

def case11MRow_124 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 124 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_124_bind : case11MRow_124 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 124 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_124_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 124 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_124_ok : checkLimbsB 30 1073741824 1009 343 124 0 (spComb 0 case11MRow_124 case11NPacked) = true := case11Product (cached tabU8 tabV2 tabS77 (by decide +kernel))

def case11MRow_125 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 125 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_125_bind : case11MRow_125 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 125 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_125_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 125 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_125_ok : checkLimbsB 30 1073741824 1009 343 125 0 (spComb 0 case11MRow_125 case11NPacked) = true := case11Product (cached tabU8 tabV2 tabS27 (by decide +kernel))

def case11MRow_126 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 126 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_126_bind : case11MRow_126 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 126 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_126_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 126 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_126_ok : checkLimbsB 30 1073741824 1009 343 126 0 (spComb 0 case11MRow_126 case11NPacked) = true := case11Product (cached tabU8 tabV2 tabS28 (by decide +kernel))

def case11MRow_127 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 127 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_127_bind : case11MRow_127 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 127 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_127_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 127 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_127_ok : checkLimbsB 30 1073741824 1009 343 127 0 (spComb 0 case11MRow_127 case11NPacked) = true := case11Product (cached tabU8 tabV2 tabS29 (by decide +kernel))

def case11MRow_128 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 128 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_128_bind : case11MRow_128 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 128 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_128_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 128 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_128_ok : checkLimbsB 30 1073741824 1009 343 128 0 (spComb 0 case11MRow_128 case11NPacked) = true := case11Product (cached tabU8 tabV2 tabS30 (by decide +kernel))

def case11MRow_129 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 129 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_129_bind : case11MRow_129 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 129 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_129_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 129 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_129_ok : checkLimbsB 30 1073741824 1009 343 129 0 (spComb 0 case11MRow_129 case11NPacked) = true := case11Product (cached tabU8 tabV2 tabS31 (by decide +kernel))

def case11MRow_130 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 130 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_130_bind : case11MRow_130 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 130 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_130_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 130 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_130_ok : checkLimbsB 30 1073741824 1009 343 130 0 (spComb 0 case11MRow_130 case11NPacked) = true := case11Product (cached tabU8 tabV2 tabS17 (by decide +kernel))

def case11MRow_131 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 131 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_131_bind : case11MRow_131 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 131 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_131_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 131 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_131_ok : checkLimbsB 30 1073741824 1009 343 131 0 (spComb 0 case11MRow_131 case11NPacked) = true := case11Product (cached tabU8 tabV2 tabS18 (by decide +kernel))

def case11MRow_132 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 132 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_132_bind : case11MRow_132 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 132 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_132_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 132 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_132_ok : checkLimbsB 30 1073741824 1009 343 132 0 (spComb 0 case11MRow_132 case11NPacked) = true := case11Product (cached tabU8 tabV3 tabS27 (by decide +kernel))

def case11MRow_133 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 133 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_133_bind : case11MRow_133 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 133 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_133_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 133 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_133_ok : checkLimbsB 30 1073741824 1009 343 133 0 (spComb 0 case11MRow_133 case11NPacked) = true := case11Product (cached tabU8 tabV3 tabS28 (by decide +kernel))

def case11MRow_134 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 134 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_134_bind : case11MRow_134 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 134 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_134_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 134 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_134_ok : checkLimbsB 30 1073741824 1009 343 134 0 (spComb 0 case11MRow_134 case11NPacked) = true := case11Product (cached tabU8 tabV3 tabS29 (by decide +kernel))

def case11MRow_135 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 135 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_135_bind : case11MRow_135 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 135 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_135_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 135 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_135_ok : checkLimbsB 30 1073741824 1009 343 135 0 (spComb 0 case11MRow_135 case11NPacked) = true := case11Product (cached tabU8 tabV3 tabS30 (by decide +kernel))

def case11MRow_136 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 136 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_136_bind : case11MRow_136 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 136 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_136_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 136 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_136_ok : checkLimbsB 30 1073741824 1009 343 136 0 (spComb 0 case11MRow_136 case11NPacked) = true := case11Product (cached tabU8 tabV3 tabS31 (by decide +kernel))

def case11MRow_137 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 137 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_137_bind : case11MRow_137 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 137 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_137_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 137 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_137_ok : checkLimbsB 30 1073741824 1009 343 137 0 (spComb 0 case11MRow_137 case11NPacked) = true := case11Product (cached tabU8 tabV3 tabS32 (by decide +kernel))

def case11MRow_138 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 138 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_138_bind : case11MRow_138 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 138 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_138_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 138 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_138_ok : checkLimbsB 30 1073741824 1009 343 138 0 (spComb 0 case11MRow_138 case11NPacked) = true := case11Product (cached tabU8 tabV3 tabS17 (by decide +kernel))

def case11MRow_139 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 139 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_139_bind : case11MRow_139 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 139 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_139_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 139 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_139_ok : checkLimbsB 30 1073741824 1009 343 139 0 (spComb 0 case11MRow_139 case11NPacked) = true := case11Product (cached tabU8 tabV3 tabS18 (by decide +kernel))

def case11MRow_140 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 140 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_140_bind : case11MRow_140 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 140 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_140_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 140 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_140_ok : checkLimbsB 30 1073741824 1009 343 140 0 (spComb 0 case11MRow_140 case11NPacked) = true := case11Product (cached tabU8 tabV3 tabS19 (by decide +kernel))

def case11MRow_141 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 141 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_141_bind : case11MRow_141 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 141 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_141_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 141 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_141_ok : checkLimbsB 30 1073741824 1009 343 141 0 (spComb 0 case11MRow_141 case11NPacked) = true := case11Product (cached tabU8 tabV3 tabS20 (by decide +kernel))

def case11MRow_142 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 142 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_142_bind : case11MRow_142 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 142 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_142_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 142 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_142_ok : checkLimbsB 30 1073741824 1009 343 142 0 (spComb 0 case11MRow_142 case11NPacked) = true := case11Product (cached tabU8 tabV3 tabS12 (by decide +kernel))

def case11MRow_143 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 143 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_143_bind : case11MRow_143 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 143 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_143_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 143 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_143_ok : checkLimbsB 30 1073741824 1009 343 143 0 (spComb 0 case11MRow_143 case11NPacked) = true := case11Product (cached tabU8 tabV3 tabS13 (by decide +kernel))

def case11MRow_144 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 144 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_144_bind : case11MRow_144 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 144 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_144_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 144 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_144_ok : checkLimbsB 30 1073741824 1009 343 144 0 (spComb 0 case11MRow_144 case11NPacked) = true := case11Product (cached tabU9 tabV0 tabS77 (by decide +kernel))

def case11MRow_145 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 145 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_145_bind : case11MRow_145 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 145 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_145_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 145 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_145_ok : checkLimbsB 30 1073741824 1009 343 145 0 (spComb 0 case11MRow_145 case11NPacked) = true := case11Product (cached tabU9 tabV0 tabS78 (by decide +kernel))

def case11MRow_146 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 146 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_146_bind : case11MRow_146 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 146 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_146_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 146 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_146_ok : checkLimbsB 30 1073741824 1009 343 146 0 (spComb 0 case11MRow_146 case11NPacked) = true := case11Product (cached tabU9 tabV0 tabS79 (by decide +kernel))

def case11MRow_147 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 147 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_147_bind : case11MRow_147 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 147 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_147_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 147 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_147_ok : checkLimbsB 30 1073741824 1009 343 147 0 (spComb 0 case11MRow_147 case11NPacked) = true := case11Product (cached tabU9 tabV0 tabS80 (by decide +kernel))

def case11MRow_148 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 148 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_148_bind : case11MRow_148 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 148 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_148_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 148 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_148_ok : checkLimbsB 30 1073741824 1009 343 148 0 (spComb 0 case11MRow_148 case11NPacked) = true := case11Product (cached tabU9 tabV0 tabS83 (by decide +kernel))

def case11MRow_149 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 149 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_149_bind : case11MRow_149 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 149 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_149_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 149 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_149_ok : checkLimbsB 30 1073741824 1009 343 149 0 (spComb 0 case11MRow_149 case11NPacked) = true := case11Product (cached tabU9 tabV0 tabS27 (by decide +kernel))

def case11MRow_150 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 150 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_150_bind : case11MRow_150 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 150 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_150_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 150 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_150_ok : checkLimbsB 30 1073741824 1009 343 150 0 (spComb 0 case11MRow_150 case11NPacked) = true := case11Product (cached tabU9 tabV0 tabS28 (by decide +kernel))

def case11MRow_151 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 151 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_151_bind : case11MRow_151 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 151 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_151_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 151 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_151_ok : checkLimbsB 30 1073741824 1009 343 151 0 (spComb 0 case11MRow_151 case11NPacked) = true := case11Product (cached tabU9 tabV1 tabS77 (by decide +kernel))

def case11MRow_152 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 152 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_152_bind : case11MRow_152 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 152 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_152_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 152 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_152_ok : checkLimbsB 30 1073741824 1009 343 152 0 (spComb 0 case11MRow_152 case11NPacked) = true := case11Product (cached tabU9 tabV1 tabS78 (by decide +kernel))

def case11MRow_153 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 153 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_153_bind : case11MRow_153 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 153 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_153_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 153 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_153_ok : checkLimbsB 30 1073741824 1009 343 153 0 (spComb 0 case11MRow_153 case11NPacked) = true := case11Product (cached tabU9 tabV1 tabS27 (by decide +kernel))

def case11MRow_154 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 154 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_154_bind : case11MRow_154 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 154 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_154_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 154 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_154_ok : checkLimbsB 30 1073741824 1009 343 154 0 (spComb 0 case11MRow_154 case11NPacked) = true := case11Product (cached tabU9 tabV1 tabS28 (by decide +kernel))

def case11MRow_155 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 155 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_155_bind : case11MRow_155 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 155 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_155_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 155 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_155_ok : checkLimbsB 30 1073741824 1009 343 155 0 (spComb 0 case11MRow_155 case11NPacked) = true := case11Product (cached tabU9 tabV1 tabS29 (by decide +kernel))

def case11MRow_156 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 156 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_156_bind : case11MRow_156 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 156 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_156_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 156 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_156_ok : checkLimbsB 30 1073741824 1009 343 156 0 (spComb 0 case11MRow_156 case11NPacked) = true := case11Product (cached tabU9 tabV2 tabS27 (by decide +kernel))

def case11MRow_157 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 157 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_157_bind : case11MRow_157 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 157 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_157_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 157 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_157_ok : checkLimbsB 30 1073741824 1009 343 157 0 (spComb 0 case11MRow_157 case11NPacked) = true := case11Product (cached tabU9 tabV2 tabS28 (by decide +kernel))

def case11MRow_158 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 158 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_158_bind : case11MRow_158 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 158 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_158_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 158 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_158_ok : checkLimbsB 30 1073741824 1009 343 158 0 (spComb 0 case11MRow_158 case11NPacked) = true := case11Product (cached tabU9 tabV2 tabS29 (by decide +kernel))

def case11MRow_159 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 159 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_159_bind : case11MRow_159 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 159 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_159_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 159 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_159_ok : checkLimbsB 30 1073741824 1009 343 159 0 (spComb 0 case11MRow_159 case11NPacked) = true := case11Product (cached tabU9 tabV2 tabS30 (by decide +kernel))

def case11MRow_160 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 160 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_160_bind : case11MRow_160 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 160 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_160_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 160 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_160_ok : checkLimbsB 30 1073741824 1009 343 160 0 (spComb 0 case11MRow_160 case11NPacked) = true := case11Product (cached tabU9 tabV2 tabS17 (by decide +kernel))

def case11MRow_161 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 161 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_161_bind : case11MRow_161 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 161 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_161_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 161 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_161_ok : checkLimbsB 30 1073741824 1009 343 161 0 (spComb 0 case11MRow_161 case11NPacked) = true := case11Product (cached tabU9 tabV3 tabS27 (by decide +kernel))

def case11MRow_162 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 162 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_162_bind : case11MRow_162 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 162 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_162_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 162 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_162_ok : checkLimbsB 30 1073741824 1009 343 162 0 (spComb 0 case11MRow_162 case11NPacked) = true := case11Product (cached tabU9 tabV3 tabS28 (by decide +kernel))

def case11MRow_163 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 163 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_163_bind : case11MRow_163 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 163 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_163_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 163 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_163_ok : checkLimbsB 30 1073741824 1009 343 163 0 (spComb 0 case11MRow_163 case11NPacked) = true := case11Product (cached tabU9 tabV3 tabS29 (by decide +kernel))

def case11MRow_164 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 164 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_164_bind : case11MRow_164 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 164 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_164_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 164 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_164_ok : checkLimbsB 30 1073741824 1009 343 164 0 (spComb 0 case11MRow_164 case11NPacked) = true := case11Product (cached tabU9 tabV3 tabS30 (by decide +kernel))

def case11MRow_165 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 165 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_165_bind : case11MRow_165 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 165 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_165_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 165 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_165_ok : checkLimbsB 30 1073741824 1009 343 165 0 (spComb 0 case11MRow_165 case11NPacked) = true := case11Product (cached tabU9 tabV3 tabS31 (by decide +kernel))

def case11MRow_166 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 166 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_166_bind : case11MRow_166 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 166 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_166_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 166 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_166_ok : checkLimbsB 30 1073741824 1009 343 166 0 (spComb 0 case11MRow_166 case11NPacked) = true := case11Product (cached tabU9 tabV3 tabS17 (by decide +kernel))

def case11MRow_167 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 167 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_167_bind : case11MRow_167 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 167 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_167_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 167 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_167_ok : checkLimbsB 30 1073741824 1009 343 167 0 (spComb 0 case11MRow_167 case11NPacked) = true := case11Product (cached tabU9 tabV3 tabS18 (by decide +kernel))

def case11MRow_168 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 168 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_168_bind : case11MRow_168 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 168 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_168_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 168 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_168_ok : checkLimbsB 30 1073741824 1009 343 168 0 (spComb 0 case11MRow_168 case11NPacked) = true := case11Product (cached tabU9 tabV3 tabS19 (by decide +kernel))

def case11MRow_169 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 169 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_169_bind : case11MRow_169 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 169 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_169_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 169 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_169_ok : checkLimbsB 30 1073741824 1009 343 169 0 (spComb 0 case11MRow_169 case11NPacked) = true := case11Product (cached tabU9 tabV3 tabS12 (by decide +kernel))

def case11MRow_170 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 170 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_170_bind : case11MRow_170 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 170 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_170_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 170 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_170_ok : checkLimbsB 30 1073741824 1009 343 170 0 (spComb 0 case11MRow_170 case11NPacked) = true := case11Product (cached tabU10 tabV0 tabS77 (by decide +kernel))

def case11MRow_171 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 171 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_171_bind : case11MRow_171 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 171 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_171_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 171 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_171_ok : checkLimbsB 30 1073741824 1009 343 171 0 (spComb 0 case11MRow_171 case11NPacked) = true := case11Product (cached tabU10 tabV0 tabS78 (by decide +kernel))

def case11MRow_172 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 172 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_172_bind : case11MRow_172 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 172 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_172_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 172 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_172_ok : checkLimbsB 30 1073741824 1009 343 172 0 (spComb 0 case11MRow_172 case11NPacked) = true := case11Product (cached tabU10 tabV0 tabS79 (by decide +kernel))

def case11MRow_173 : List ℕ := case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 173 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case11MRow_173_bind : case11MRow_173 = case11PivLow.map (entryMod53 1009 15 3 (case11Rows.getD 173 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case11NBound_173_ok : checkLimbBoundB 30 1073741824 1009 343 (case11NPacked.getD 173 0) = true := Packed53.Width30.bound_at case11InverseBounds case11NPacked_length (by decide)
theorem case11Row_173_ok : checkLimbsB 30 1073741824 1009 343 173 0 (spComb 0 case11MRow_173 case11NPacked) = true := case11Product (cached tabU10 tabV0 tabS27 (by decide +kernel))

end Conjectures.Erdos.P931
