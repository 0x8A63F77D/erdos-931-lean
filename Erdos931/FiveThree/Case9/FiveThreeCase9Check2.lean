module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case9.FiveThreeCase9NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case9MRow_90 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 90 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_90_bind : case9MRow_90 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 90 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_90_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 90 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_90_ok : checkLimbsB 32 4294967296 1009 1919 90 0 (spComb 0 case9MRow_90 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_91 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 91 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_91_bind : case9MRow_91 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 91 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_91_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 91 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_91_ok : checkLimbsB 32 4294967296 1009 1919 91 0 (spComb 0 case9MRow_91 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_92 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 92 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_92_bind : case9MRow_92 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 92 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_92_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 92 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_92_ok : checkLimbsB 32 4294967296 1009 1919 92 0 (spComb 0 case9MRow_92 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_93 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 93 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_93_bind : case9MRow_93 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 93 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_93_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 93 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_93_ok : checkLimbsB 32 4294967296 1009 1919 93 0 (spComb 0 case9MRow_93 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_94 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 94 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_94_bind : case9MRow_94 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 94 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_94_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 94 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_94_ok : checkLimbsB 32 4294967296 1009 1919 94 0 (spComb 0 case9MRow_94 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_95 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 95 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_95_bind : case9MRow_95 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 95 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_95_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 95 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_95_ok : checkLimbsB 32 4294967296 1009 1919 95 0 (spComb 0 case9MRow_95 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_96 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 96 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_96_bind : case9MRow_96 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 96 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_96_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 96 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_96_ok : checkLimbsB 32 4294967296 1009 1919 96 0 (spComb 0 case9MRow_96 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_97 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 97 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_97_bind : case9MRow_97 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 97 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_97_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 97 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_97_ok : checkLimbsB 32 4294967296 1009 1919 97 0 (spComb 0 case9MRow_97 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_98 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 98 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_98_bind : case9MRow_98 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 98 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_98_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 98 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_98_ok : checkLimbsB 32 4294967296 1009 1919 98 0 (spComb 0 case9MRow_98 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_99 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 99 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_99_bind : case9MRow_99 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 99 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_99_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 99 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_99_ok : checkLimbsB 32 4294967296 1009 1919 99 0 (spComb 0 case9MRow_99 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_100 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 100 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_100_bind : case9MRow_100 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 100 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_100_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 100 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_100_ok : checkLimbsB 32 4294967296 1009 1919 100 0 (spComb 0 case9MRow_100 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_101 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 101 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_101_bind : case9MRow_101 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 101 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_101_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 101 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_101_ok : checkLimbsB 32 4294967296 1009 1919 101 0 (spComb 0 case9MRow_101 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_102 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 102 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_102_bind : case9MRow_102 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 102 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_102_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 102 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_102_ok : checkLimbsB 32 4294967296 1009 1919 102 0 (spComb 0 case9MRow_102 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_103 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 103 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_103_bind : case9MRow_103 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 103 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_103_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 103 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_103_ok : checkLimbsB 32 4294967296 1009 1919 103 0 (spComb 0 case9MRow_103 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_104 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 104 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_104_bind : case9MRow_104 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 104 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_104_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 104 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_104_ok : checkLimbsB 32 4294967296 1009 1919 104 0 (spComb 0 case9MRow_104 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_105 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 105 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_105_bind : case9MRow_105 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 105 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_105_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 105 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_105_ok : checkLimbsB 32 4294967296 1009 1919 105 0 (spComb 0 case9MRow_105 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_106 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 106 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_106_bind : case9MRow_106 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 106 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_106_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 106 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_106_ok : checkLimbsB 32 4294967296 1009 1919 106 0 (spComb 0 case9MRow_106 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_107 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 107 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_107_bind : case9MRow_107 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 107 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_107_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 107 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_107_ok : checkLimbsB 32 4294967296 1009 1919 107 0 (spComb 0 case9MRow_107 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_108 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 108 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_108_bind : case9MRow_108 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 108 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_108_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 108 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_108_ok : checkLimbsB 32 4294967296 1009 1919 108 0 (spComb 0 case9MRow_108 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_109 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 109 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_109_bind : case9MRow_109 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 109 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_109_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 109 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_109_ok : checkLimbsB 32 4294967296 1009 1919 109 0 (spComb 0 case9MRow_109 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_110 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 110 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_110_bind : case9MRow_110 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 110 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_110_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 110 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_110_ok : checkLimbsB 32 4294967296 1009 1919 110 0 (spComb 0 case9MRow_110 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_111 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 111 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_111_bind : case9MRow_111 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 111 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_111_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 111 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_111_ok : checkLimbsB 32 4294967296 1009 1919 111 0 (spComb 0 case9MRow_111 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_112 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 112 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_112_bind : case9MRow_112 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 112 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_112_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 112 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_112_ok : checkLimbsB 32 4294967296 1009 1919 112 0 (spComb 0 case9MRow_112 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_113 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 113 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_113_bind : case9MRow_113 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 113 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_113_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 113 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_113_ok : checkLimbsB 32 4294967296 1009 1919 113 0 (spComb 0 case9MRow_113 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_114 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 114 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_114_bind : case9MRow_114 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 114 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_114_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 114 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_114_ok : checkLimbsB 32 4294967296 1009 1919 114 0 (spComb 0 case9MRow_114 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_115 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 115 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_115_bind : case9MRow_115 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 115 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_115_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 115 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_115_ok : checkLimbsB 32 4294967296 1009 1919 115 0 (spComb 0 case9MRow_115 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_116 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 116 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_116_bind : case9MRow_116 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 116 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_116_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 116 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_116_ok : checkLimbsB 32 4294967296 1009 1919 116 0 (spComb 0 case9MRow_116 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_117 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 117 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_117_bind : case9MRow_117 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 117 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_117_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 117 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_117_ok : checkLimbsB 32 4294967296 1009 1919 117 0 (spComb 0 case9MRow_117 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_118 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 118 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_118_bind : case9MRow_118 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 118 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_118_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 118 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_118_ok : checkLimbsB 32 4294967296 1009 1919 118 0 (spComb 0 case9MRow_118 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_119 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 119 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_119_bind : case9MRow_119 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 119 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_119_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 119 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_119_ok : checkLimbsB 32 4294967296 1009 1919 119 0 (spComb 0 case9MRow_119 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_120 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 120 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_120_bind : case9MRow_120 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 120 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_120_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 120 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_120_ok : checkLimbsB 32 4294967296 1009 1919 120 0 (spComb 0 case9MRow_120 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_121 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 121 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_121_bind : case9MRow_121 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 121 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_121_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 121 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_121_ok : checkLimbsB 32 4294967296 1009 1919 121 0 (spComb 0 case9MRow_121 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_122 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 122 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_122_bind : case9MRow_122 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 122 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_122_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 122 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_122_ok : checkLimbsB 32 4294967296 1009 1919 122 0 (spComb 0 case9MRow_122 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_123 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 123 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_123_bind : case9MRow_123 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 123 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_123_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 123 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_123_ok : checkLimbsB 32 4294967296 1009 1919 123 0 (spComb 0 case9MRow_123 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_124 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 124 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_124_bind : case9MRow_124 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 124 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_124_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 124 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_124_ok : checkLimbsB 32 4294967296 1009 1919 124 0 (spComb 0 case9MRow_124 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_125 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 125 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_125_bind : case9MRow_125 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 125 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_125_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 125 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_125_ok : checkLimbsB 32 4294967296 1009 1919 125 0 (spComb 0 case9MRow_125 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_126 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 126 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_126_bind : case9MRow_126 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 126 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_126_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 126 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_126_ok : checkLimbsB 32 4294967296 1009 1919 126 0 (spComb 0 case9MRow_126 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_127 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 127 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_127_bind : case9MRow_127 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 127 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_127_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 127 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_127_ok : checkLimbsB 32 4294967296 1009 1919 127 0 (spComb 0 case9MRow_127 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_128 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 128 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_128_bind : case9MRow_128 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 128 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_128_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 128 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_128_ok : checkLimbsB 32 4294967296 1009 1919 128 0 (spComb 0 case9MRow_128 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_129 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 129 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_129_bind : case9MRow_129 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 129 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_129_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 129 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_129_ok : checkLimbsB 32 4294967296 1009 1919 129 0 (spComb 0 case9MRow_129 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_130 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 130 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_130_bind : case9MRow_130 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 130 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_130_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 130 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_130_ok : checkLimbsB 32 4294967296 1009 1919 130 0 (spComb 0 case9MRow_130 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_131 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 131 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_131_bind : case9MRow_131 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 131 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_131_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 131 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_131_ok : checkLimbsB 32 4294967296 1009 1919 131 0 (spComb 0 case9MRow_131 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_132 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 132 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_132_bind : case9MRow_132 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 132 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_132_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 132 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_132_ok : checkLimbsB 32 4294967296 1009 1919 132 0 (spComb 0 case9MRow_132 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_133 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 133 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_133_bind : case9MRow_133 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 133 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_133_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 133 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_133_ok : checkLimbsB 32 4294967296 1009 1919 133 0 (spComb 0 case9MRow_133 case9NPacked) = true := case9Product (by decide +kernel)

def case9MRow_134 : List ℕ := case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 134 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case9MRow_134_bind : case9MRow_134 = case9PivLow.map (entryMod53 1009 21 7 (case9Rows.getD 134 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case9NBound_134_ok : checkLimbBoundB 32 4294967296 1009 1919 (case9NPacked.getD 134 0) = true := Packed53.bound_at case9InverseBounds case9NPacked_length (by decide)
theorem case9Row_134_ok : checkLimbsB 32 4294967296 1009 1919 134 0 (spComb 0 case9MRow_134 case9NPacked) = true := case9Product (by decide +kernel)

end Conjectures.Erdos.P931
