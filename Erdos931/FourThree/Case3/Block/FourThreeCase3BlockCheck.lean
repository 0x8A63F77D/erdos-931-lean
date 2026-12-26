module
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk0
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk1
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk2
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk3
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk4
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk5
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk6
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk7
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk8
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk9
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk10
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk11
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk12
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk13
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk14
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk15
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk16
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk17
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk18
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk19
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk20
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk21
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk22
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk23
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk24
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk25
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk26
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk27
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk28
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk29
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk30
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk31
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk32
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk33
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk34
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk35
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk36
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk37
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk38
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk39
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk40
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk41
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk42
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk43
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk44
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk45
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk46
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk47
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk48
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk49
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk50
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk51
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk52
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk53
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk54
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk55
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk56
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk57
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk58
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk59
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk60
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk61
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk62
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk63
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk64
public import Erdos931.FourThree.Case3.Block.FourThreeCase3BlockChunk65

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3BlockSlice4 : case3RangeCheck case3BlockOk 0 4 = true :=
  case3RangeCheck_join case3BlockOk 0 2 2 case3BlockChunk0 case3BlockChunk1

theorem case3BlockSlice6 : case3RangeCheck case3BlockOk 0 6 = true :=
  case3RangeCheck_join case3BlockOk 0 4 2 case3BlockSlice4 case3BlockChunk2

theorem case3BlockSlice8 : case3RangeCheck case3BlockOk 0 8 = true :=
  case3RangeCheck_join case3BlockOk 0 6 2 case3BlockSlice6 case3BlockChunk3

theorem case3BlockSlice10 : case3RangeCheck case3BlockOk 0 10 = true :=
  case3RangeCheck_join case3BlockOk 0 8 2 case3BlockSlice8 case3BlockChunk4

theorem case3BlockSlice12 : case3RangeCheck case3BlockOk 0 12 = true :=
  case3RangeCheck_join case3BlockOk 0 10 2 case3BlockSlice10 case3BlockChunk5

theorem case3BlockSlice14 : case3RangeCheck case3BlockOk 0 14 = true :=
  case3RangeCheck_join case3BlockOk 0 12 2 case3BlockSlice12 case3BlockChunk6

theorem case3BlockSlice16 : case3RangeCheck case3BlockOk 0 16 = true :=
  case3RangeCheck_join case3BlockOk 0 14 2 case3BlockSlice14 case3BlockChunk7

theorem case3BlockSlice18 : case3RangeCheck case3BlockOk 0 18 = true :=
  case3RangeCheck_join case3BlockOk 0 16 2 case3BlockSlice16 case3BlockChunk8

theorem case3BlockSlice20 : case3RangeCheck case3BlockOk 0 20 = true :=
  case3RangeCheck_join case3BlockOk 0 18 2 case3BlockSlice18 case3BlockChunk9

theorem case3BlockSlice22 : case3RangeCheck case3BlockOk 0 22 = true :=
  case3RangeCheck_join case3BlockOk 0 20 2 case3BlockSlice20 case3BlockChunk10

theorem case3BlockSlice24 : case3RangeCheck case3BlockOk 0 24 = true :=
  case3RangeCheck_join case3BlockOk 0 22 2 case3BlockSlice22 case3BlockChunk11

theorem case3BlockSlice26 : case3RangeCheck case3BlockOk 0 26 = true :=
  case3RangeCheck_join case3BlockOk 0 24 2 case3BlockSlice24 case3BlockChunk12

theorem case3BlockSlice28 : case3RangeCheck case3BlockOk 0 28 = true :=
  case3RangeCheck_join case3BlockOk 0 26 2 case3BlockSlice26 case3BlockChunk13

theorem case3BlockSlice30 : case3RangeCheck case3BlockOk 0 30 = true :=
  case3RangeCheck_join case3BlockOk 0 28 2 case3BlockSlice28 case3BlockChunk14

theorem case3BlockSlice32 : case3RangeCheck case3BlockOk 0 32 = true :=
  case3RangeCheck_join case3BlockOk 0 30 2 case3BlockSlice30 case3BlockChunk15

theorem case3BlockSlice34 : case3RangeCheck case3BlockOk 0 34 = true :=
  case3RangeCheck_join case3BlockOk 0 32 2 case3BlockSlice32 case3BlockChunk16

theorem case3BlockSlice36 : case3RangeCheck case3BlockOk 0 36 = true :=
  case3RangeCheck_join case3BlockOk 0 34 2 case3BlockSlice34 case3BlockChunk17

theorem case3BlockSlice38 : case3RangeCheck case3BlockOk 0 38 = true :=
  case3RangeCheck_join case3BlockOk 0 36 2 case3BlockSlice36 case3BlockChunk18

theorem case3BlockSlice40 : case3RangeCheck case3BlockOk 0 40 = true :=
  case3RangeCheck_join case3BlockOk 0 38 2 case3BlockSlice38 case3BlockChunk19

theorem case3BlockSlice42 : case3RangeCheck case3BlockOk 0 42 = true :=
  case3RangeCheck_join case3BlockOk 0 40 2 case3BlockSlice40 case3BlockChunk20

theorem case3BlockSlice44 : case3RangeCheck case3BlockOk 0 44 = true :=
  case3RangeCheck_join case3BlockOk 0 42 2 case3BlockSlice42 case3BlockChunk21

theorem case3BlockSlice46 : case3RangeCheck case3BlockOk 0 46 = true :=
  case3RangeCheck_join case3BlockOk 0 44 2 case3BlockSlice44 case3BlockChunk22

theorem case3BlockSlice48 : case3RangeCheck case3BlockOk 0 48 = true :=
  case3RangeCheck_join case3BlockOk 0 46 2 case3BlockSlice46 case3BlockChunk23

theorem case3BlockSlice50 : case3RangeCheck case3BlockOk 0 50 = true :=
  case3RangeCheck_join case3BlockOk 0 48 2 case3BlockSlice48 case3BlockChunk24

theorem case3BlockSlice52 : case3RangeCheck case3BlockOk 0 52 = true :=
  case3RangeCheck_join case3BlockOk 0 50 2 case3BlockSlice50 case3BlockChunk25

theorem case3BlockSlice54 : case3RangeCheck case3BlockOk 0 54 = true :=
  case3RangeCheck_join case3BlockOk 0 52 2 case3BlockSlice52 case3BlockChunk26

theorem case3BlockSlice56 : case3RangeCheck case3BlockOk 0 56 = true :=
  case3RangeCheck_join case3BlockOk 0 54 2 case3BlockSlice54 case3BlockChunk27

theorem case3BlockSlice58 : case3RangeCheck case3BlockOk 0 58 = true :=
  case3RangeCheck_join case3BlockOk 0 56 2 case3BlockSlice56 case3BlockChunk28

theorem case3BlockSlice60 : case3RangeCheck case3BlockOk 0 60 = true :=
  case3RangeCheck_join case3BlockOk 0 58 2 case3BlockSlice58 case3BlockChunk29

theorem case3BlockSlice62 : case3RangeCheck case3BlockOk 0 62 = true :=
  case3RangeCheck_join case3BlockOk 0 60 2 case3BlockSlice60 case3BlockChunk30

theorem case3BlockSlice64 : case3RangeCheck case3BlockOk 0 64 = true :=
  case3RangeCheck_join case3BlockOk 0 62 2 case3BlockSlice62 case3BlockChunk31

theorem case3BlockSlice66 : case3RangeCheck case3BlockOk 0 66 = true :=
  case3RangeCheck_join case3BlockOk 0 64 2 case3BlockSlice64 case3BlockChunk32

theorem case3BlockSlice68 : case3RangeCheck case3BlockOk 0 68 = true :=
  case3RangeCheck_join case3BlockOk 0 66 2 case3BlockSlice66 case3BlockChunk33

theorem case3BlockSlice70 : case3RangeCheck case3BlockOk 0 70 = true :=
  case3RangeCheck_join case3BlockOk 0 68 2 case3BlockSlice68 case3BlockChunk34

theorem case3BlockSlice72 : case3RangeCheck case3BlockOk 0 72 = true :=
  case3RangeCheck_join case3BlockOk 0 70 2 case3BlockSlice70 case3BlockChunk35

theorem case3BlockSlice74 : case3RangeCheck case3BlockOk 0 74 = true :=
  case3RangeCheck_join case3BlockOk 0 72 2 case3BlockSlice72 case3BlockChunk36

theorem case3BlockSlice76 : case3RangeCheck case3BlockOk 0 76 = true :=
  case3RangeCheck_join case3BlockOk 0 74 2 case3BlockSlice74 case3BlockChunk37

theorem case3BlockSlice78 : case3RangeCheck case3BlockOk 0 78 = true :=
  case3RangeCheck_join case3BlockOk 0 76 2 case3BlockSlice76 case3BlockChunk38

theorem case3BlockSlice80 : case3RangeCheck case3BlockOk 0 80 = true :=
  case3RangeCheck_join case3BlockOk 0 78 2 case3BlockSlice78 case3BlockChunk39

theorem case3BlockSlice82 : case3RangeCheck case3BlockOk 0 82 = true :=
  case3RangeCheck_join case3BlockOk 0 80 2 case3BlockSlice80 case3BlockChunk40

theorem case3BlockSlice84 : case3RangeCheck case3BlockOk 0 84 = true :=
  case3RangeCheck_join case3BlockOk 0 82 2 case3BlockSlice82 case3BlockChunk41

theorem case3BlockSlice86 : case3RangeCheck case3BlockOk 0 86 = true :=
  case3RangeCheck_join case3BlockOk 0 84 2 case3BlockSlice84 case3BlockChunk42

theorem case3BlockSlice88 : case3RangeCheck case3BlockOk 0 88 = true :=
  case3RangeCheck_join case3BlockOk 0 86 2 case3BlockSlice86 case3BlockChunk43

theorem case3BlockSlice90 : case3RangeCheck case3BlockOk 0 90 = true :=
  case3RangeCheck_join case3BlockOk 0 88 2 case3BlockSlice88 case3BlockChunk44

theorem case3BlockSlice92 : case3RangeCheck case3BlockOk 0 92 = true :=
  case3RangeCheck_join case3BlockOk 0 90 2 case3BlockSlice90 case3BlockChunk45

theorem case3BlockSlice94 : case3RangeCheck case3BlockOk 0 94 = true :=
  case3RangeCheck_join case3BlockOk 0 92 2 case3BlockSlice92 case3BlockChunk46

theorem case3BlockSlice96 : case3RangeCheck case3BlockOk 0 96 = true :=
  case3RangeCheck_join case3BlockOk 0 94 2 case3BlockSlice94 case3BlockChunk47

theorem case3BlockSlice98 : case3RangeCheck case3BlockOk 0 98 = true :=
  case3RangeCheck_join case3BlockOk 0 96 2 case3BlockSlice96 case3BlockChunk48

theorem case3BlockSlice100 : case3RangeCheck case3BlockOk 0 100 = true :=
  case3RangeCheck_join case3BlockOk 0 98 2 case3BlockSlice98 case3BlockChunk49

theorem case3BlockSlice102 : case3RangeCheck case3BlockOk 0 102 = true :=
  case3RangeCheck_join case3BlockOk 0 100 2 case3BlockSlice100 case3BlockChunk50

theorem case3BlockSlice104 : case3RangeCheck case3BlockOk 0 104 = true :=
  case3RangeCheck_join case3BlockOk 0 102 2 case3BlockSlice102 case3BlockChunk51

theorem case3BlockSlice106 : case3RangeCheck case3BlockOk 0 106 = true :=
  case3RangeCheck_join case3BlockOk 0 104 2 case3BlockSlice104 case3BlockChunk52

theorem case3BlockSlice108 : case3RangeCheck case3BlockOk 0 108 = true :=
  case3RangeCheck_join case3BlockOk 0 106 2 case3BlockSlice106 case3BlockChunk53

theorem case3BlockSlice110 : case3RangeCheck case3BlockOk 0 110 = true :=
  case3RangeCheck_join case3BlockOk 0 108 2 case3BlockSlice108 case3BlockChunk54

theorem case3BlockSlice112 : case3RangeCheck case3BlockOk 0 112 = true :=
  case3RangeCheck_join case3BlockOk 0 110 2 case3BlockSlice110 case3BlockChunk55

theorem case3BlockSlice114 : case3RangeCheck case3BlockOk 0 114 = true :=
  case3RangeCheck_join case3BlockOk 0 112 2 case3BlockSlice112 case3BlockChunk56

theorem case3BlockSlice116 : case3RangeCheck case3BlockOk 0 116 = true :=
  case3RangeCheck_join case3BlockOk 0 114 2 case3BlockSlice114 case3BlockChunk57

theorem case3BlockSlice118 : case3RangeCheck case3BlockOk 0 118 = true :=
  case3RangeCheck_join case3BlockOk 0 116 2 case3BlockSlice116 case3BlockChunk58

theorem case3BlockSlice120 : case3RangeCheck case3BlockOk 0 120 = true :=
  case3RangeCheck_join case3BlockOk 0 118 2 case3BlockSlice118 case3BlockChunk59

theorem case3BlockSlice122 : case3RangeCheck case3BlockOk 0 122 = true :=
  case3RangeCheck_join case3BlockOk 0 120 2 case3BlockSlice120 case3BlockChunk60

theorem case3BlockSlice124 : case3RangeCheck case3BlockOk 0 124 = true :=
  case3RangeCheck_join case3BlockOk 0 122 2 case3BlockSlice122 case3BlockChunk61

theorem case3BlockSlice126 : case3RangeCheck case3BlockOk 0 126 = true :=
  case3RangeCheck_join case3BlockOk 0 124 2 case3BlockSlice124 case3BlockChunk62

theorem case3BlockSlice128 : case3RangeCheck case3BlockOk 0 128 = true :=
  case3RangeCheck_join case3BlockOk 0 126 2 case3BlockSlice126 case3BlockChunk63

theorem case3BlockSlice130 : case3RangeCheck case3BlockOk 0 130 = true :=
  case3RangeCheck_join case3BlockOk 0 128 2 case3BlockSlice128 case3BlockChunk64

theorem case3BlocksAll : case3RangeCheck case3BlockOk 0 132 = true :=
  case3RangeCheck_join case3BlockOk 0 130 2 case3BlockSlice130 case3BlockChunk65

theorem case3BlockOk_of_lt {bi : ℕ} (hbi : bi < 132) : case3BlockOk bi = true :=
  List.all_eq_true.mp (by simpa [case3RangeCheck] using case3BlocksAll) bi
    (List.mem_range.mpr hbi)

theorem case3BlockParam_index (i r m : ℕ) (hi : i = 1 ∨ i = 3) (hr : r < 11) (hm : m < 6) :
    case3BlockParam (case3BlockIndex i r m) = (i, r, m) := by
  rcases hi with rfl | rfl
  · have hmul : r * 6 + m < 66 := by omega
    have hdiv : (r * 6 + m) / 6 = r := by
      rw [show r * 6 + m = 6 * r + m by omega, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hm]
      omega
    have hmod : (r * 6 + m) % 6 = m := by
      rw [show r * 6 + m = 6 * r + m by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
    simp [case3BlockIndex, case3BlockParam, hmul, hdiv, hmod]
  · have hnot : ¬ (66 + r * 6 + m < 66) := by omega
    have hsub : 66 + r * 6 + m - 66 = r * 6 + m := by omega
    have hdiv : (r * 6 + m) / 6 = r := by
      rw [show r * 6 + m = 6 * r + m by omega, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hm]
      omega
    have hmod : (r * 6 + m) % 6 = m := by
      rw [show r * 6 + m = 6 * r + m by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
    simp [case3BlockIndex, case3BlockParam, hnot, hsub, hdiv, hmod]

theorem case3BlockIndex_lt (i r m : ℕ) (hi : i = 1 ∨ i = 3) (hr : r < 11) (hm : m < 6) :
    case3BlockIndex i r m < 132 := by
  rcases hi with rfl | rfl <;> simp [case3BlockIndex] <;> omega

theorem case3BlockLookup_raw (i r m : ℕ) (hi : i = 1 ∨ i = 3) (hr : r < 11) (hm : m < 6) :
    case3LookupBlock case3BlockCache (case3BlockIndex i r m) = case3RawBlock i r m := by
  have h := case3BlockOk_of_lt (case3BlockIndex_lt i r m hi hr hm)
  unfold case3BlockOk at h
  rw [case3BlockParam_index i r m hi hr hm] at h
  exact of_decide_eq_true h

end Conjectures.Erdos.P931.FourThree
