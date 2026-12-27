module
public import Erdos931.FourThree.First.Source.FourThreeFirstSourceB0
public import Erdos931.FourThree.First.Source.FourThreeFirstSourceB1
public import Erdos931.FourThree.First.Source.FourThreeFirstSourceB2
public import Erdos931.FourThree.First.Source.FourThreeFirstSourceB3
public import Erdos931.FourThree.First.Source.FourThreeFirstSourceB4
public import Erdos931.FourThree.First.Source.FourThreeFirstSourceB5
public import Erdos931.FourThree.First.Source.FourThreeFirstSourceB6
public import Erdos931.FourThree.First.Source.FourThreeFirstSourceB7

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstPortBNodup8 : (firstBPartTail8.map Prod.fst).Nodup := by decide
#print axioms firstPortBNodup8

theorem firstPortBNodup7 : (firstBPartTail7.map Prod.fst).Nodup := by
  rw [firstBPartTail7, List.map_append]
  apply List.nodup_append.mpr
  refine ⟨?_, firstPortBNodup8, ?_⟩
  · simpa only [firstBKeyBatch, firstPortBatch7] using firstBKeyBatchNodup7
  · intro a ha b hb
    exact False.elim (List.not_mem_nil hb)
#print axioms firstPortBNodup7

theorem firstPortBNodup6 : (firstBPartTail6.map Prod.fst).Nodup := by
  rw [firstBPartTail6, List.map_append]
  apply List.nodup_append.mpr
  refine ⟨?_, firstPortBNodup7, ?_⟩
  · simpa only [firstBKeyBatch, firstPortBatch6] using firstBKeyBatchNodup6
  · intro a ha b hb
    rw [firstBPartTail7, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact firstPortBCross6_7 a ha b h
    exact False.elim (List.not_mem_nil hb)
#print axioms firstPortBNodup6

theorem firstPortBNodup5 : (firstBPartTail5.map Prod.fst).Nodup := by
  rw [firstBPartTail5, List.map_append]
  apply List.nodup_append.mpr
  refine ⟨?_, firstPortBNodup6, ?_⟩
  · simpa only [firstBKeyBatch, firstPortBatch5] using firstBKeyBatchNodup5
  · intro a ha b hb
    rw [firstBPartTail6, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact firstPortBCross5_6 a ha b h
    rw [firstBPartTail7, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact firstPortBCross5_7 a ha b h
    exact False.elim (List.not_mem_nil hb)
#print axioms firstPortBNodup5

theorem firstPortBNodup4 : (firstBPartTail4.map Prod.fst).Nodup := by
  rw [firstBPartTail4, List.map_append]
  apply List.nodup_append.mpr
  refine ⟨?_, firstPortBNodup5, ?_⟩
  · simpa only [firstBKeyBatch, firstPortBatch4] using firstBKeyBatchNodup4
  · intro a ha b hb
    rw [firstBPartTail5, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact firstPortBCross4_5 a ha b h
    rw [firstBPartTail6, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact firstPortBCross4_6 a ha b h
    rw [firstBPartTail7, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact firstPortBCross4_7 a ha b h
    exact False.elim (List.not_mem_nil hb)
#print axioms firstPortBNodup4

theorem firstPortBNodup3 : (firstBPartTail3.map Prod.fst).Nodup := by
  rw [firstBPartTail3, List.map_append]
  apply List.nodup_append.mpr
  refine ⟨?_, firstPortBNodup4, ?_⟩
  · simpa only [firstBKeyBatch, firstPortBatch3] using firstBKeyBatchNodup3
  · intro a ha b hb
    rw [firstBPartTail4, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact firstPortBCross3_4 a ha b h
    rw [firstBPartTail5, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact firstPortBCross3_5 a ha b h
    rw [firstBPartTail6, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact firstPortBCross3_6 a ha b h
    rw [firstBPartTail7, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact firstPortBCross3_7 a ha b h
    exact False.elim (List.not_mem_nil hb)
#print axioms firstPortBNodup3

theorem firstPortBNodup2 : (firstBPartTail2.map Prod.fst).Nodup := by
  rw [firstBPartTail2, List.map_append]
  apply List.nodup_append.mpr
  refine ⟨?_, firstPortBNodup3, ?_⟩
  · simpa only [firstBKeyBatch, firstPortBatch2] using firstBKeyBatchNodup2
  · intro a ha b hb
    rw [firstBPartTail3, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact firstPortBCross2_3 a ha b h
    rw [firstBPartTail4, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact firstPortBCross2_4 a ha b h
    rw [firstBPartTail5, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact firstPortBCross2_5 a ha b h
    rw [firstBPartTail6, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact firstPortBCross2_6 a ha b h
    rw [firstBPartTail7, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact firstPortBCross2_7 a ha b h
    exact False.elim (List.not_mem_nil hb)
#print axioms firstPortBNodup2

theorem firstPortBNodup1 : (firstBPartTail1.map Prod.fst).Nodup := by
  rw [firstBPartTail1, List.map_append]
  apply List.nodup_append.mpr
  refine ⟨?_, firstPortBNodup2, ?_⟩
  · simpa only [firstBKeyBatch, firstPortBatch1] using firstBKeyBatchNodup1
  · intro a ha b hb
    rw [firstBPartTail2, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact firstPortBCross1_2 a ha b h
    rw [firstBPartTail3, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact firstPortBCross1_3 a ha b h
    rw [firstBPartTail4, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact firstPortBCross1_4 a ha b h
    rw [firstBPartTail5, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact firstPortBCross1_5 a ha b h
    rw [firstBPartTail6, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact firstPortBCross1_6 a ha b h
    rw [firstBPartTail7, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact firstPortBCross1_7 a ha b h
    exact False.elim (List.not_mem_nil hb)
#print axioms firstPortBNodup1

theorem firstPortBNodup0 : (firstBPartTail0.map Prod.fst).Nodup := by
  rw [firstBPartTail0, List.map_append]
  apply List.nodup_append.mpr
  refine ⟨?_, firstPortBNodup1, ?_⟩
  · simpa only [firstBKeyBatch, firstPortBatch0] using firstBKeyBatchNodup0
  · intro a ha b hb
    rw [firstBPartTail1, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact firstPortBCross0_1 a ha b h
    rw [firstBPartTail2, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact firstPortBCross0_2 a ha b h
    rw [firstBPartTail3, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact firstPortBCross0_3 a ha b h
    rw [firstBPartTail4, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact firstPortBCross0_4 a ha b h
    rw [firstBPartTail5, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact firstPortBCross0_5 a ha b h
    rw [firstBPartTail6, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact firstPortBCross0_6 a ha b h
    rw [firstBPartTail7, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact firstPortBCross0_7 a ha b h
    exact False.elim (List.not_mem_nil hb)
#print axioms firstPortBNodup0

theorem firstBKeysNodup : (firstBTable.map Prod.fst).Nodup := firstPortBNodup0
#print axioms firstBKeysNodup

theorem firstPortBMem0 : firstBEntry0 ∈ firstBTable := List.mem_append_left _ firstPortBLocal0
#print axioms firstPortBMem0

theorem firstPortBLookup0 : firstLookupB firstBTable firstBEntry0.1 = firstBEntry0.2 := firstPortLookupMem firstBKeysNodup firstPortBMem0
#print axioms firstPortBLookup0

theorem firstPortBMem1 : firstBEntry1 ∈ firstBTable := List.mem_append_left _ firstPortBLocal1
#print axioms firstPortBMem1

theorem firstPortBLookup1 : firstLookupB firstBTable firstBEntry1.1 = firstBEntry1.2 := firstPortLookupMem firstBKeysNodup firstPortBMem1
#print axioms firstPortBLookup1

theorem firstPortBMem2 : firstBEntry2 ∈ firstBTable := List.mem_append_left _ firstPortBLocal2
#print axioms firstPortBMem2

theorem firstPortBLookup2 : firstLookupB firstBTable firstBEntry2.1 = firstBEntry2.2 := firstPortLookupMem firstBKeysNodup firstPortBMem2
#print axioms firstPortBLookup2

theorem firstPortBMem3 : firstBEntry3 ∈ firstBTable := List.mem_append_left _ firstPortBLocal3
#print axioms firstPortBMem3

theorem firstPortBLookup3 : firstLookupB firstBTable firstBEntry3.1 = firstBEntry3.2 := firstPortLookupMem firstBKeysNodup firstPortBMem3
#print axioms firstPortBLookup3

theorem firstPortBMem4 : firstBEntry4 ∈ firstBTable := List.mem_append_left _ firstPortBLocal4
#print axioms firstPortBMem4

theorem firstPortBLookup4 : firstLookupB firstBTable firstBEntry4.1 = firstBEntry4.2 := firstPortLookupMem firstBKeysNodup firstPortBMem4
#print axioms firstPortBLookup4

theorem firstPortBMem5 : firstBEntry5 ∈ firstBTable := List.mem_append_left _ firstPortBLocal5
#print axioms firstPortBMem5

theorem firstPortBLookup5 : firstLookupB firstBTable firstBEntry5.1 = firstBEntry5.2 := firstPortLookupMem firstBKeysNodup firstPortBMem5
#print axioms firstPortBLookup5

theorem firstPortBMem6 : firstBEntry6 ∈ firstBTable := List.mem_append_left _ firstPortBLocal6
#print axioms firstPortBMem6

theorem firstPortBLookup6 : firstLookupB firstBTable firstBEntry6.1 = firstBEntry6.2 := firstPortLookupMem firstBKeysNodup firstPortBMem6
#print axioms firstPortBLookup6

theorem firstPortBMem7 : firstBEntry7 ∈ firstBTable := List.mem_append_left _ firstPortBLocal7
#print axioms firstPortBMem7

theorem firstPortBLookup7 : firstLookupB firstBTable firstBEntry7.1 = firstBEntry7.2 := firstPortLookupMem firstBKeysNodup firstPortBMem7
#print axioms firstPortBLookup7

theorem firstPortBMem8 : firstBEntry8 ∈ firstBTable := List.mem_append_left _ firstPortBLocal8
#print axioms firstPortBMem8

theorem firstPortBLookup8 : firstLookupB firstBTable firstBEntry8.1 = firstBEntry8.2 := firstPortLookupMem firstBKeysNodup firstPortBMem8
#print axioms firstPortBLookup8

theorem firstPortBMem9 : firstBEntry9 ∈ firstBTable := List.mem_append_left _ firstPortBLocal9
#print axioms firstPortBMem9

theorem firstPortBLookup9 : firstLookupB firstBTable firstBEntry9.1 = firstBEntry9.2 := firstPortLookupMem firstBKeysNodup firstPortBMem9
#print axioms firstPortBLookup9

theorem firstPortBMem10 : firstBEntry10 ∈ firstBTable := List.mem_append_left _ firstPortBLocal10
#print axioms firstPortBMem10

theorem firstPortBLookup10 : firstLookupB firstBTable firstBEntry10.1 = firstBEntry10.2 := firstPortLookupMem firstBKeysNodup firstPortBMem10
#print axioms firstPortBLookup10

theorem firstPortBMem11 : firstBEntry11 ∈ firstBTable := List.mem_append_left _ firstPortBLocal11
#print axioms firstPortBMem11

theorem firstPortBLookup11 : firstLookupB firstBTable firstBEntry11.1 = firstBEntry11.2 := firstPortLookupMem firstBKeysNodup firstPortBMem11
#print axioms firstPortBLookup11

theorem firstPortBMem12 : firstBEntry12 ∈ firstBTable := List.mem_append_left _ firstPortBLocal12
#print axioms firstPortBMem12

theorem firstPortBLookup12 : firstLookupB firstBTable firstBEntry12.1 = firstBEntry12.2 := firstPortLookupMem firstBKeysNodup firstPortBMem12
#print axioms firstPortBLookup12

theorem firstPortBMem13 : firstBEntry13 ∈ firstBTable := List.mem_append_left _ firstPortBLocal13
#print axioms firstPortBMem13

theorem firstPortBLookup13 : firstLookupB firstBTable firstBEntry13.1 = firstBEntry13.2 := firstPortLookupMem firstBKeysNodup firstPortBMem13
#print axioms firstPortBLookup13

theorem firstPortBMem14 : firstBEntry14 ∈ firstBTable := List.mem_append_left _ firstPortBLocal14
#print axioms firstPortBMem14

theorem firstPortBLookup14 : firstLookupB firstBTable firstBEntry14.1 = firstBEntry14.2 := firstPortLookupMem firstBKeysNodup firstPortBMem14
#print axioms firstPortBLookup14

theorem firstPortBMem15 : firstBEntry15 ∈ firstBTable := List.mem_append_left _ firstPortBLocal15
#print axioms firstPortBMem15

theorem firstPortBLookup15 : firstLookupB firstBTable firstBEntry15.1 = firstBEntry15.2 := firstPortLookupMem firstBKeysNodup firstPortBMem15
#print axioms firstPortBLookup15

theorem firstPortBMem16 : firstBEntry16 ∈ firstBTable := List.mem_append_left _ firstPortBLocal16
#print axioms firstPortBMem16

theorem firstPortBLookup16 : firstLookupB firstBTable firstBEntry16.1 = firstBEntry16.2 := firstPortLookupMem firstBKeysNodup firstPortBMem16
#print axioms firstPortBLookup16

theorem firstPortBMem17 : firstBEntry17 ∈ firstBTable := List.mem_append_left _ firstPortBLocal17
#print axioms firstPortBMem17

theorem firstPortBLookup17 : firstLookupB firstBTable firstBEntry17.1 = firstBEntry17.2 := firstPortLookupMem firstBKeysNodup firstPortBMem17
#print axioms firstPortBLookup17

theorem firstPortBMem18 : firstBEntry18 ∈ firstBTable := List.mem_append_left _ firstPortBLocal18
#print axioms firstPortBMem18

theorem firstPortBLookup18 : firstLookupB firstBTable firstBEntry18.1 = firstBEntry18.2 := firstPortLookupMem firstBKeysNodup firstPortBMem18
#print axioms firstPortBLookup18

theorem firstPortBMem19 : firstBEntry19 ∈ firstBTable := List.mem_append_left _ firstPortBLocal19
#print axioms firstPortBMem19

theorem firstPortBLookup19 : firstLookupB firstBTable firstBEntry19.1 = firstBEntry19.2 := firstPortLookupMem firstBKeysNodup firstPortBMem19
#print axioms firstPortBLookup19

theorem firstPortBMem20 : firstBEntry20 ∈ firstBTable := List.mem_append_left _ firstPortBLocal20
#print axioms firstPortBMem20

theorem firstPortBLookup20 : firstLookupB firstBTable firstBEntry20.1 = firstBEntry20.2 := firstPortLookupMem firstBKeysNodup firstPortBMem20
#print axioms firstPortBLookup20

theorem firstPortBMem21 : firstBEntry21 ∈ firstBTable := List.mem_append_left _ firstPortBLocal21
#print axioms firstPortBMem21

theorem firstPortBLookup21 : firstLookupB firstBTable firstBEntry21.1 = firstBEntry21.2 := firstPortLookupMem firstBKeysNodup firstPortBMem21
#print axioms firstPortBLookup21

theorem firstPortBMem22 : firstBEntry22 ∈ firstBTable := List.mem_append_left _ firstPortBLocal22
#print axioms firstPortBMem22

theorem firstPortBLookup22 : firstLookupB firstBTable firstBEntry22.1 = firstBEntry22.2 := firstPortLookupMem firstBKeysNodup firstPortBMem22
#print axioms firstPortBLookup22

theorem firstPortBMem23 : firstBEntry23 ∈ firstBTable := List.mem_append_left _ firstPortBLocal23
#print axioms firstPortBMem23

theorem firstPortBLookup23 : firstLookupB firstBTable firstBEntry23.1 = firstBEntry23.2 := firstPortLookupMem firstBKeysNodup firstPortBMem23
#print axioms firstPortBLookup23

theorem firstPortBMem24 : firstBEntry24 ∈ firstBTable := List.mem_append_left _ firstPortBLocal24
#print axioms firstPortBMem24

theorem firstPortBLookup24 : firstLookupB firstBTable firstBEntry24.1 = firstBEntry24.2 := firstPortLookupMem firstBKeysNodup firstPortBMem24
#print axioms firstPortBLookup24

theorem firstPortBMem25 : firstBEntry25 ∈ firstBTable := List.mem_append_left _ firstPortBLocal25
#print axioms firstPortBMem25

theorem firstPortBLookup25 : firstLookupB firstBTable firstBEntry25.1 = firstBEntry25.2 := firstPortLookupMem firstBKeysNodup firstPortBMem25
#print axioms firstPortBLookup25

theorem firstPortBMem26 : firstBEntry26 ∈ firstBTable := List.mem_append_left _ firstPortBLocal26
#print axioms firstPortBMem26

theorem firstPortBLookup26 : firstLookupB firstBTable firstBEntry26.1 = firstBEntry26.2 := firstPortLookupMem firstBKeysNodup firstPortBMem26
#print axioms firstPortBLookup26

theorem firstPortBMem27 : firstBEntry27 ∈ firstBTable := List.mem_append_left _ firstPortBLocal27
#print axioms firstPortBMem27

theorem firstPortBLookup27 : firstLookupB firstBTable firstBEntry27.1 = firstBEntry27.2 := firstPortLookupMem firstBKeysNodup firstPortBMem27
#print axioms firstPortBLookup27

theorem firstPortBMem28 : firstBEntry28 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_left _ firstPortBLocal28)
#print axioms firstPortBMem28

theorem firstPortBLookup28 : firstLookupB firstBTable firstBEntry28.1 = firstBEntry28.2 := firstPortLookupMem firstBKeysNodup firstPortBMem28
#print axioms firstPortBLookup28

theorem firstPortBMem29 : firstBEntry29 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_left _ firstPortBLocal29)
#print axioms firstPortBMem29

theorem firstPortBLookup29 : firstLookupB firstBTable firstBEntry29.1 = firstBEntry29.2 := firstPortLookupMem firstBKeysNodup firstPortBMem29
#print axioms firstPortBLookup29

theorem firstPortBMem30 : firstBEntry30 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_left _ firstPortBLocal30)
#print axioms firstPortBMem30

theorem firstPortBLookup30 : firstLookupB firstBTable firstBEntry30.1 = firstBEntry30.2 := firstPortLookupMem firstBKeysNodup firstPortBMem30
#print axioms firstPortBLookup30

theorem firstPortBMem31 : firstBEntry31 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_left _ firstPortBLocal31)
#print axioms firstPortBMem31

theorem firstPortBLookup31 : firstLookupB firstBTable firstBEntry31.1 = firstBEntry31.2 := firstPortLookupMem firstBKeysNodup firstPortBMem31
#print axioms firstPortBLookup31

theorem firstPortBMem32 : firstBEntry32 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_left _ firstPortBLocal32)
#print axioms firstPortBMem32

theorem firstPortBLookup32 : firstLookupB firstBTable firstBEntry32.1 = firstBEntry32.2 := firstPortLookupMem firstBKeysNodup firstPortBMem32
#print axioms firstPortBLookup32

theorem firstPortBMem33 : firstBEntry33 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_left _ firstPortBLocal33)
#print axioms firstPortBMem33

theorem firstPortBLookup33 : firstLookupB firstBTable firstBEntry33.1 = firstBEntry33.2 := firstPortLookupMem firstBKeysNodup firstPortBMem33
#print axioms firstPortBLookup33

theorem firstPortBMem34 : firstBEntry34 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_left _ firstPortBLocal34)
#print axioms firstPortBMem34

theorem firstPortBLookup34 : firstLookupB firstBTable firstBEntry34.1 = firstBEntry34.2 := firstPortLookupMem firstBKeysNodup firstPortBMem34
#print axioms firstPortBLookup34

theorem firstPortBMem35 : firstBEntry35 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_left _ firstPortBLocal35)
#print axioms firstPortBMem35

theorem firstPortBLookup35 : firstLookupB firstBTable firstBEntry35.1 = firstBEntry35.2 := firstPortLookupMem firstBKeysNodup firstPortBMem35
#print axioms firstPortBLookup35

theorem firstPortBMem36 : firstBEntry36 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_left _ firstPortBLocal36)
#print axioms firstPortBMem36

theorem firstPortBLookup36 : firstLookupB firstBTable firstBEntry36.1 = firstBEntry36.2 := firstPortLookupMem firstBKeysNodup firstPortBMem36
#print axioms firstPortBLookup36

theorem firstPortBMem37 : firstBEntry37 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_left _ firstPortBLocal37)
#print axioms firstPortBMem37

theorem firstPortBLookup37 : firstLookupB firstBTable firstBEntry37.1 = firstBEntry37.2 := firstPortLookupMem firstBKeysNodup firstPortBMem37
#print axioms firstPortBLookup37

theorem firstPortBMem38 : firstBEntry38 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_left _ firstPortBLocal38)
#print axioms firstPortBMem38

theorem firstPortBLookup38 : firstLookupB firstBTable firstBEntry38.1 = firstBEntry38.2 := firstPortLookupMem firstBKeysNodup firstPortBMem38
#print axioms firstPortBLookup38

theorem firstPortBMem39 : firstBEntry39 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_left _ firstPortBLocal39)
#print axioms firstPortBMem39

theorem firstPortBLookup39 : firstLookupB firstBTable firstBEntry39.1 = firstBEntry39.2 := firstPortLookupMem firstBKeysNodup firstPortBMem39
#print axioms firstPortBLookup39

theorem firstPortBMem40 : firstBEntry40 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_left _ firstPortBLocal40)
#print axioms firstPortBMem40

theorem firstPortBLookup40 : firstLookupB firstBTable firstBEntry40.1 = firstBEntry40.2 := firstPortLookupMem firstBKeysNodup firstPortBMem40
#print axioms firstPortBLookup40

theorem firstPortBMem41 : firstBEntry41 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_left _ firstPortBLocal41)
#print axioms firstPortBMem41

theorem firstPortBLookup41 : firstLookupB firstBTable firstBEntry41.1 = firstBEntry41.2 := firstPortLookupMem firstBKeysNodup firstPortBMem41
#print axioms firstPortBLookup41

theorem firstPortBMem42 : firstBEntry42 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_left _ firstPortBLocal42)
#print axioms firstPortBMem42

theorem firstPortBLookup42 : firstLookupB firstBTable firstBEntry42.1 = firstBEntry42.2 := firstPortLookupMem firstBKeysNodup firstPortBMem42
#print axioms firstPortBLookup42

theorem firstPortBMem43 : firstBEntry43 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_left _ firstPortBLocal43)
#print axioms firstPortBMem43

theorem firstPortBLookup43 : firstLookupB firstBTable firstBEntry43.1 = firstBEntry43.2 := firstPortLookupMem firstBKeysNodup firstPortBMem43
#print axioms firstPortBLookup43

theorem firstPortBMem44 : firstBEntry44 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_left _ firstPortBLocal44)
#print axioms firstPortBMem44

theorem firstPortBLookup44 : firstLookupB firstBTable firstBEntry44.1 = firstBEntry44.2 := firstPortLookupMem firstBKeysNodup firstPortBMem44
#print axioms firstPortBLookup44

theorem firstPortBMem45 : firstBEntry45 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_left _ firstPortBLocal45)
#print axioms firstPortBMem45

theorem firstPortBLookup45 : firstLookupB firstBTable firstBEntry45.1 = firstBEntry45.2 := firstPortLookupMem firstBKeysNodup firstPortBMem45
#print axioms firstPortBLookup45

theorem firstPortBMem46 : firstBEntry46 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_left _ firstPortBLocal46)
#print axioms firstPortBMem46

theorem firstPortBLookup46 : firstLookupB firstBTable firstBEntry46.1 = firstBEntry46.2 := firstPortLookupMem firstBKeysNodup firstPortBMem46
#print axioms firstPortBLookup46

theorem firstPortBMem47 : firstBEntry47 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_left _ firstPortBLocal47)
#print axioms firstPortBMem47

theorem firstPortBLookup47 : firstLookupB firstBTable firstBEntry47.1 = firstBEntry47.2 := firstPortLookupMem firstBKeysNodup firstPortBMem47
#print axioms firstPortBLookup47

theorem firstPortBMem48 : firstBEntry48 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_left _ firstPortBLocal48)
#print axioms firstPortBMem48

theorem firstPortBLookup48 : firstLookupB firstBTable firstBEntry48.1 = firstBEntry48.2 := firstPortLookupMem firstBKeysNodup firstPortBMem48
#print axioms firstPortBLookup48

theorem firstPortBMem49 : firstBEntry49 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_left _ firstPortBLocal49)
#print axioms firstPortBMem49

theorem firstPortBLookup49 : firstLookupB firstBTable firstBEntry49.1 = firstBEntry49.2 := firstPortLookupMem firstBKeysNodup firstPortBMem49
#print axioms firstPortBLookup49

theorem firstPortBMem50 : firstBEntry50 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_left _ firstPortBLocal50)
#print axioms firstPortBMem50

theorem firstPortBLookup50 : firstLookupB firstBTable firstBEntry50.1 = firstBEntry50.2 := firstPortLookupMem firstBKeysNodup firstPortBMem50
#print axioms firstPortBLookup50

theorem firstPortBMem51 : firstBEntry51 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_left _ firstPortBLocal51)
#print axioms firstPortBMem51

theorem firstPortBLookup51 : firstLookupB firstBTable firstBEntry51.1 = firstBEntry51.2 := firstPortLookupMem firstBKeysNodup firstPortBMem51
#print axioms firstPortBLookup51

theorem firstPortBMem52 : firstBEntry52 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_left _ firstPortBLocal52)
#print axioms firstPortBMem52

theorem firstPortBLookup52 : firstLookupB firstBTable firstBEntry52.1 = firstBEntry52.2 := firstPortLookupMem firstBKeysNodup firstPortBMem52
#print axioms firstPortBLookup52

theorem firstPortBMem53 : firstBEntry53 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_left _ firstPortBLocal53)
#print axioms firstPortBMem53

theorem firstPortBLookup53 : firstLookupB firstBTable firstBEntry53.1 = firstBEntry53.2 := firstPortLookupMem firstBKeysNodup firstPortBMem53
#print axioms firstPortBLookup53

theorem firstPortBMem54 : firstBEntry54 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_left _ firstPortBLocal54)
#print axioms firstPortBMem54

theorem firstPortBLookup54 : firstLookupB firstBTable firstBEntry54.1 = firstBEntry54.2 := firstPortLookupMem firstBKeysNodup firstPortBMem54
#print axioms firstPortBLookup54

theorem firstPortBMem55 : firstBEntry55 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_left _ firstPortBLocal55)
#print axioms firstPortBMem55

theorem firstPortBLookup55 : firstLookupB firstBTable firstBEntry55.1 = firstBEntry55.2 := firstPortLookupMem firstBKeysNodup firstPortBMem55
#print axioms firstPortBLookup55

theorem firstPortBMem56 : firstBEntry56 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_left _ firstPortBLocal56))
#print axioms firstPortBMem56

theorem firstPortBLookup56 : firstLookupB firstBTable firstBEntry56.1 = firstBEntry56.2 := firstPortLookupMem firstBKeysNodup firstPortBMem56
#print axioms firstPortBLookup56

theorem firstPortBMem57 : firstBEntry57 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_left _ firstPortBLocal57))
#print axioms firstPortBMem57

theorem firstPortBLookup57 : firstLookupB firstBTable firstBEntry57.1 = firstBEntry57.2 := firstPortLookupMem firstBKeysNodup firstPortBMem57
#print axioms firstPortBLookup57

theorem firstPortBMem58 : firstBEntry58 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_left _ firstPortBLocal58))
#print axioms firstPortBMem58

theorem firstPortBLookup58 : firstLookupB firstBTable firstBEntry58.1 = firstBEntry58.2 := firstPortLookupMem firstBKeysNodup firstPortBMem58
#print axioms firstPortBLookup58

theorem firstPortBMem59 : firstBEntry59 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_left _ firstPortBLocal59))
#print axioms firstPortBMem59

theorem firstPortBLookup59 : firstLookupB firstBTable firstBEntry59.1 = firstBEntry59.2 := firstPortLookupMem firstBKeysNodup firstPortBMem59
#print axioms firstPortBLookup59

theorem firstPortBMem60 : firstBEntry60 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_left _ firstPortBLocal60))
#print axioms firstPortBMem60

theorem firstPortBLookup60 : firstLookupB firstBTable firstBEntry60.1 = firstBEntry60.2 := firstPortLookupMem firstBKeysNodup firstPortBMem60
#print axioms firstPortBLookup60

theorem firstPortBMem61 : firstBEntry61 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_left _ firstPortBLocal61))
#print axioms firstPortBMem61

theorem firstPortBLookup61 : firstLookupB firstBTable firstBEntry61.1 = firstBEntry61.2 := firstPortLookupMem firstBKeysNodup firstPortBMem61
#print axioms firstPortBLookup61

theorem firstPortBMem62 : firstBEntry62 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_left _ firstPortBLocal62))
#print axioms firstPortBMem62

theorem firstPortBLookup62 : firstLookupB firstBTable firstBEntry62.1 = firstBEntry62.2 := firstPortLookupMem firstBKeysNodup firstPortBMem62
#print axioms firstPortBLookup62

theorem firstPortBMem63 : firstBEntry63 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_left _ firstPortBLocal63))
#print axioms firstPortBMem63

theorem firstPortBLookup63 : firstLookupB firstBTable firstBEntry63.1 = firstBEntry63.2 := firstPortLookupMem firstBKeysNodup firstPortBMem63
#print axioms firstPortBLookup63

theorem firstPortBMem64 : firstBEntry64 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_left _ firstPortBLocal64))
#print axioms firstPortBMem64

theorem firstPortBLookup64 : firstLookupB firstBTable firstBEntry64.1 = firstBEntry64.2 := firstPortLookupMem firstBKeysNodup firstPortBMem64
#print axioms firstPortBLookup64

theorem firstPortBMem65 : firstBEntry65 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_left _ firstPortBLocal65))
#print axioms firstPortBMem65

theorem firstPortBLookup65 : firstLookupB firstBTable firstBEntry65.1 = firstBEntry65.2 := firstPortLookupMem firstBKeysNodup firstPortBMem65
#print axioms firstPortBLookup65

theorem firstPortBMem66 : firstBEntry66 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_left _ firstPortBLocal66))
#print axioms firstPortBMem66

theorem firstPortBLookup66 : firstLookupB firstBTable firstBEntry66.1 = firstBEntry66.2 := firstPortLookupMem firstBKeysNodup firstPortBMem66
#print axioms firstPortBLookup66

theorem firstPortBMem67 : firstBEntry67 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_left _ firstPortBLocal67))
#print axioms firstPortBMem67

theorem firstPortBLookup67 : firstLookupB firstBTable firstBEntry67.1 = firstBEntry67.2 := firstPortLookupMem firstBKeysNodup firstPortBMem67
#print axioms firstPortBLookup67

theorem firstPortBMem68 : firstBEntry68 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_left _ firstPortBLocal68))
#print axioms firstPortBMem68

theorem firstPortBLookup68 : firstLookupB firstBTable firstBEntry68.1 = firstBEntry68.2 := firstPortLookupMem firstBKeysNodup firstPortBMem68
#print axioms firstPortBLookup68

theorem firstPortBMem69 : firstBEntry69 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_left _ firstPortBLocal69))
#print axioms firstPortBMem69

theorem firstPortBLookup69 : firstLookupB firstBTable firstBEntry69.1 = firstBEntry69.2 := firstPortLookupMem firstBKeysNodup firstPortBMem69
#print axioms firstPortBLookup69

theorem firstPortBMem70 : firstBEntry70 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_left _ firstPortBLocal70))
#print axioms firstPortBMem70

theorem firstPortBLookup70 : firstLookupB firstBTable firstBEntry70.1 = firstBEntry70.2 := firstPortLookupMem firstBKeysNodup firstPortBMem70
#print axioms firstPortBLookup70

theorem firstPortBMem71 : firstBEntry71 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_left _ firstPortBLocal71))
#print axioms firstPortBMem71

theorem firstPortBLookup71 : firstLookupB firstBTable firstBEntry71.1 = firstBEntry71.2 := firstPortLookupMem firstBKeysNodup firstPortBMem71
#print axioms firstPortBLookup71

theorem firstPortBMem72 : firstBEntry72 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_left _ firstPortBLocal72))
#print axioms firstPortBMem72

theorem firstPortBLookup72 : firstLookupB firstBTable firstBEntry72.1 = firstBEntry72.2 := firstPortLookupMem firstBKeysNodup firstPortBMem72
#print axioms firstPortBLookup72

theorem firstPortBMem73 : firstBEntry73 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_left _ firstPortBLocal73))
#print axioms firstPortBMem73

theorem firstPortBLookup73 : firstLookupB firstBTable firstBEntry73.1 = firstBEntry73.2 := firstPortLookupMem firstBKeysNodup firstPortBMem73
#print axioms firstPortBLookup73

theorem firstPortBMem74 : firstBEntry74 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_left _ firstPortBLocal74))
#print axioms firstPortBMem74

theorem firstPortBLookup74 : firstLookupB firstBTable firstBEntry74.1 = firstBEntry74.2 := firstPortLookupMem firstBKeysNodup firstPortBMem74
#print axioms firstPortBLookup74

theorem firstPortBMem75 : firstBEntry75 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_left _ firstPortBLocal75))
#print axioms firstPortBMem75

theorem firstPortBLookup75 : firstLookupB firstBTable firstBEntry75.1 = firstBEntry75.2 := firstPortLookupMem firstBKeysNodup firstPortBMem75
#print axioms firstPortBLookup75

theorem firstPortBMem76 : firstBEntry76 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_left _ firstPortBLocal76))
#print axioms firstPortBMem76

theorem firstPortBLookup76 : firstLookupB firstBTable firstBEntry76.1 = firstBEntry76.2 := firstPortLookupMem firstBKeysNodup firstPortBMem76
#print axioms firstPortBLookup76

theorem firstPortBMem77 : firstBEntry77 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_left _ firstPortBLocal77))
#print axioms firstPortBMem77

theorem firstPortBLookup77 : firstLookupB firstBTable firstBEntry77.1 = firstBEntry77.2 := firstPortLookupMem firstBKeysNodup firstPortBMem77
#print axioms firstPortBLookup77

theorem firstPortBMem78 : firstBEntry78 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_left _ firstPortBLocal78))
#print axioms firstPortBMem78

theorem firstPortBLookup78 : firstLookupB firstBTable firstBEntry78.1 = firstBEntry78.2 := firstPortLookupMem firstBKeysNodup firstPortBMem78
#print axioms firstPortBLookup78

theorem firstPortBMem79 : firstBEntry79 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_left _ firstPortBLocal79))
#print axioms firstPortBMem79

theorem firstPortBLookup79 : firstLookupB firstBTable firstBEntry79.1 = firstBEntry79.2 := firstPortLookupMem firstBKeysNodup firstPortBMem79
#print axioms firstPortBLookup79

theorem firstPortBMem80 : firstBEntry80 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_left _ firstPortBLocal80))
#print axioms firstPortBMem80

theorem firstPortBLookup80 : firstLookupB firstBTable firstBEntry80.1 = firstBEntry80.2 := firstPortLookupMem firstBKeysNodup firstPortBMem80
#print axioms firstPortBLookup80

theorem firstPortBMem81 : firstBEntry81 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_left _ firstPortBLocal81))
#print axioms firstPortBMem81

theorem firstPortBLookup81 : firstLookupB firstBTable firstBEntry81.1 = firstBEntry81.2 := firstPortLookupMem firstBKeysNodup firstPortBMem81
#print axioms firstPortBLookup81

theorem firstPortBMem82 : firstBEntry82 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_left _ firstPortBLocal82))
#print axioms firstPortBMem82

theorem firstPortBLookup82 : firstLookupB firstBTable firstBEntry82.1 = firstBEntry82.2 := firstPortLookupMem firstBKeysNodup firstPortBMem82
#print axioms firstPortBLookup82

theorem firstPortBMem83 : firstBEntry83 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_left _ firstPortBLocal83))
#print axioms firstPortBMem83

theorem firstPortBLookup83 : firstLookupB firstBTable firstBEntry83.1 = firstBEntry83.2 := firstPortLookupMem firstBKeysNodup firstPortBMem83
#print axioms firstPortBLookup83

theorem firstPortBMem84 : firstBEntry84 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_left _ firstPortBLocal84)))
#print axioms firstPortBMem84

theorem firstPortBLookup84 : firstLookupB firstBTable firstBEntry84.1 = firstBEntry84.2 := firstPortLookupMem firstBKeysNodup firstPortBMem84
#print axioms firstPortBLookup84

theorem firstPortBMem85 : firstBEntry85 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_left _ firstPortBLocal85)))
#print axioms firstPortBMem85

theorem firstPortBLookup85 : firstLookupB firstBTable firstBEntry85.1 = firstBEntry85.2 := firstPortLookupMem firstBKeysNodup firstPortBMem85
#print axioms firstPortBLookup85

theorem firstPortBMem86 : firstBEntry86 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_left _ firstPortBLocal86)))
#print axioms firstPortBMem86

theorem firstPortBLookup86 : firstLookupB firstBTable firstBEntry86.1 = firstBEntry86.2 := firstPortLookupMem firstBKeysNodup firstPortBMem86
#print axioms firstPortBLookup86

theorem firstPortBMem87 : firstBEntry87 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_left _ firstPortBLocal87)))
#print axioms firstPortBMem87

theorem firstPortBLookup87 : firstLookupB firstBTable firstBEntry87.1 = firstBEntry87.2 := firstPortLookupMem firstBKeysNodup firstPortBMem87
#print axioms firstPortBLookup87

theorem firstPortBMem88 : firstBEntry88 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_left _ firstPortBLocal88)))
#print axioms firstPortBMem88

theorem firstPortBLookup88 : firstLookupB firstBTable firstBEntry88.1 = firstBEntry88.2 := firstPortLookupMem firstBKeysNodup firstPortBMem88
#print axioms firstPortBLookup88

theorem firstPortBMem89 : firstBEntry89 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_left _ firstPortBLocal89)))
#print axioms firstPortBMem89

theorem firstPortBLookup89 : firstLookupB firstBTable firstBEntry89.1 = firstBEntry89.2 := firstPortLookupMem firstBKeysNodup firstPortBMem89
#print axioms firstPortBLookup89

theorem firstPortBMem90 : firstBEntry90 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_left _ firstPortBLocal90)))
#print axioms firstPortBMem90

theorem firstPortBLookup90 : firstLookupB firstBTable firstBEntry90.1 = firstBEntry90.2 := firstPortLookupMem firstBKeysNodup firstPortBMem90
#print axioms firstPortBLookup90

theorem firstPortBMem91 : firstBEntry91 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_left _ firstPortBLocal91)))
#print axioms firstPortBMem91

theorem firstPortBLookup91 : firstLookupB firstBTable firstBEntry91.1 = firstBEntry91.2 := firstPortLookupMem firstBKeysNodup firstPortBMem91
#print axioms firstPortBLookup91

theorem firstPortBMem92 : firstBEntry92 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_left _ firstPortBLocal92)))
#print axioms firstPortBMem92

theorem firstPortBLookup92 : firstLookupB firstBTable firstBEntry92.1 = firstBEntry92.2 := firstPortLookupMem firstBKeysNodup firstPortBMem92
#print axioms firstPortBLookup92

theorem firstPortBMem93 : firstBEntry93 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_left _ firstPortBLocal93)))
#print axioms firstPortBMem93

theorem firstPortBLookup93 : firstLookupB firstBTable firstBEntry93.1 = firstBEntry93.2 := firstPortLookupMem firstBKeysNodup firstPortBMem93
#print axioms firstPortBLookup93

theorem firstPortBMem94 : firstBEntry94 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_left _ firstPortBLocal94)))
#print axioms firstPortBMem94

theorem firstPortBLookup94 : firstLookupB firstBTable firstBEntry94.1 = firstBEntry94.2 := firstPortLookupMem firstBKeysNodup firstPortBMem94
#print axioms firstPortBLookup94

theorem firstPortBMem95 : firstBEntry95 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_left _ firstPortBLocal95)))
#print axioms firstPortBMem95

theorem firstPortBLookup95 : firstLookupB firstBTable firstBEntry95.1 = firstBEntry95.2 := firstPortLookupMem firstBKeysNodup firstPortBMem95
#print axioms firstPortBLookup95

theorem firstPortBMem96 : firstBEntry96 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_left _ firstPortBLocal96)))
#print axioms firstPortBMem96

theorem firstPortBLookup96 : firstLookupB firstBTable firstBEntry96.1 = firstBEntry96.2 := firstPortLookupMem firstBKeysNodup firstPortBMem96
#print axioms firstPortBLookup96

theorem firstPortBMem97 : firstBEntry97 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_left _ firstPortBLocal97)))
#print axioms firstPortBMem97

theorem firstPortBLookup97 : firstLookupB firstBTable firstBEntry97.1 = firstBEntry97.2 := firstPortLookupMem firstBKeysNodup firstPortBMem97
#print axioms firstPortBLookup97

theorem firstPortBMem98 : firstBEntry98 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_left _ firstPortBLocal98)))
#print axioms firstPortBMem98

theorem firstPortBLookup98 : firstLookupB firstBTable firstBEntry98.1 = firstBEntry98.2 := firstPortLookupMem firstBKeysNodup firstPortBMem98
#print axioms firstPortBLookup98

theorem firstPortBMem99 : firstBEntry99 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_left _ firstPortBLocal99)))
#print axioms firstPortBMem99

theorem firstPortBLookup99 : firstLookupB firstBTable firstBEntry99.1 = firstBEntry99.2 := firstPortLookupMem firstBKeysNodup firstPortBMem99
#print axioms firstPortBLookup99

theorem firstPortBMem100 : firstBEntry100 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_left _ firstPortBLocal100)))
#print axioms firstPortBMem100

theorem firstPortBLookup100 : firstLookupB firstBTable firstBEntry100.1 = firstBEntry100.2 := firstPortLookupMem firstBKeysNodup firstPortBMem100
#print axioms firstPortBLookup100

theorem firstPortBMem101 : firstBEntry101 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_left _ firstPortBLocal101)))
#print axioms firstPortBMem101

theorem firstPortBLookup101 : firstLookupB firstBTable firstBEntry101.1 = firstBEntry101.2 := firstPortLookupMem firstBKeysNodup firstPortBMem101
#print axioms firstPortBLookup101

theorem firstPortBMem102 : firstBEntry102 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_left _ firstPortBLocal102)))
#print axioms firstPortBMem102

theorem firstPortBLookup102 : firstLookupB firstBTable firstBEntry102.1 = firstBEntry102.2 := firstPortLookupMem firstBKeysNodup firstPortBMem102
#print axioms firstPortBLookup102

theorem firstPortBMem103 : firstBEntry103 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_left _ firstPortBLocal103)))
#print axioms firstPortBMem103

theorem firstPortBLookup103 : firstLookupB firstBTable firstBEntry103.1 = firstBEntry103.2 := firstPortLookupMem firstBKeysNodup firstPortBMem103
#print axioms firstPortBLookup103

theorem firstPortBMem104 : firstBEntry104 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_left _ firstPortBLocal104)))
#print axioms firstPortBMem104

theorem firstPortBLookup104 : firstLookupB firstBTable firstBEntry104.1 = firstBEntry104.2 := firstPortLookupMem firstBKeysNodup firstPortBMem104
#print axioms firstPortBLookup104

theorem firstPortBMem105 : firstBEntry105 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_left _ firstPortBLocal105)))
#print axioms firstPortBMem105

theorem firstPortBLookup105 : firstLookupB firstBTable firstBEntry105.1 = firstBEntry105.2 := firstPortLookupMem firstBKeysNodup firstPortBMem105
#print axioms firstPortBLookup105

theorem firstPortBMem106 : firstBEntry106 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_left _ firstPortBLocal106)))
#print axioms firstPortBMem106

theorem firstPortBLookup106 : firstLookupB firstBTable firstBEntry106.1 = firstBEntry106.2 := firstPortLookupMem firstBKeysNodup firstPortBMem106
#print axioms firstPortBLookup106

theorem firstPortBMem107 : firstBEntry107 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_left _ firstPortBLocal107)))
#print axioms firstPortBMem107

theorem firstPortBLookup107 : firstLookupB firstBTable firstBEntry107.1 = firstBEntry107.2 := firstPortLookupMem firstBKeysNodup firstPortBMem107
#print axioms firstPortBLookup107

theorem firstPortBMem108 : firstBEntry108 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_left _ firstPortBLocal108)))
#print axioms firstPortBMem108

theorem firstPortBLookup108 : firstLookupB firstBTable firstBEntry108.1 = firstBEntry108.2 := firstPortLookupMem firstBKeysNodup firstPortBMem108
#print axioms firstPortBLookup108

theorem firstPortBMem109 : firstBEntry109 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_left _ firstPortBLocal109)))
#print axioms firstPortBMem109

theorem firstPortBLookup109 : firstLookupB firstBTable firstBEntry109.1 = firstBEntry109.2 := firstPortLookupMem firstBKeysNodup firstPortBMem109
#print axioms firstPortBLookup109

theorem firstPortBMem110 : firstBEntry110 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_left _ firstPortBLocal110)))
#print axioms firstPortBMem110

theorem firstPortBLookup110 : firstLookupB firstBTable firstBEntry110.1 = firstBEntry110.2 := firstPortLookupMem firstBKeysNodup firstPortBMem110
#print axioms firstPortBLookup110

theorem firstPortBMem111 : firstBEntry111 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_left _ firstPortBLocal111)))
#print axioms firstPortBMem111

theorem firstPortBLookup111 : firstLookupB firstBTable firstBEntry111.1 = firstBEntry111.2 := firstPortLookupMem firstBKeysNodup firstPortBMem111
#print axioms firstPortBLookup111

theorem firstPortBMem112 : firstBEntry112 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_left _ firstPortBLocal112))))
#print axioms firstPortBMem112

theorem firstPortBLookup112 : firstLookupB firstBTable firstBEntry112.1 = firstBEntry112.2 := firstPortLookupMem firstBKeysNodup firstPortBMem112
#print axioms firstPortBLookup112

theorem firstPortBMem113 : firstBEntry113 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_left _ firstPortBLocal113))))
#print axioms firstPortBMem113

theorem firstPortBLookup113 : firstLookupB firstBTable firstBEntry113.1 = firstBEntry113.2 := firstPortLookupMem firstBKeysNodup firstPortBMem113
#print axioms firstPortBLookup113

theorem firstPortBMem114 : firstBEntry114 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_left _ firstPortBLocal114))))
#print axioms firstPortBMem114

theorem firstPortBLookup114 : firstLookupB firstBTable firstBEntry114.1 = firstBEntry114.2 := firstPortLookupMem firstBKeysNodup firstPortBMem114
#print axioms firstPortBLookup114

theorem firstPortBMem115 : firstBEntry115 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_left _ firstPortBLocal115))))
#print axioms firstPortBMem115

theorem firstPortBLookup115 : firstLookupB firstBTable firstBEntry115.1 = firstBEntry115.2 := firstPortLookupMem firstBKeysNodup firstPortBMem115
#print axioms firstPortBLookup115

theorem firstPortBMem116 : firstBEntry116 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_left _ firstPortBLocal116))))
#print axioms firstPortBMem116

theorem firstPortBLookup116 : firstLookupB firstBTable firstBEntry116.1 = firstBEntry116.2 := firstPortLookupMem firstBKeysNodup firstPortBMem116
#print axioms firstPortBLookup116

theorem firstPortBMem117 : firstBEntry117 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_left _ firstPortBLocal117))))
#print axioms firstPortBMem117

theorem firstPortBLookup117 : firstLookupB firstBTable firstBEntry117.1 = firstBEntry117.2 := firstPortLookupMem firstBKeysNodup firstPortBMem117
#print axioms firstPortBLookup117

theorem firstPortBMem118 : firstBEntry118 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_left _ firstPortBLocal118))))
#print axioms firstPortBMem118

theorem firstPortBLookup118 : firstLookupB firstBTable firstBEntry118.1 = firstBEntry118.2 := firstPortLookupMem firstBKeysNodup firstPortBMem118
#print axioms firstPortBLookup118

theorem firstPortBMem119 : firstBEntry119 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_left _ firstPortBLocal119))))
#print axioms firstPortBMem119

theorem firstPortBLookup119 : firstLookupB firstBTable firstBEntry119.1 = firstBEntry119.2 := firstPortLookupMem firstBKeysNodup firstPortBMem119
#print axioms firstPortBLookup119

theorem firstPortBMem120 : firstBEntry120 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_left _ firstPortBLocal120))))
#print axioms firstPortBMem120

theorem firstPortBLookup120 : firstLookupB firstBTable firstBEntry120.1 = firstBEntry120.2 := firstPortLookupMem firstBKeysNodup firstPortBMem120
#print axioms firstPortBLookup120

theorem firstPortBMem121 : firstBEntry121 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_left _ firstPortBLocal121))))
#print axioms firstPortBMem121

theorem firstPortBLookup121 : firstLookupB firstBTable firstBEntry121.1 = firstBEntry121.2 := firstPortLookupMem firstBKeysNodup firstPortBMem121
#print axioms firstPortBLookup121

theorem firstPortBMem122 : firstBEntry122 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_left _ firstPortBLocal122))))
#print axioms firstPortBMem122

theorem firstPortBLookup122 : firstLookupB firstBTable firstBEntry122.1 = firstBEntry122.2 := firstPortLookupMem firstBKeysNodup firstPortBMem122
#print axioms firstPortBLookup122

theorem firstPortBMem123 : firstBEntry123 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_left _ firstPortBLocal123))))
#print axioms firstPortBMem123

theorem firstPortBLookup123 : firstLookupB firstBTable firstBEntry123.1 = firstBEntry123.2 := firstPortLookupMem firstBKeysNodup firstPortBMem123
#print axioms firstPortBLookup123

theorem firstPortBMem124 : firstBEntry124 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_left _ firstPortBLocal124))))
#print axioms firstPortBMem124

theorem firstPortBLookup124 : firstLookupB firstBTable firstBEntry124.1 = firstBEntry124.2 := firstPortLookupMem firstBKeysNodup firstPortBMem124
#print axioms firstPortBLookup124

theorem firstPortBMem125 : firstBEntry125 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_left _ firstPortBLocal125))))
#print axioms firstPortBMem125

theorem firstPortBLookup125 : firstLookupB firstBTable firstBEntry125.1 = firstBEntry125.2 := firstPortLookupMem firstBKeysNodup firstPortBMem125
#print axioms firstPortBLookup125

theorem firstPortBMem126 : firstBEntry126 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_left _ firstPortBLocal126))))
#print axioms firstPortBMem126

theorem firstPortBLookup126 : firstLookupB firstBTable firstBEntry126.1 = firstBEntry126.2 := firstPortLookupMem firstBKeysNodup firstPortBMem126
#print axioms firstPortBLookup126

theorem firstPortBMem127 : firstBEntry127 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_left _ firstPortBLocal127))))
#print axioms firstPortBMem127

theorem firstPortBLookup127 : firstLookupB firstBTable firstBEntry127.1 = firstBEntry127.2 := firstPortLookupMem firstBKeysNodup firstPortBMem127
#print axioms firstPortBLookup127

theorem firstPortBMem128 : firstBEntry128 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_left _ firstPortBLocal128))))
#print axioms firstPortBMem128

theorem firstPortBLookup128 : firstLookupB firstBTable firstBEntry128.1 = firstBEntry128.2 := firstPortLookupMem firstBKeysNodup firstPortBMem128
#print axioms firstPortBLookup128

theorem firstPortBMem129 : firstBEntry129 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_left _ firstPortBLocal129))))
#print axioms firstPortBMem129

theorem firstPortBLookup129 : firstLookupB firstBTable firstBEntry129.1 = firstBEntry129.2 := firstPortLookupMem firstBKeysNodup firstPortBMem129
#print axioms firstPortBLookup129

theorem firstPortBMem130 : firstBEntry130 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_left _ firstPortBLocal130))))
#print axioms firstPortBMem130

theorem firstPortBLookup130 : firstLookupB firstBTable firstBEntry130.1 = firstBEntry130.2 := firstPortLookupMem firstBKeysNodup firstPortBMem130
#print axioms firstPortBLookup130

theorem firstPortBMem131 : firstBEntry131 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_left _ firstPortBLocal131))))
#print axioms firstPortBMem131

theorem firstPortBLookup131 : firstLookupB firstBTable firstBEntry131.1 = firstBEntry131.2 := firstPortLookupMem firstBKeysNodup firstPortBMem131
#print axioms firstPortBLookup131

theorem firstPortBMem132 : firstBEntry132 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_left _ firstPortBLocal132))))
#print axioms firstPortBMem132

theorem firstPortBLookup132 : firstLookupB firstBTable firstBEntry132.1 = firstBEntry132.2 := firstPortLookupMem firstBKeysNodup firstPortBMem132
#print axioms firstPortBLookup132

theorem firstPortBMem133 : firstBEntry133 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_left _ firstPortBLocal133))))
#print axioms firstPortBMem133

theorem firstPortBLookup133 : firstLookupB firstBTable firstBEntry133.1 = firstBEntry133.2 := firstPortLookupMem firstBKeysNodup firstPortBMem133
#print axioms firstPortBLookup133

theorem firstPortBMem134 : firstBEntry134 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_left _ firstPortBLocal134))))
#print axioms firstPortBMem134

theorem firstPortBLookup134 : firstLookupB firstBTable firstBEntry134.1 = firstBEntry134.2 := firstPortLookupMem firstBKeysNodup firstPortBMem134
#print axioms firstPortBLookup134

theorem firstPortBMem135 : firstBEntry135 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_left _ firstPortBLocal135))))
#print axioms firstPortBMem135

theorem firstPortBLookup135 : firstLookupB firstBTable firstBEntry135.1 = firstBEntry135.2 := firstPortLookupMem firstBKeysNodup firstPortBMem135
#print axioms firstPortBLookup135

theorem firstPortBMem136 : firstBEntry136 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_left _ firstPortBLocal136))))
#print axioms firstPortBMem136

theorem firstPortBLookup136 : firstLookupB firstBTable firstBEntry136.1 = firstBEntry136.2 := firstPortLookupMem firstBKeysNodup firstPortBMem136
#print axioms firstPortBLookup136

theorem firstPortBMem137 : firstBEntry137 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_left _ firstPortBLocal137))))
#print axioms firstPortBMem137

theorem firstPortBLookup137 : firstLookupB firstBTable firstBEntry137.1 = firstBEntry137.2 := firstPortLookupMem firstBKeysNodup firstPortBMem137
#print axioms firstPortBLookup137

theorem firstPortBMem138 : firstBEntry138 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_left _ firstPortBLocal138))))
#print axioms firstPortBMem138

theorem firstPortBLookup138 : firstLookupB firstBTable firstBEntry138.1 = firstBEntry138.2 := firstPortLookupMem firstBKeysNodup firstPortBMem138
#print axioms firstPortBLookup138

theorem firstPortBMem139 : firstBEntry139 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_left _ firstPortBLocal139))))
#print axioms firstPortBMem139

theorem firstPortBLookup139 : firstLookupB firstBTable firstBEntry139.1 = firstBEntry139.2 := firstPortLookupMem firstBKeysNodup firstPortBMem139
#print axioms firstPortBLookup139

theorem firstPortBMem140 : firstBEntry140 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_left _ firstPortBLocal140)))))
#print axioms firstPortBMem140

theorem firstPortBLookup140 : firstLookupB firstBTable firstBEntry140.1 = firstBEntry140.2 := firstPortLookupMem firstBKeysNodup firstPortBMem140
#print axioms firstPortBLookup140

theorem firstPortBMem141 : firstBEntry141 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_left _ firstPortBLocal141)))))
#print axioms firstPortBMem141

theorem firstPortBLookup141 : firstLookupB firstBTable firstBEntry141.1 = firstBEntry141.2 := firstPortLookupMem firstBKeysNodup firstPortBMem141
#print axioms firstPortBLookup141

theorem firstPortBMem142 : firstBEntry142 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_left _ firstPortBLocal142)))))
#print axioms firstPortBMem142

theorem firstPortBLookup142 : firstLookupB firstBTable firstBEntry142.1 = firstBEntry142.2 := firstPortLookupMem firstBKeysNodup firstPortBMem142
#print axioms firstPortBLookup142

theorem firstPortBMem143 : firstBEntry143 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_left _ firstPortBLocal143)))))
#print axioms firstPortBMem143

theorem firstPortBLookup143 : firstLookupB firstBTable firstBEntry143.1 = firstBEntry143.2 := firstPortLookupMem firstBKeysNodup firstPortBMem143
#print axioms firstPortBLookup143

theorem firstPortBMem144 : firstBEntry144 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_left _ firstPortBLocal144)))))
#print axioms firstPortBMem144

theorem firstPortBLookup144 : firstLookupB firstBTable firstBEntry144.1 = firstBEntry144.2 := firstPortLookupMem firstBKeysNodup firstPortBMem144
#print axioms firstPortBLookup144

theorem firstPortBMem145 : firstBEntry145 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_left _ firstPortBLocal145)))))
#print axioms firstPortBMem145

theorem firstPortBLookup145 : firstLookupB firstBTable firstBEntry145.1 = firstBEntry145.2 := firstPortLookupMem firstBKeysNodup firstPortBMem145
#print axioms firstPortBLookup145

theorem firstPortBMem146 : firstBEntry146 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_left _ firstPortBLocal146)))))
#print axioms firstPortBMem146

theorem firstPortBLookup146 : firstLookupB firstBTable firstBEntry146.1 = firstBEntry146.2 := firstPortLookupMem firstBKeysNodup firstPortBMem146
#print axioms firstPortBLookup146

theorem firstPortBMem147 : firstBEntry147 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_left _ firstPortBLocal147)))))
#print axioms firstPortBMem147

theorem firstPortBLookup147 : firstLookupB firstBTable firstBEntry147.1 = firstBEntry147.2 := firstPortLookupMem firstBKeysNodup firstPortBMem147
#print axioms firstPortBLookup147

theorem firstPortBMem148 : firstBEntry148 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_left _ firstPortBLocal148)))))
#print axioms firstPortBMem148

theorem firstPortBLookup148 : firstLookupB firstBTable firstBEntry148.1 = firstBEntry148.2 := firstPortLookupMem firstBKeysNodup firstPortBMem148
#print axioms firstPortBLookup148

theorem firstPortBMem149 : firstBEntry149 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_left _ firstPortBLocal149)))))
#print axioms firstPortBMem149

theorem firstPortBLookup149 : firstLookupB firstBTable firstBEntry149.1 = firstBEntry149.2 := firstPortLookupMem firstBKeysNodup firstPortBMem149
#print axioms firstPortBLookup149

theorem firstPortBMem150 : firstBEntry150 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_left _ firstPortBLocal150)))))
#print axioms firstPortBMem150

theorem firstPortBLookup150 : firstLookupB firstBTable firstBEntry150.1 = firstBEntry150.2 := firstPortLookupMem firstBKeysNodup firstPortBMem150
#print axioms firstPortBLookup150

theorem firstPortBMem151 : firstBEntry151 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_left _ firstPortBLocal151)))))
#print axioms firstPortBMem151

theorem firstPortBLookup151 : firstLookupB firstBTable firstBEntry151.1 = firstBEntry151.2 := firstPortLookupMem firstBKeysNodup firstPortBMem151
#print axioms firstPortBLookup151

theorem firstPortBMem152 : firstBEntry152 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_left _ firstPortBLocal152)))))
#print axioms firstPortBMem152

theorem firstPortBLookup152 : firstLookupB firstBTable firstBEntry152.1 = firstBEntry152.2 := firstPortLookupMem firstBKeysNodup firstPortBMem152
#print axioms firstPortBLookup152

theorem firstPortBMem153 : firstBEntry153 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_left _ firstPortBLocal153)))))
#print axioms firstPortBMem153

theorem firstPortBLookup153 : firstLookupB firstBTable firstBEntry153.1 = firstBEntry153.2 := firstPortLookupMem firstBKeysNodup firstPortBMem153
#print axioms firstPortBLookup153

theorem firstPortBMem154 : firstBEntry154 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_left _ firstPortBLocal154)))))
#print axioms firstPortBMem154

theorem firstPortBLookup154 : firstLookupB firstBTable firstBEntry154.1 = firstBEntry154.2 := firstPortLookupMem firstBKeysNodup firstPortBMem154
#print axioms firstPortBLookup154

theorem firstPortBMem155 : firstBEntry155 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_left _ firstPortBLocal155)))))
#print axioms firstPortBMem155

theorem firstPortBLookup155 : firstLookupB firstBTable firstBEntry155.1 = firstBEntry155.2 := firstPortLookupMem firstBKeysNodup firstPortBMem155
#print axioms firstPortBLookup155

theorem firstPortBMem156 : firstBEntry156 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_left _ firstPortBLocal156)))))
#print axioms firstPortBMem156

theorem firstPortBLookup156 : firstLookupB firstBTable firstBEntry156.1 = firstBEntry156.2 := firstPortLookupMem firstBKeysNodup firstPortBMem156
#print axioms firstPortBLookup156

theorem firstPortBMem157 : firstBEntry157 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_left _ firstPortBLocal157)))))
#print axioms firstPortBMem157

theorem firstPortBLookup157 : firstLookupB firstBTable firstBEntry157.1 = firstBEntry157.2 := firstPortLookupMem firstBKeysNodup firstPortBMem157
#print axioms firstPortBLookup157

theorem firstPortBMem158 : firstBEntry158 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_left _ firstPortBLocal158)))))
#print axioms firstPortBMem158

theorem firstPortBLookup158 : firstLookupB firstBTable firstBEntry158.1 = firstBEntry158.2 := firstPortLookupMem firstBKeysNodup firstPortBMem158
#print axioms firstPortBLookup158

theorem firstPortBMem159 : firstBEntry159 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_left _ firstPortBLocal159)))))
#print axioms firstPortBMem159

theorem firstPortBLookup159 : firstLookupB firstBTable firstBEntry159.1 = firstBEntry159.2 := firstPortLookupMem firstBKeysNodup firstPortBMem159
#print axioms firstPortBLookup159

theorem firstPortBMem160 : firstBEntry160 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_left _ firstPortBLocal160)))))
#print axioms firstPortBMem160

theorem firstPortBLookup160 : firstLookupB firstBTable firstBEntry160.1 = firstBEntry160.2 := firstPortLookupMem firstBKeysNodup firstPortBMem160
#print axioms firstPortBLookup160

theorem firstPortBMem161 : firstBEntry161 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_left _ firstPortBLocal161)))))
#print axioms firstPortBMem161

theorem firstPortBLookup161 : firstLookupB firstBTable firstBEntry161.1 = firstBEntry161.2 := firstPortLookupMem firstBKeysNodup firstPortBMem161
#print axioms firstPortBLookup161

theorem firstPortBMem162 : firstBEntry162 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_left _ firstPortBLocal162)))))
#print axioms firstPortBMem162

theorem firstPortBLookup162 : firstLookupB firstBTable firstBEntry162.1 = firstBEntry162.2 := firstPortLookupMem firstBKeysNodup firstPortBMem162
#print axioms firstPortBLookup162

theorem firstPortBMem163 : firstBEntry163 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_left _ firstPortBLocal163)))))
#print axioms firstPortBMem163

theorem firstPortBLookup163 : firstLookupB firstBTable firstBEntry163.1 = firstBEntry163.2 := firstPortLookupMem firstBKeysNodup firstPortBMem163
#print axioms firstPortBLookup163

theorem firstPortBMem164 : firstBEntry164 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_left _ firstPortBLocal164)))))
#print axioms firstPortBMem164

theorem firstPortBLookup164 : firstLookupB firstBTable firstBEntry164.1 = firstBEntry164.2 := firstPortLookupMem firstBKeysNodup firstPortBMem164
#print axioms firstPortBLookup164

theorem firstPortBMem165 : firstBEntry165 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_left _ firstPortBLocal165)))))
#print axioms firstPortBMem165

theorem firstPortBLookup165 : firstLookupB firstBTable firstBEntry165.1 = firstBEntry165.2 := firstPortLookupMem firstBKeysNodup firstPortBMem165
#print axioms firstPortBLookup165

theorem firstPortBMem166 : firstBEntry166 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_left _ firstPortBLocal166)))))
#print axioms firstPortBMem166

theorem firstPortBLookup166 : firstLookupB firstBTable firstBEntry166.1 = firstBEntry166.2 := firstPortLookupMem firstBKeysNodup firstPortBMem166
#print axioms firstPortBLookup166

theorem firstPortBMem167 : firstBEntry167 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_left _ firstPortBLocal167)))))
#print axioms firstPortBMem167

theorem firstPortBLookup167 : firstLookupB firstBTable firstBEntry167.1 = firstBEntry167.2 := firstPortLookupMem firstBKeysNodup firstPortBMem167
#print axioms firstPortBLookup167

theorem firstPortBMem168 : firstBEntry168 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_left _ firstPortBLocal168))))))
#print axioms firstPortBMem168

theorem firstPortBLookup168 : firstLookupB firstBTable firstBEntry168.1 = firstBEntry168.2 := firstPortLookupMem firstBKeysNodup firstPortBMem168
#print axioms firstPortBLookup168

theorem firstPortBMem169 : firstBEntry169 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_left _ firstPortBLocal169))))))
#print axioms firstPortBMem169

theorem firstPortBLookup169 : firstLookupB firstBTable firstBEntry169.1 = firstBEntry169.2 := firstPortLookupMem firstBKeysNodup firstPortBMem169
#print axioms firstPortBLookup169

theorem firstPortBMem170 : firstBEntry170 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_left _ firstPortBLocal170))))))
#print axioms firstPortBMem170

theorem firstPortBLookup170 : firstLookupB firstBTable firstBEntry170.1 = firstBEntry170.2 := firstPortLookupMem firstBKeysNodup firstPortBMem170
#print axioms firstPortBLookup170

theorem firstPortBMem171 : firstBEntry171 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_left _ firstPortBLocal171))))))
#print axioms firstPortBMem171

theorem firstPortBLookup171 : firstLookupB firstBTable firstBEntry171.1 = firstBEntry171.2 := firstPortLookupMem firstBKeysNodup firstPortBMem171
#print axioms firstPortBLookup171

theorem firstPortBMem172 : firstBEntry172 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_left _ firstPortBLocal172))))))
#print axioms firstPortBMem172

theorem firstPortBLookup172 : firstLookupB firstBTable firstBEntry172.1 = firstBEntry172.2 := firstPortLookupMem firstBKeysNodup firstPortBMem172
#print axioms firstPortBLookup172

theorem firstPortBMem173 : firstBEntry173 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_left _ firstPortBLocal173))))))
#print axioms firstPortBMem173

theorem firstPortBLookup173 : firstLookupB firstBTable firstBEntry173.1 = firstBEntry173.2 := firstPortLookupMem firstBKeysNodup firstPortBMem173
#print axioms firstPortBLookup173

theorem firstPortBMem174 : firstBEntry174 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_left _ firstPortBLocal174))))))
#print axioms firstPortBMem174

theorem firstPortBLookup174 : firstLookupB firstBTable firstBEntry174.1 = firstBEntry174.2 := firstPortLookupMem firstBKeysNodup firstPortBMem174
#print axioms firstPortBLookup174

theorem firstPortBMem175 : firstBEntry175 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_left _ firstPortBLocal175))))))
#print axioms firstPortBMem175

theorem firstPortBLookup175 : firstLookupB firstBTable firstBEntry175.1 = firstBEntry175.2 := firstPortLookupMem firstBKeysNodup firstPortBMem175
#print axioms firstPortBLookup175

theorem firstPortBMem176 : firstBEntry176 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_left _ firstPortBLocal176))))))
#print axioms firstPortBMem176

theorem firstPortBLookup176 : firstLookupB firstBTable firstBEntry176.1 = firstBEntry176.2 := firstPortLookupMem firstBKeysNodup firstPortBMem176
#print axioms firstPortBLookup176

theorem firstPortBMem177 : firstBEntry177 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_left _ firstPortBLocal177))))))
#print axioms firstPortBMem177

theorem firstPortBLookup177 : firstLookupB firstBTable firstBEntry177.1 = firstBEntry177.2 := firstPortLookupMem firstBKeysNodup firstPortBMem177
#print axioms firstPortBLookup177

theorem firstPortBMem178 : firstBEntry178 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_left _ firstPortBLocal178))))))
#print axioms firstPortBMem178

theorem firstPortBLookup178 : firstLookupB firstBTable firstBEntry178.1 = firstBEntry178.2 := firstPortLookupMem firstBKeysNodup firstPortBMem178
#print axioms firstPortBLookup178

theorem firstPortBMem179 : firstBEntry179 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_left _ firstPortBLocal179))))))
#print axioms firstPortBMem179

theorem firstPortBLookup179 : firstLookupB firstBTable firstBEntry179.1 = firstBEntry179.2 := firstPortLookupMem firstBKeysNodup firstPortBMem179
#print axioms firstPortBLookup179

theorem firstPortBMem180 : firstBEntry180 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_left _ firstPortBLocal180))))))
#print axioms firstPortBMem180

theorem firstPortBLookup180 : firstLookupB firstBTable firstBEntry180.1 = firstBEntry180.2 := firstPortLookupMem firstBKeysNodup firstPortBMem180
#print axioms firstPortBLookup180

theorem firstPortBMem181 : firstBEntry181 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_left _ firstPortBLocal181))))))
#print axioms firstPortBMem181

theorem firstPortBLookup181 : firstLookupB firstBTable firstBEntry181.1 = firstBEntry181.2 := firstPortLookupMem firstBKeysNodup firstPortBMem181
#print axioms firstPortBLookup181

theorem firstPortBMem182 : firstBEntry182 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_left _ firstPortBLocal182))))))
#print axioms firstPortBMem182

theorem firstPortBLookup182 : firstLookupB firstBTable firstBEntry182.1 = firstBEntry182.2 := firstPortLookupMem firstBKeysNodup firstPortBMem182
#print axioms firstPortBLookup182

theorem firstPortBMem183 : firstBEntry183 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_left _ firstPortBLocal183))))))
#print axioms firstPortBMem183

theorem firstPortBLookup183 : firstLookupB firstBTable firstBEntry183.1 = firstBEntry183.2 := firstPortLookupMem firstBKeysNodup firstPortBMem183
#print axioms firstPortBLookup183

theorem firstPortBMem184 : firstBEntry184 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_left _ firstPortBLocal184))))))
#print axioms firstPortBMem184

theorem firstPortBLookup184 : firstLookupB firstBTable firstBEntry184.1 = firstBEntry184.2 := firstPortLookupMem firstBKeysNodup firstPortBMem184
#print axioms firstPortBLookup184

theorem firstPortBMem185 : firstBEntry185 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_left _ firstPortBLocal185))))))
#print axioms firstPortBMem185

theorem firstPortBLookup185 : firstLookupB firstBTable firstBEntry185.1 = firstBEntry185.2 := firstPortLookupMem firstBKeysNodup firstPortBMem185
#print axioms firstPortBLookup185

theorem firstPortBMem186 : firstBEntry186 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_left _ firstPortBLocal186))))))
#print axioms firstPortBMem186

theorem firstPortBLookup186 : firstLookupB firstBTable firstBEntry186.1 = firstBEntry186.2 := firstPortLookupMem firstBKeysNodup firstPortBMem186
#print axioms firstPortBLookup186

theorem firstPortBMem187 : firstBEntry187 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_left _ firstPortBLocal187))))))
#print axioms firstPortBMem187

theorem firstPortBLookup187 : firstLookupB firstBTable firstBEntry187.1 = firstBEntry187.2 := firstPortLookupMem firstBKeysNodup firstPortBMem187
#print axioms firstPortBLookup187

theorem firstPortBMem188 : firstBEntry188 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_left _ firstPortBLocal188))))))
#print axioms firstPortBMem188

theorem firstPortBLookup188 : firstLookupB firstBTable firstBEntry188.1 = firstBEntry188.2 := firstPortLookupMem firstBKeysNodup firstPortBMem188
#print axioms firstPortBLookup188

theorem firstPortBMem189 : firstBEntry189 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_left _ firstPortBLocal189))))))
#print axioms firstPortBMem189

theorem firstPortBLookup189 : firstLookupB firstBTable firstBEntry189.1 = firstBEntry189.2 := firstPortLookupMem firstBKeysNodup firstPortBMem189
#print axioms firstPortBLookup189

theorem firstPortBMem190 : firstBEntry190 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_left _ firstPortBLocal190))))))
#print axioms firstPortBMem190

theorem firstPortBLookup190 : firstLookupB firstBTable firstBEntry190.1 = firstBEntry190.2 := firstPortLookupMem firstBKeysNodup firstPortBMem190
#print axioms firstPortBLookup190

theorem firstPortBMem191 : firstBEntry191 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_left _ firstPortBLocal191))))))
#print axioms firstPortBMem191

theorem firstPortBLookup191 : firstLookupB firstBTable firstBEntry191.1 = firstBEntry191.2 := firstPortLookupMem firstBKeysNodup firstPortBMem191
#print axioms firstPortBLookup191

theorem firstPortBMem192 : firstBEntry192 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_left _ firstPortBLocal192))))))
#print axioms firstPortBMem192

theorem firstPortBLookup192 : firstLookupB firstBTable firstBEntry192.1 = firstBEntry192.2 := firstPortLookupMem firstBKeysNodup firstPortBMem192
#print axioms firstPortBLookup192

theorem firstPortBMem193 : firstBEntry193 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_left _ firstPortBLocal193))))))
#print axioms firstPortBMem193

theorem firstPortBLookup193 : firstLookupB firstBTable firstBEntry193.1 = firstBEntry193.2 := firstPortLookupMem firstBKeysNodup firstPortBMem193
#print axioms firstPortBLookup193

theorem firstPortBMem194 : firstBEntry194 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_left _ firstPortBLocal194))))))
#print axioms firstPortBMem194

theorem firstPortBLookup194 : firstLookupB firstBTable firstBEntry194.1 = firstBEntry194.2 := firstPortLookupMem firstBKeysNodup firstPortBMem194
#print axioms firstPortBLookup194

theorem firstPortBMem195 : firstBEntry195 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_left _ firstPortBLocal195))))))
#print axioms firstPortBMem195

theorem firstPortBLookup195 : firstLookupB firstBTable firstBEntry195.1 = firstBEntry195.2 := firstPortLookupMem firstBKeysNodup firstPortBMem195
#print axioms firstPortBLookup195

theorem firstPortBMem196 : firstBEntry196 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_right firstBPart6 (List.mem_append_left _ firstPortBLocal196)))))))
#print axioms firstPortBMem196

theorem firstPortBLookup196 : firstLookupB firstBTable firstBEntry196.1 = firstBEntry196.2 := firstPortLookupMem firstBKeysNodup firstPortBMem196
#print axioms firstPortBLookup196

theorem firstPortBMem197 : firstBEntry197 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_right firstBPart6 (List.mem_append_left _ firstPortBLocal197)))))))
#print axioms firstPortBMem197

theorem firstPortBLookup197 : firstLookupB firstBTable firstBEntry197.1 = firstBEntry197.2 := firstPortLookupMem firstBKeysNodup firstPortBMem197
#print axioms firstPortBLookup197

theorem firstPortBMem198 : firstBEntry198 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_right firstBPart6 (List.mem_append_left _ firstPortBLocal198)))))))
#print axioms firstPortBMem198

theorem firstPortBLookup198 : firstLookupB firstBTable firstBEntry198.1 = firstBEntry198.2 := firstPortLookupMem firstBKeysNodup firstPortBMem198
#print axioms firstPortBLookup198

theorem firstPortBMem199 : firstBEntry199 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_right firstBPart6 (List.mem_append_left _ firstPortBLocal199)))))))
#print axioms firstPortBMem199

theorem firstPortBLookup199 : firstLookupB firstBTable firstBEntry199.1 = firstBEntry199.2 := firstPortLookupMem firstBKeysNodup firstPortBMem199
#print axioms firstPortBLookup199

theorem firstPortBMem200 : firstBEntry200 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_right firstBPart6 (List.mem_append_left _ firstPortBLocal200)))))))
#print axioms firstPortBMem200

theorem firstPortBLookup200 : firstLookupB firstBTable firstBEntry200.1 = firstBEntry200.2 := firstPortLookupMem firstBKeysNodup firstPortBMem200
#print axioms firstPortBLookup200

theorem firstPortBMem201 : firstBEntry201 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_right firstBPart6 (List.mem_append_left _ firstPortBLocal201)))))))
#print axioms firstPortBMem201

theorem firstPortBLookup201 : firstLookupB firstBTable firstBEntry201.1 = firstBEntry201.2 := firstPortLookupMem firstBKeysNodup firstPortBMem201
#print axioms firstPortBLookup201

theorem firstPortBMem202 : firstBEntry202 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_right firstBPart6 (List.mem_append_left _ firstPortBLocal202)))))))
#print axioms firstPortBMem202

theorem firstPortBLookup202 : firstLookupB firstBTable firstBEntry202.1 = firstBEntry202.2 := firstPortLookupMem firstBKeysNodup firstPortBMem202
#print axioms firstPortBLookup202

theorem firstPortBMem203 : firstBEntry203 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_right firstBPart6 (List.mem_append_left _ firstPortBLocal203)))))))
#print axioms firstPortBMem203

theorem firstPortBLookup203 : firstLookupB firstBTable firstBEntry203.1 = firstBEntry203.2 := firstPortLookupMem firstBKeysNodup firstPortBMem203
#print axioms firstPortBLookup203

theorem firstPortBMem204 : firstBEntry204 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_right firstBPart6 (List.mem_append_left _ firstPortBLocal204)))))))
#print axioms firstPortBMem204

theorem firstPortBLookup204 : firstLookupB firstBTable firstBEntry204.1 = firstBEntry204.2 := firstPortLookupMem firstBKeysNodup firstPortBMem204
#print axioms firstPortBLookup204

theorem firstPortBMem205 : firstBEntry205 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_right firstBPart6 (List.mem_append_left _ firstPortBLocal205)))))))
#print axioms firstPortBMem205

theorem firstPortBLookup205 : firstLookupB firstBTable firstBEntry205.1 = firstBEntry205.2 := firstPortLookupMem firstBKeysNodup firstPortBMem205
#print axioms firstPortBLookup205

theorem firstPortBMem206 : firstBEntry206 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_right firstBPart6 (List.mem_append_left _ firstPortBLocal206)))))))
#print axioms firstPortBMem206

theorem firstPortBLookup206 : firstLookupB firstBTable firstBEntry206.1 = firstBEntry206.2 := firstPortLookupMem firstBKeysNodup firstPortBMem206
#print axioms firstPortBLookup206

theorem firstPortBMem207 : firstBEntry207 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_right firstBPart6 (List.mem_append_left _ firstPortBLocal207)))))))
#print axioms firstPortBMem207

theorem firstPortBLookup207 : firstLookupB firstBTable firstBEntry207.1 = firstBEntry207.2 := firstPortLookupMem firstBKeysNodup firstPortBMem207
#print axioms firstPortBLookup207

theorem firstPortBMem208 : firstBEntry208 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_right firstBPart6 (List.mem_append_left _ firstPortBLocal208)))))))
#print axioms firstPortBMem208

theorem firstPortBLookup208 : firstLookupB firstBTable firstBEntry208.1 = firstBEntry208.2 := firstPortLookupMem firstBKeysNodup firstPortBMem208
#print axioms firstPortBLookup208

theorem firstPortBMem209 : firstBEntry209 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_right firstBPart6 (List.mem_append_left _ firstPortBLocal209)))))))
#print axioms firstPortBMem209

theorem firstPortBLookup209 : firstLookupB firstBTable firstBEntry209.1 = firstBEntry209.2 := firstPortLookupMem firstBKeysNodup firstPortBMem209
#print axioms firstPortBLookup209

theorem firstPortBMem210 : firstBEntry210 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_right firstBPart6 (List.mem_append_left _ firstPortBLocal210)))))))
#print axioms firstPortBMem210

theorem firstPortBLookup210 : firstLookupB firstBTable firstBEntry210.1 = firstBEntry210.2 := firstPortLookupMem firstBKeysNodup firstPortBMem210
#print axioms firstPortBLookup210

theorem firstPortBMem211 : firstBEntry211 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_right firstBPart6 (List.mem_append_left _ firstPortBLocal211)))))))
#print axioms firstPortBMem211

theorem firstPortBLookup211 : firstLookupB firstBTable firstBEntry211.1 = firstBEntry211.2 := firstPortLookupMem firstBKeysNodup firstPortBMem211
#print axioms firstPortBLookup211

theorem firstPortBMem212 : firstBEntry212 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_right firstBPart6 (List.mem_append_left _ firstPortBLocal212)))))))
#print axioms firstPortBMem212

theorem firstPortBLookup212 : firstLookupB firstBTable firstBEntry212.1 = firstBEntry212.2 := firstPortLookupMem firstBKeysNodup firstPortBMem212
#print axioms firstPortBLookup212

theorem firstPortBMem213 : firstBEntry213 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_right firstBPart6 (List.mem_append_left _ firstPortBLocal213)))))))
#print axioms firstPortBMem213

theorem firstPortBLookup213 : firstLookupB firstBTable firstBEntry213.1 = firstBEntry213.2 := firstPortLookupMem firstBKeysNodup firstPortBMem213
#print axioms firstPortBLookup213

theorem firstPortBMem214 : firstBEntry214 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_right firstBPart6 (List.mem_append_left _ firstPortBLocal214)))))))
#print axioms firstPortBMem214

theorem firstPortBLookup214 : firstLookupB firstBTable firstBEntry214.1 = firstBEntry214.2 := firstPortLookupMem firstBKeysNodup firstPortBMem214
#print axioms firstPortBLookup214

theorem firstPortBMem215 : firstBEntry215 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_right firstBPart6 (List.mem_append_left _ firstPortBLocal215)))))))
#print axioms firstPortBMem215

theorem firstPortBLookup215 : firstLookupB firstBTable firstBEntry215.1 = firstBEntry215.2 := firstPortLookupMem firstBKeysNodup firstPortBMem215
#print axioms firstPortBLookup215

theorem firstPortBMem216 : firstBEntry216 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_right firstBPart6 (List.mem_append_left _ firstPortBLocal216)))))))
#print axioms firstPortBMem216

theorem firstPortBLookup216 : firstLookupB firstBTable firstBEntry216.1 = firstBEntry216.2 := firstPortLookupMem firstBKeysNodup firstPortBMem216
#print axioms firstPortBLookup216

theorem firstPortBMem217 : firstBEntry217 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_right firstBPart6 (List.mem_append_left _ firstPortBLocal217)))))))
#print axioms firstPortBMem217

theorem firstPortBLookup217 : firstLookupB firstBTable firstBEntry217.1 = firstBEntry217.2 := firstPortLookupMem firstBKeysNodup firstPortBMem217
#print axioms firstPortBLookup217

theorem firstPortBMem218 : firstBEntry218 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_right firstBPart6 (List.mem_append_left _ firstPortBLocal218)))))))
#print axioms firstPortBMem218

theorem firstPortBLookup218 : firstLookupB firstBTable firstBEntry218.1 = firstBEntry218.2 := firstPortLookupMem firstBKeysNodup firstPortBMem218
#print axioms firstPortBLookup218

theorem firstPortBMem219 : firstBEntry219 ∈ firstBTable := List.mem_append_right firstBPart0 (List.mem_append_right firstBPart1 (List.mem_append_right firstBPart2 (List.mem_append_right firstBPart3 (List.mem_append_right firstBPart4 (List.mem_append_right firstBPart5 (List.mem_append_right firstBPart6 (List.mem_append_left _ firstPortBLocal219)))))))
#print axioms firstPortBMem219

theorem firstPortBLookup219 : firstLookupB firstBTable firstBEntry219.1 = firstBEntry219.2 := firstPortLookupMem firstBKeysNodup firstPortBMem219
#print axioms firstPortBLookup219


theorem firstPortEval (i : ℕ) (e : FirstRowKey × List (ℕ × ℤ))
    (h : firstLookupB firstBTable e.1 = e.2)
    (v : decide (firstBValue e.2 (firstLookupBlock firstBlockCache i) = 0) = true) :
    firstRowOk (i, e.1) = true := by
  unfold firstRowOk firstRowValue
  simp only [h]
  exact v

end Conjectures.Erdos.P931.FourThree
