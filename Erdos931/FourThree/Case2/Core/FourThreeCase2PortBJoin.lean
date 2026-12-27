module
public import Erdos931.FourThree.Case2.Source.FourThreeCase2SourceB0
public import Erdos931.FourThree.Case2.Source.FourThreeCase2SourceB1
public import Erdos931.FourThree.Case2.Source.FourThreeCase2SourceB2
public import Erdos931.FourThree.Case2.Source.FourThreeCase2SourceB3
public import Erdos931.FourThree.Case2.Source.FourThreeCase2SourceB4
public import Erdos931.FourThree.Case2.Source.FourThreeCase2SourceB5
public import Erdos931.FourThree.Case2.Source.FourThreeCase2SourceB6
public import Erdos931.FourThree.Case2.Source.FourThreeCase2SourceB7

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2PortBNodup8 : (case2BPartTail8.map Prod.fst).Nodup := by decide
#print axioms case2PortBNodup8

theorem case2PortBNodup7 : (case2BPartTail7.map Prod.fst).Nodup := by
  rw [case2BPartTail7, List.map_append]
  apply List.nodup_append.mpr
  refine ⟨?_, case2PortBNodup8, ?_⟩
  · simpa only [case2BKeyBatch, case2PortBatch7] using case2BKeyBatchNodup7
  · intro a ha b hb
    exact False.elim (List.not_mem_nil hb)
#print axioms case2PortBNodup7

theorem case2PortBNodup6 : (case2BPartTail6.map Prod.fst).Nodup := by
  rw [case2BPartTail6, List.map_append]
  apply List.nodup_append.mpr
  refine ⟨?_, case2PortBNodup7, ?_⟩
  · simpa only [case2BKeyBatch, case2PortBatch6] using case2BKeyBatchNodup6
  · intro a ha b hb
    rw [case2BPartTail7, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case2PortBCross6_7 a ha b h
    exact False.elim (List.not_mem_nil hb)
#print axioms case2PortBNodup6

theorem case2PortBNodup5 : (case2BPartTail5.map Prod.fst).Nodup := by
  rw [case2BPartTail5, List.map_append]
  apply List.nodup_append.mpr
  refine ⟨?_, case2PortBNodup6, ?_⟩
  · simpa only [case2BKeyBatch, case2PortBatch5] using case2BKeyBatchNodup5
  · intro a ha b hb
    rw [case2BPartTail6, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case2PortBCross5_6 a ha b h
    rw [case2BPartTail7, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case2PortBCross5_7 a ha b h
    exact False.elim (List.not_mem_nil hb)
#print axioms case2PortBNodup5

theorem case2PortBNodup4 : (case2BPartTail4.map Prod.fst).Nodup := by
  rw [case2BPartTail4, List.map_append]
  apply List.nodup_append.mpr
  refine ⟨?_, case2PortBNodup5, ?_⟩
  · simpa only [case2BKeyBatch, case2PortBatch4] using case2BKeyBatchNodup4
  · intro a ha b hb
    rw [case2BPartTail5, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case2PortBCross4_5 a ha b h
    rw [case2BPartTail6, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case2PortBCross4_6 a ha b h
    rw [case2BPartTail7, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case2PortBCross4_7 a ha b h
    exact False.elim (List.not_mem_nil hb)
#print axioms case2PortBNodup4

theorem case2PortBNodup3 : (case2BPartTail3.map Prod.fst).Nodup := by
  rw [case2BPartTail3, List.map_append]
  apply List.nodup_append.mpr
  refine ⟨?_, case2PortBNodup4, ?_⟩
  · simpa only [case2BKeyBatch, case2PortBatch3] using case2BKeyBatchNodup3
  · intro a ha b hb
    rw [case2BPartTail4, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case2PortBCross3_4 a ha b h
    rw [case2BPartTail5, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case2PortBCross3_5 a ha b h
    rw [case2BPartTail6, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case2PortBCross3_6 a ha b h
    rw [case2BPartTail7, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case2PortBCross3_7 a ha b h
    exact False.elim (List.not_mem_nil hb)
#print axioms case2PortBNodup3

theorem case2PortBNodup2 : (case2BPartTail2.map Prod.fst).Nodup := by
  rw [case2BPartTail2, List.map_append]
  apply List.nodup_append.mpr
  refine ⟨?_, case2PortBNodup3, ?_⟩
  · simpa only [case2BKeyBatch, case2PortBatch2] using case2BKeyBatchNodup2
  · intro a ha b hb
    rw [case2BPartTail3, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case2PortBCross2_3 a ha b h
    rw [case2BPartTail4, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case2PortBCross2_4 a ha b h
    rw [case2BPartTail5, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case2PortBCross2_5 a ha b h
    rw [case2BPartTail6, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case2PortBCross2_6 a ha b h
    rw [case2BPartTail7, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case2PortBCross2_7 a ha b h
    exact False.elim (List.not_mem_nil hb)
#print axioms case2PortBNodup2

theorem case2PortBNodup1 : (case2BPartTail1.map Prod.fst).Nodup := by
  rw [case2BPartTail1, List.map_append]
  apply List.nodup_append.mpr
  refine ⟨?_, case2PortBNodup2, ?_⟩
  · simpa only [case2BKeyBatch, case2PortBatch1] using case2BKeyBatchNodup1
  · intro a ha b hb
    rw [case2BPartTail2, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case2PortBCross1_2 a ha b h
    rw [case2BPartTail3, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case2PortBCross1_3 a ha b h
    rw [case2BPartTail4, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case2PortBCross1_4 a ha b h
    rw [case2BPartTail5, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case2PortBCross1_5 a ha b h
    rw [case2BPartTail6, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case2PortBCross1_6 a ha b h
    rw [case2BPartTail7, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case2PortBCross1_7 a ha b h
    exact False.elim (List.not_mem_nil hb)
#print axioms case2PortBNodup1

theorem case2PortBNodup0 : (case2BPartTail0.map Prod.fst).Nodup := by
  rw [case2BPartTail0, List.map_append]
  apply List.nodup_append.mpr
  refine ⟨?_, case2PortBNodup1, ?_⟩
  · simpa only [case2BKeyBatch, case2PortBatch0] using case2BKeyBatchNodup0
  · intro a ha b hb
    rw [case2BPartTail1, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case2PortBCross0_1 a ha b h
    rw [case2BPartTail2, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case2PortBCross0_2 a ha b h
    rw [case2BPartTail3, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case2PortBCross0_3 a ha b h
    rw [case2BPartTail4, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case2PortBCross0_4 a ha b h
    rw [case2BPartTail5, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case2PortBCross0_5 a ha b h
    rw [case2BPartTail6, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case2PortBCross0_6 a ha b h
    rw [case2BPartTail7, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case2PortBCross0_7 a ha b h
    exact False.elim (List.not_mem_nil hb)
#print axioms case2PortBNodup0

theorem case2BKeysNodup : (case2BTable.map Prod.fst).Nodup := case2PortBNodup0
#print axioms case2BKeysNodup

theorem case2PortBMem0 : case2BEntry0 ∈ case2BTable := List.mem_append_left _ case2PortBLocal0
#print axioms case2PortBMem0

theorem case2PortBLookup0 : case2LookupB case2BTable case2BEntry0.1 = case2BEntry0.2 := case2PortLookupMem case2BKeysNodup case2PortBMem0
#print axioms case2PortBLookup0

theorem case2PortBMem1 : case2BEntry1 ∈ case2BTable := List.mem_append_left _ case2PortBLocal1
#print axioms case2PortBMem1

theorem case2PortBLookup1 : case2LookupB case2BTable case2BEntry1.1 = case2BEntry1.2 := case2PortLookupMem case2BKeysNodup case2PortBMem1
#print axioms case2PortBLookup1

theorem case2PortBMem2 : case2BEntry2 ∈ case2BTable := List.mem_append_left _ case2PortBLocal2
#print axioms case2PortBMem2

theorem case2PortBLookup2 : case2LookupB case2BTable case2BEntry2.1 = case2BEntry2.2 := case2PortLookupMem case2BKeysNodup case2PortBMem2
#print axioms case2PortBLookup2

theorem case2PortBMem3 : case2BEntry3 ∈ case2BTable := List.mem_append_left _ case2PortBLocal3
#print axioms case2PortBMem3

theorem case2PortBLookup3 : case2LookupB case2BTable case2BEntry3.1 = case2BEntry3.2 := case2PortLookupMem case2BKeysNodup case2PortBMem3
#print axioms case2PortBLookup3

theorem case2PortBMem4 : case2BEntry4 ∈ case2BTable := List.mem_append_left _ case2PortBLocal4
#print axioms case2PortBMem4

theorem case2PortBLookup4 : case2LookupB case2BTable case2BEntry4.1 = case2BEntry4.2 := case2PortLookupMem case2BKeysNodup case2PortBMem4
#print axioms case2PortBLookup4

theorem case2PortBMem5 : case2BEntry5 ∈ case2BTable := List.mem_append_left _ case2PortBLocal5
#print axioms case2PortBMem5

theorem case2PortBLookup5 : case2LookupB case2BTable case2BEntry5.1 = case2BEntry5.2 := case2PortLookupMem case2BKeysNodup case2PortBMem5
#print axioms case2PortBLookup5

theorem case2PortBMem6 : case2BEntry6 ∈ case2BTable := List.mem_append_left _ case2PortBLocal6
#print axioms case2PortBMem6

theorem case2PortBLookup6 : case2LookupB case2BTable case2BEntry6.1 = case2BEntry6.2 := case2PortLookupMem case2BKeysNodup case2PortBMem6
#print axioms case2PortBLookup6

theorem case2PortBMem7 : case2BEntry7 ∈ case2BTable := List.mem_append_left _ case2PortBLocal7
#print axioms case2PortBMem7

theorem case2PortBLookup7 : case2LookupB case2BTable case2BEntry7.1 = case2BEntry7.2 := case2PortLookupMem case2BKeysNodup case2PortBMem7
#print axioms case2PortBLookup7

theorem case2PortBMem8 : case2BEntry8 ∈ case2BTable := List.mem_append_left _ case2PortBLocal8
#print axioms case2PortBMem8

theorem case2PortBLookup8 : case2LookupB case2BTable case2BEntry8.1 = case2BEntry8.2 := case2PortLookupMem case2BKeysNodup case2PortBMem8
#print axioms case2PortBLookup8

theorem case2PortBMem9 : case2BEntry9 ∈ case2BTable := List.mem_append_left _ case2PortBLocal9
#print axioms case2PortBMem9

theorem case2PortBLookup9 : case2LookupB case2BTable case2BEntry9.1 = case2BEntry9.2 := case2PortLookupMem case2BKeysNodup case2PortBMem9
#print axioms case2PortBLookup9

theorem case2PortBMem10 : case2BEntry10 ∈ case2BTable := List.mem_append_left _ case2PortBLocal10
#print axioms case2PortBMem10

theorem case2PortBLookup10 : case2LookupB case2BTable case2BEntry10.1 = case2BEntry10.2 := case2PortLookupMem case2BKeysNodup case2PortBMem10
#print axioms case2PortBLookup10

theorem case2PortBMem11 : case2BEntry11 ∈ case2BTable := List.mem_append_left _ case2PortBLocal11
#print axioms case2PortBMem11

theorem case2PortBLookup11 : case2LookupB case2BTable case2BEntry11.1 = case2BEntry11.2 := case2PortLookupMem case2BKeysNodup case2PortBMem11
#print axioms case2PortBLookup11

theorem case2PortBMem12 : case2BEntry12 ∈ case2BTable := List.mem_append_left _ case2PortBLocal12
#print axioms case2PortBMem12

theorem case2PortBLookup12 : case2LookupB case2BTable case2BEntry12.1 = case2BEntry12.2 := case2PortLookupMem case2BKeysNodup case2PortBMem12
#print axioms case2PortBLookup12

theorem case2PortBMem13 : case2BEntry13 ∈ case2BTable := List.mem_append_left _ case2PortBLocal13
#print axioms case2PortBMem13

theorem case2PortBLookup13 : case2LookupB case2BTable case2BEntry13.1 = case2BEntry13.2 := case2PortLookupMem case2BKeysNodup case2PortBMem13
#print axioms case2PortBLookup13

theorem case2PortBMem14 : case2BEntry14 ∈ case2BTable := List.mem_append_left _ case2PortBLocal14
#print axioms case2PortBMem14

theorem case2PortBLookup14 : case2LookupB case2BTable case2BEntry14.1 = case2BEntry14.2 := case2PortLookupMem case2BKeysNodup case2PortBMem14
#print axioms case2PortBLookup14

theorem case2PortBMem15 : case2BEntry15 ∈ case2BTable := List.mem_append_left _ case2PortBLocal15
#print axioms case2PortBMem15

theorem case2PortBLookup15 : case2LookupB case2BTable case2BEntry15.1 = case2BEntry15.2 := case2PortLookupMem case2BKeysNodup case2PortBMem15
#print axioms case2PortBLookup15

theorem case2PortBMem16 : case2BEntry16 ∈ case2BTable := List.mem_append_left _ case2PortBLocal16
#print axioms case2PortBMem16

theorem case2PortBLookup16 : case2LookupB case2BTable case2BEntry16.1 = case2BEntry16.2 := case2PortLookupMem case2BKeysNodup case2PortBMem16
#print axioms case2PortBLookup16

theorem case2PortBMem17 : case2BEntry17 ∈ case2BTable := List.mem_append_left _ case2PortBLocal17
#print axioms case2PortBMem17

theorem case2PortBLookup17 : case2LookupB case2BTable case2BEntry17.1 = case2BEntry17.2 := case2PortLookupMem case2BKeysNodup case2PortBMem17
#print axioms case2PortBLookup17

theorem case2PortBMem18 : case2BEntry18 ∈ case2BTable := List.mem_append_left _ case2PortBLocal18
#print axioms case2PortBMem18

theorem case2PortBLookup18 : case2LookupB case2BTable case2BEntry18.1 = case2BEntry18.2 := case2PortLookupMem case2BKeysNodup case2PortBMem18
#print axioms case2PortBLookup18

theorem case2PortBMem19 : case2BEntry19 ∈ case2BTable := List.mem_append_left _ case2PortBLocal19
#print axioms case2PortBMem19

theorem case2PortBLookup19 : case2LookupB case2BTable case2BEntry19.1 = case2BEntry19.2 := case2PortLookupMem case2BKeysNodup case2PortBMem19
#print axioms case2PortBLookup19

theorem case2PortBMem20 : case2BEntry20 ∈ case2BTable := List.mem_append_left _ case2PortBLocal20
#print axioms case2PortBMem20

theorem case2PortBLookup20 : case2LookupB case2BTable case2BEntry20.1 = case2BEntry20.2 := case2PortLookupMem case2BKeysNodup case2PortBMem20
#print axioms case2PortBLookup20

theorem case2PortBMem21 : case2BEntry21 ∈ case2BTable := List.mem_append_left _ case2PortBLocal21
#print axioms case2PortBMem21

theorem case2PortBLookup21 : case2LookupB case2BTable case2BEntry21.1 = case2BEntry21.2 := case2PortLookupMem case2BKeysNodup case2PortBMem21
#print axioms case2PortBLookup21

theorem case2PortBMem22 : case2BEntry22 ∈ case2BTable := List.mem_append_left _ case2PortBLocal22
#print axioms case2PortBMem22

theorem case2PortBLookup22 : case2LookupB case2BTable case2BEntry22.1 = case2BEntry22.2 := case2PortLookupMem case2BKeysNodup case2PortBMem22
#print axioms case2PortBLookup22

theorem case2PortBMem23 : case2BEntry23 ∈ case2BTable := List.mem_append_left _ case2PortBLocal23
#print axioms case2PortBMem23

theorem case2PortBLookup23 : case2LookupB case2BTable case2BEntry23.1 = case2BEntry23.2 := case2PortLookupMem case2BKeysNodup case2PortBMem23
#print axioms case2PortBLookup23

theorem case2PortBMem24 : case2BEntry24 ∈ case2BTable := List.mem_append_left _ case2PortBLocal24
#print axioms case2PortBMem24

theorem case2PortBLookup24 : case2LookupB case2BTable case2BEntry24.1 = case2BEntry24.2 := case2PortLookupMem case2BKeysNodup case2PortBMem24
#print axioms case2PortBLookup24

theorem case2PortBMem25 : case2BEntry25 ∈ case2BTable := List.mem_append_left _ case2PortBLocal25
#print axioms case2PortBMem25

theorem case2PortBLookup25 : case2LookupB case2BTable case2BEntry25.1 = case2BEntry25.2 := case2PortLookupMem case2BKeysNodup case2PortBMem25
#print axioms case2PortBLookup25

theorem case2PortBMem26 : case2BEntry26 ∈ case2BTable := List.mem_append_left _ case2PortBLocal26
#print axioms case2PortBMem26

theorem case2PortBLookup26 : case2LookupB case2BTable case2BEntry26.1 = case2BEntry26.2 := case2PortLookupMem case2BKeysNodup case2PortBMem26
#print axioms case2PortBLookup26

theorem case2PortBMem27 : case2BEntry27 ∈ case2BTable := List.mem_append_left _ case2PortBLocal27
#print axioms case2PortBMem27

theorem case2PortBLookup27 : case2LookupB case2BTable case2BEntry27.1 = case2BEntry27.2 := case2PortLookupMem case2BKeysNodup case2PortBMem27
#print axioms case2PortBLookup27

theorem case2PortBMem28 : case2BEntry28 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_left _ case2PortBLocal28)
#print axioms case2PortBMem28

theorem case2PortBLookup28 : case2LookupB case2BTable case2BEntry28.1 = case2BEntry28.2 := case2PortLookupMem case2BKeysNodup case2PortBMem28
#print axioms case2PortBLookup28

theorem case2PortBMem29 : case2BEntry29 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_left _ case2PortBLocal29)
#print axioms case2PortBMem29

theorem case2PortBLookup29 : case2LookupB case2BTable case2BEntry29.1 = case2BEntry29.2 := case2PortLookupMem case2BKeysNodup case2PortBMem29
#print axioms case2PortBLookup29

theorem case2PortBMem30 : case2BEntry30 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_left _ case2PortBLocal30)
#print axioms case2PortBMem30

theorem case2PortBLookup30 : case2LookupB case2BTable case2BEntry30.1 = case2BEntry30.2 := case2PortLookupMem case2BKeysNodup case2PortBMem30
#print axioms case2PortBLookup30

theorem case2PortBMem31 : case2BEntry31 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_left _ case2PortBLocal31)
#print axioms case2PortBMem31

theorem case2PortBLookup31 : case2LookupB case2BTable case2BEntry31.1 = case2BEntry31.2 := case2PortLookupMem case2BKeysNodup case2PortBMem31
#print axioms case2PortBLookup31

theorem case2PortBMem32 : case2BEntry32 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_left _ case2PortBLocal32)
#print axioms case2PortBMem32

theorem case2PortBLookup32 : case2LookupB case2BTable case2BEntry32.1 = case2BEntry32.2 := case2PortLookupMem case2BKeysNodup case2PortBMem32
#print axioms case2PortBLookup32

theorem case2PortBMem33 : case2BEntry33 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_left _ case2PortBLocal33)
#print axioms case2PortBMem33

theorem case2PortBLookup33 : case2LookupB case2BTable case2BEntry33.1 = case2BEntry33.2 := case2PortLookupMem case2BKeysNodup case2PortBMem33
#print axioms case2PortBLookup33

theorem case2PortBMem34 : case2BEntry34 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_left _ case2PortBLocal34)
#print axioms case2PortBMem34

theorem case2PortBLookup34 : case2LookupB case2BTable case2BEntry34.1 = case2BEntry34.2 := case2PortLookupMem case2BKeysNodup case2PortBMem34
#print axioms case2PortBLookup34

theorem case2PortBMem35 : case2BEntry35 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_left _ case2PortBLocal35)
#print axioms case2PortBMem35

theorem case2PortBLookup35 : case2LookupB case2BTable case2BEntry35.1 = case2BEntry35.2 := case2PortLookupMem case2BKeysNodup case2PortBMem35
#print axioms case2PortBLookup35

theorem case2PortBMem36 : case2BEntry36 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_left _ case2PortBLocal36)
#print axioms case2PortBMem36

theorem case2PortBLookup36 : case2LookupB case2BTable case2BEntry36.1 = case2BEntry36.2 := case2PortLookupMem case2BKeysNodup case2PortBMem36
#print axioms case2PortBLookup36

theorem case2PortBMem37 : case2BEntry37 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_left _ case2PortBLocal37)
#print axioms case2PortBMem37

theorem case2PortBLookup37 : case2LookupB case2BTable case2BEntry37.1 = case2BEntry37.2 := case2PortLookupMem case2BKeysNodup case2PortBMem37
#print axioms case2PortBLookup37

theorem case2PortBMem38 : case2BEntry38 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_left _ case2PortBLocal38)
#print axioms case2PortBMem38

theorem case2PortBLookup38 : case2LookupB case2BTable case2BEntry38.1 = case2BEntry38.2 := case2PortLookupMem case2BKeysNodup case2PortBMem38
#print axioms case2PortBLookup38

theorem case2PortBMem39 : case2BEntry39 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_left _ case2PortBLocal39)
#print axioms case2PortBMem39

theorem case2PortBLookup39 : case2LookupB case2BTable case2BEntry39.1 = case2BEntry39.2 := case2PortLookupMem case2BKeysNodup case2PortBMem39
#print axioms case2PortBLookup39

theorem case2PortBMem40 : case2BEntry40 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_left _ case2PortBLocal40)
#print axioms case2PortBMem40

theorem case2PortBLookup40 : case2LookupB case2BTable case2BEntry40.1 = case2BEntry40.2 := case2PortLookupMem case2BKeysNodup case2PortBMem40
#print axioms case2PortBLookup40

theorem case2PortBMem41 : case2BEntry41 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_left _ case2PortBLocal41)
#print axioms case2PortBMem41

theorem case2PortBLookup41 : case2LookupB case2BTable case2BEntry41.1 = case2BEntry41.2 := case2PortLookupMem case2BKeysNodup case2PortBMem41
#print axioms case2PortBLookup41

theorem case2PortBMem42 : case2BEntry42 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_left _ case2PortBLocal42)
#print axioms case2PortBMem42

theorem case2PortBLookup42 : case2LookupB case2BTable case2BEntry42.1 = case2BEntry42.2 := case2PortLookupMem case2BKeysNodup case2PortBMem42
#print axioms case2PortBLookup42

theorem case2PortBMem43 : case2BEntry43 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_left _ case2PortBLocal43)
#print axioms case2PortBMem43

theorem case2PortBLookup43 : case2LookupB case2BTable case2BEntry43.1 = case2BEntry43.2 := case2PortLookupMem case2BKeysNodup case2PortBMem43
#print axioms case2PortBLookup43

theorem case2PortBMem44 : case2BEntry44 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_left _ case2PortBLocal44)
#print axioms case2PortBMem44

theorem case2PortBLookup44 : case2LookupB case2BTable case2BEntry44.1 = case2BEntry44.2 := case2PortLookupMem case2BKeysNodup case2PortBMem44
#print axioms case2PortBLookup44

theorem case2PortBMem45 : case2BEntry45 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_left _ case2PortBLocal45)
#print axioms case2PortBMem45

theorem case2PortBLookup45 : case2LookupB case2BTable case2BEntry45.1 = case2BEntry45.2 := case2PortLookupMem case2BKeysNodup case2PortBMem45
#print axioms case2PortBLookup45

theorem case2PortBMem46 : case2BEntry46 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_left _ case2PortBLocal46)
#print axioms case2PortBMem46

theorem case2PortBLookup46 : case2LookupB case2BTable case2BEntry46.1 = case2BEntry46.2 := case2PortLookupMem case2BKeysNodup case2PortBMem46
#print axioms case2PortBLookup46

theorem case2PortBMem47 : case2BEntry47 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_left _ case2PortBLocal47)
#print axioms case2PortBMem47

theorem case2PortBLookup47 : case2LookupB case2BTable case2BEntry47.1 = case2BEntry47.2 := case2PortLookupMem case2BKeysNodup case2PortBMem47
#print axioms case2PortBLookup47

theorem case2PortBMem48 : case2BEntry48 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_left _ case2PortBLocal48)
#print axioms case2PortBMem48

theorem case2PortBLookup48 : case2LookupB case2BTable case2BEntry48.1 = case2BEntry48.2 := case2PortLookupMem case2BKeysNodup case2PortBMem48
#print axioms case2PortBLookup48

theorem case2PortBMem49 : case2BEntry49 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_left _ case2PortBLocal49)
#print axioms case2PortBMem49

theorem case2PortBLookup49 : case2LookupB case2BTable case2BEntry49.1 = case2BEntry49.2 := case2PortLookupMem case2BKeysNodup case2PortBMem49
#print axioms case2PortBLookup49

theorem case2PortBMem50 : case2BEntry50 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_left _ case2PortBLocal50)
#print axioms case2PortBMem50

theorem case2PortBLookup50 : case2LookupB case2BTable case2BEntry50.1 = case2BEntry50.2 := case2PortLookupMem case2BKeysNodup case2PortBMem50
#print axioms case2PortBLookup50

theorem case2PortBMem51 : case2BEntry51 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_left _ case2PortBLocal51)
#print axioms case2PortBMem51

theorem case2PortBLookup51 : case2LookupB case2BTable case2BEntry51.1 = case2BEntry51.2 := case2PortLookupMem case2BKeysNodup case2PortBMem51
#print axioms case2PortBLookup51

theorem case2PortBMem52 : case2BEntry52 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_left _ case2PortBLocal52)
#print axioms case2PortBMem52

theorem case2PortBLookup52 : case2LookupB case2BTable case2BEntry52.1 = case2BEntry52.2 := case2PortLookupMem case2BKeysNodup case2PortBMem52
#print axioms case2PortBLookup52

theorem case2PortBMem53 : case2BEntry53 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_left _ case2PortBLocal53)
#print axioms case2PortBMem53

theorem case2PortBLookup53 : case2LookupB case2BTable case2BEntry53.1 = case2BEntry53.2 := case2PortLookupMem case2BKeysNodup case2PortBMem53
#print axioms case2PortBLookup53

theorem case2PortBMem54 : case2BEntry54 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_left _ case2PortBLocal54)
#print axioms case2PortBMem54

theorem case2PortBLookup54 : case2LookupB case2BTable case2BEntry54.1 = case2BEntry54.2 := case2PortLookupMem case2BKeysNodup case2PortBMem54
#print axioms case2PortBLookup54

theorem case2PortBMem55 : case2BEntry55 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_left _ case2PortBLocal55)
#print axioms case2PortBMem55

theorem case2PortBLookup55 : case2LookupB case2BTable case2BEntry55.1 = case2BEntry55.2 := case2PortLookupMem case2BKeysNodup case2PortBMem55
#print axioms case2PortBLookup55

theorem case2PortBMem56 : case2BEntry56 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_left _ case2PortBLocal56))
#print axioms case2PortBMem56

theorem case2PortBLookup56 : case2LookupB case2BTable case2BEntry56.1 = case2BEntry56.2 := case2PortLookupMem case2BKeysNodup case2PortBMem56
#print axioms case2PortBLookup56

theorem case2PortBMem57 : case2BEntry57 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_left _ case2PortBLocal57))
#print axioms case2PortBMem57

theorem case2PortBLookup57 : case2LookupB case2BTable case2BEntry57.1 = case2BEntry57.2 := case2PortLookupMem case2BKeysNodup case2PortBMem57
#print axioms case2PortBLookup57

theorem case2PortBMem58 : case2BEntry58 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_left _ case2PortBLocal58))
#print axioms case2PortBMem58

theorem case2PortBLookup58 : case2LookupB case2BTable case2BEntry58.1 = case2BEntry58.2 := case2PortLookupMem case2BKeysNodup case2PortBMem58
#print axioms case2PortBLookup58

theorem case2PortBMem59 : case2BEntry59 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_left _ case2PortBLocal59))
#print axioms case2PortBMem59

theorem case2PortBLookup59 : case2LookupB case2BTable case2BEntry59.1 = case2BEntry59.2 := case2PortLookupMem case2BKeysNodup case2PortBMem59
#print axioms case2PortBLookup59

theorem case2PortBMem60 : case2BEntry60 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_left _ case2PortBLocal60))
#print axioms case2PortBMem60

theorem case2PortBLookup60 : case2LookupB case2BTable case2BEntry60.1 = case2BEntry60.2 := case2PortLookupMem case2BKeysNodup case2PortBMem60
#print axioms case2PortBLookup60

theorem case2PortBMem61 : case2BEntry61 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_left _ case2PortBLocal61))
#print axioms case2PortBMem61

theorem case2PortBLookup61 : case2LookupB case2BTable case2BEntry61.1 = case2BEntry61.2 := case2PortLookupMem case2BKeysNodup case2PortBMem61
#print axioms case2PortBLookup61

theorem case2PortBMem62 : case2BEntry62 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_left _ case2PortBLocal62))
#print axioms case2PortBMem62

theorem case2PortBLookup62 : case2LookupB case2BTable case2BEntry62.1 = case2BEntry62.2 := case2PortLookupMem case2BKeysNodup case2PortBMem62
#print axioms case2PortBLookup62

theorem case2PortBMem63 : case2BEntry63 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_left _ case2PortBLocal63))
#print axioms case2PortBMem63

theorem case2PortBLookup63 : case2LookupB case2BTable case2BEntry63.1 = case2BEntry63.2 := case2PortLookupMem case2BKeysNodup case2PortBMem63
#print axioms case2PortBLookup63

theorem case2PortBMem64 : case2BEntry64 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_left _ case2PortBLocal64))
#print axioms case2PortBMem64

theorem case2PortBLookup64 : case2LookupB case2BTable case2BEntry64.1 = case2BEntry64.2 := case2PortLookupMem case2BKeysNodup case2PortBMem64
#print axioms case2PortBLookup64

theorem case2PortBMem65 : case2BEntry65 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_left _ case2PortBLocal65))
#print axioms case2PortBMem65

theorem case2PortBLookup65 : case2LookupB case2BTable case2BEntry65.1 = case2BEntry65.2 := case2PortLookupMem case2BKeysNodup case2PortBMem65
#print axioms case2PortBLookup65

theorem case2PortBMem66 : case2BEntry66 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_left _ case2PortBLocal66))
#print axioms case2PortBMem66

theorem case2PortBLookup66 : case2LookupB case2BTable case2BEntry66.1 = case2BEntry66.2 := case2PortLookupMem case2BKeysNodup case2PortBMem66
#print axioms case2PortBLookup66

theorem case2PortBMem67 : case2BEntry67 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_left _ case2PortBLocal67))
#print axioms case2PortBMem67

theorem case2PortBLookup67 : case2LookupB case2BTable case2BEntry67.1 = case2BEntry67.2 := case2PortLookupMem case2BKeysNodup case2PortBMem67
#print axioms case2PortBLookup67

theorem case2PortBMem68 : case2BEntry68 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_left _ case2PortBLocal68))
#print axioms case2PortBMem68

theorem case2PortBLookup68 : case2LookupB case2BTable case2BEntry68.1 = case2BEntry68.2 := case2PortLookupMem case2BKeysNodup case2PortBMem68
#print axioms case2PortBLookup68

theorem case2PortBMem69 : case2BEntry69 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_left _ case2PortBLocal69))
#print axioms case2PortBMem69

theorem case2PortBLookup69 : case2LookupB case2BTable case2BEntry69.1 = case2BEntry69.2 := case2PortLookupMem case2BKeysNodup case2PortBMem69
#print axioms case2PortBLookup69

theorem case2PortBMem70 : case2BEntry70 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_left _ case2PortBLocal70))
#print axioms case2PortBMem70

theorem case2PortBLookup70 : case2LookupB case2BTable case2BEntry70.1 = case2BEntry70.2 := case2PortLookupMem case2BKeysNodup case2PortBMem70
#print axioms case2PortBLookup70

theorem case2PortBMem71 : case2BEntry71 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_left _ case2PortBLocal71))
#print axioms case2PortBMem71

theorem case2PortBLookup71 : case2LookupB case2BTable case2BEntry71.1 = case2BEntry71.2 := case2PortLookupMem case2BKeysNodup case2PortBMem71
#print axioms case2PortBLookup71

theorem case2PortBMem72 : case2BEntry72 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_left _ case2PortBLocal72))
#print axioms case2PortBMem72

theorem case2PortBLookup72 : case2LookupB case2BTable case2BEntry72.1 = case2BEntry72.2 := case2PortLookupMem case2BKeysNodup case2PortBMem72
#print axioms case2PortBLookup72

theorem case2PortBMem73 : case2BEntry73 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_left _ case2PortBLocal73))
#print axioms case2PortBMem73

theorem case2PortBLookup73 : case2LookupB case2BTable case2BEntry73.1 = case2BEntry73.2 := case2PortLookupMem case2BKeysNodup case2PortBMem73
#print axioms case2PortBLookup73

theorem case2PortBMem74 : case2BEntry74 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_left _ case2PortBLocal74))
#print axioms case2PortBMem74

theorem case2PortBLookup74 : case2LookupB case2BTable case2BEntry74.1 = case2BEntry74.2 := case2PortLookupMem case2BKeysNodup case2PortBMem74
#print axioms case2PortBLookup74

theorem case2PortBMem75 : case2BEntry75 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_left _ case2PortBLocal75))
#print axioms case2PortBMem75

theorem case2PortBLookup75 : case2LookupB case2BTable case2BEntry75.1 = case2BEntry75.2 := case2PortLookupMem case2BKeysNodup case2PortBMem75
#print axioms case2PortBLookup75

theorem case2PortBMem76 : case2BEntry76 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_left _ case2PortBLocal76))
#print axioms case2PortBMem76

theorem case2PortBLookup76 : case2LookupB case2BTable case2BEntry76.1 = case2BEntry76.2 := case2PortLookupMem case2BKeysNodup case2PortBMem76
#print axioms case2PortBLookup76

theorem case2PortBMem77 : case2BEntry77 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_left _ case2PortBLocal77))
#print axioms case2PortBMem77

theorem case2PortBLookup77 : case2LookupB case2BTable case2BEntry77.1 = case2BEntry77.2 := case2PortLookupMem case2BKeysNodup case2PortBMem77
#print axioms case2PortBLookup77

theorem case2PortBMem78 : case2BEntry78 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_left _ case2PortBLocal78))
#print axioms case2PortBMem78

theorem case2PortBLookup78 : case2LookupB case2BTable case2BEntry78.1 = case2BEntry78.2 := case2PortLookupMem case2BKeysNodup case2PortBMem78
#print axioms case2PortBLookup78

theorem case2PortBMem79 : case2BEntry79 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_left _ case2PortBLocal79))
#print axioms case2PortBMem79

theorem case2PortBLookup79 : case2LookupB case2BTable case2BEntry79.1 = case2BEntry79.2 := case2PortLookupMem case2BKeysNodup case2PortBMem79
#print axioms case2PortBLookup79

theorem case2PortBMem80 : case2BEntry80 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_left _ case2PortBLocal80))
#print axioms case2PortBMem80

theorem case2PortBLookup80 : case2LookupB case2BTable case2BEntry80.1 = case2BEntry80.2 := case2PortLookupMem case2BKeysNodup case2PortBMem80
#print axioms case2PortBLookup80

theorem case2PortBMem81 : case2BEntry81 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_left _ case2PortBLocal81))
#print axioms case2PortBMem81

theorem case2PortBLookup81 : case2LookupB case2BTable case2BEntry81.1 = case2BEntry81.2 := case2PortLookupMem case2BKeysNodup case2PortBMem81
#print axioms case2PortBLookup81

theorem case2PortBMem82 : case2BEntry82 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_left _ case2PortBLocal82))
#print axioms case2PortBMem82

theorem case2PortBLookup82 : case2LookupB case2BTable case2BEntry82.1 = case2BEntry82.2 := case2PortLookupMem case2BKeysNodup case2PortBMem82
#print axioms case2PortBLookup82

theorem case2PortBMem83 : case2BEntry83 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_left _ case2PortBLocal83))
#print axioms case2PortBMem83

theorem case2PortBLookup83 : case2LookupB case2BTable case2BEntry83.1 = case2BEntry83.2 := case2PortLookupMem case2BKeysNodup case2PortBMem83
#print axioms case2PortBLookup83

theorem case2PortBMem84 : case2BEntry84 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_left _ case2PortBLocal84)))
#print axioms case2PortBMem84

theorem case2PortBLookup84 : case2LookupB case2BTable case2BEntry84.1 = case2BEntry84.2 := case2PortLookupMem case2BKeysNodup case2PortBMem84
#print axioms case2PortBLookup84

theorem case2PortBMem85 : case2BEntry85 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_left _ case2PortBLocal85)))
#print axioms case2PortBMem85

theorem case2PortBLookup85 : case2LookupB case2BTable case2BEntry85.1 = case2BEntry85.2 := case2PortLookupMem case2BKeysNodup case2PortBMem85
#print axioms case2PortBLookup85

theorem case2PortBMem86 : case2BEntry86 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_left _ case2PortBLocal86)))
#print axioms case2PortBMem86

theorem case2PortBLookup86 : case2LookupB case2BTable case2BEntry86.1 = case2BEntry86.2 := case2PortLookupMem case2BKeysNodup case2PortBMem86
#print axioms case2PortBLookup86

theorem case2PortBMem87 : case2BEntry87 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_left _ case2PortBLocal87)))
#print axioms case2PortBMem87

theorem case2PortBLookup87 : case2LookupB case2BTable case2BEntry87.1 = case2BEntry87.2 := case2PortLookupMem case2BKeysNodup case2PortBMem87
#print axioms case2PortBLookup87

theorem case2PortBMem88 : case2BEntry88 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_left _ case2PortBLocal88)))
#print axioms case2PortBMem88

theorem case2PortBLookup88 : case2LookupB case2BTable case2BEntry88.1 = case2BEntry88.2 := case2PortLookupMem case2BKeysNodup case2PortBMem88
#print axioms case2PortBLookup88

theorem case2PortBMem89 : case2BEntry89 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_left _ case2PortBLocal89)))
#print axioms case2PortBMem89

theorem case2PortBLookup89 : case2LookupB case2BTable case2BEntry89.1 = case2BEntry89.2 := case2PortLookupMem case2BKeysNodup case2PortBMem89
#print axioms case2PortBLookup89

theorem case2PortBMem90 : case2BEntry90 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_left _ case2PortBLocal90)))
#print axioms case2PortBMem90

theorem case2PortBLookup90 : case2LookupB case2BTable case2BEntry90.1 = case2BEntry90.2 := case2PortLookupMem case2BKeysNodup case2PortBMem90
#print axioms case2PortBLookup90

theorem case2PortBMem91 : case2BEntry91 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_left _ case2PortBLocal91)))
#print axioms case2PortBMem91

theorem case2PortBLookup91 : case2LookupB case2BTable case2BEntry91.1 = case2BEntry91.2 := case2PortLookupMem case2BKeysNodup case2PortBMem91
#print axioms case2PortBLookup91

theorem case2PortBMem92 : case2BEntry92 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_left _ case2PortBLocal92)))
#print axioms case2PortBMem92

theorem case2PortBLookup92 : case2LookupB case2BTable case2BEntry92.1 = case2BEntry92.2 := case2PortLookupMem case2BKeysNodup case2PortBMem92
#print axioms case2PortBLookup92

theorem case2PortBMem93 : case2BEntry93 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_left _ case2PortBLocal93)))
#print axioms case2PortBMem93

theorem case2PortBLookup93 : case2LookupB case2BTable case2BEntry93.1 = case2BEntry93.2 := case2PortLookupMem case2BKeysNodup case2PortBMem93
#print axioms case2PortBLookup93

theorem case2PortBMem94 : case2BEntry94 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_left _ case2PortBLocal94)))
#print axioms case2PortBMem94

theorem case2PortBLookup94 : case2LookupB case2BTable case2BEntry94.1 = case2BEntry94.2 := case2PortLookupMem case2BKeysNodup case2PortBMem94
#print axioms case2PortBLookup94

theorem case2PortBMem95 : case2BEntry95 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_left _ case2PortBLocal95)))
#print axioms case2PortBMem95

theorem case2PortBLookup95 : case2LookupB case2BTable case2BEntry95.1 = case2BEntry95.2 := case2PortLookupMem case2BKeysNodup case2PortBMem95
#print axioms case2PortBLookup95

theorem case2PortBMem96 : case2BEntry96 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_left _ case2PortBLocal96)))
#print axioms case2PortBMem96

theorem case2PortBLookup96 : case2LookupB case2BTable case2BEntry96.1 = case2BEntry96.2 := case2PortLookupMem case2BKeysNodup case2PortBMem96
#print axioms case2PortBLookup96

theorem case2PortBMem97 : case2BEntry97 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_left _ case2PortBLocal97)))
#print axioms case2PortBMem97

theorem case2PortBLookup97 : case2LookupB case2BTable case2BEntry97.1 = case2BEntry97.2 := case2PortLookupMem case2BKeysNodup case2PortBMem97
#print axioms case2PortBLookup97

theorem case2PortBMem98 : case2BEntry98 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_left _ case2PortBLocal98)))
#print axioms case2PortBMem98

theorem case2PortBLookup98 : case2LookupB case2BTable case2BEntry98.1 = case2BEntry98.2 := case2PortLookupMem case2BKeysNodup case2PortBMem98
#print axioms case2PortBLookup98

theorem case2PortBMem99 : case2BEntry99 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_left _ case2PortBLocal99)))
#print axioms case2PortBMem99

theorem case2PortBLookup99 : case2LookupB case2BTable case2BEntry99.1 = case2BEntry99.2 := case2PortLookupMem case2BKeysNodup case2PortBMem99
#print axioms case2PortBLookup99

theorem case2PortBMem100 : case2BEntry100 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_left _ case2PortBLocal100)))
#print axioms case2PortBMem100

theorem case2PortBLookup100 : case2LookupB case2BTable case2BEntry100.1 = case2BEntry100.2 := case2PortLookupMem case2BKeysNodup case2PortBMem100
#print axioms case2PortBLookup100

theorem case2PortBMem101 : case2BEntry101 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_left _ case2PortBLocal101)))
#print axioms case2PortBMem101

theorem case2PortBLookup101 : case2LookupB case2BTable case2BEntry101.1 = case2BEntry101.2 := case2PortLookupMem case2BKeysNodup case2PortBMem101
#print axioms case2PortBLookup101

theorem case2PortBMem102 : case2BEntry102 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_left _ case2PortBLocal102)))
#print axioms case2PortBMem102

theorem case2PortBLookup102 : case2LookupB case2BTable case2BEntry102.1 = case2BEntry102.2 := case2PortLookupMem case2BKeysNodup case2PortBMem102
#print axioms case2PortBLookup102

theorem case2PortBMem103 : case2BEntry103 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_left _ case2PortBLocal103)))
#print axioms case2PortBMem103

theorem case2PortBLookup103 : case2LookupB case2BTable case2BEntry103.1 = case2BEntry103.2 := case2PortLookupMem case2BKeysNodup case2PortBMem103
#print axioms case2PortBLookup103

theorem case2PortBMem104 : case2BEntry104 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_left _ case2PortBLocal104)))
#print axioms case2PortBMem104

theorem case2PortBLookup104 : case2LookupB case2BTable case2BEntry104.1 = case2BEntry104.2 := case2PortLookupMem case2BKeysNodup case2PortBMem104
#print axioms case2PortBLookup104

theorem case2PortBMem105 : case2BEntry105 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_left _ case2PortBLocal105)))
#print axioms case2PortBMem105

theorem case2PortBLookup105 : case2LookupB case2BTable case2BEntry105.1 = case2BEntry105.2 := case2PortLookupMem case2BKeysNodup case2PortBMem105
#print axioms case2PortBLookup105

theorem case2PortBMem106 : case2BEntry106 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_left _ case2PortBLocal106)))
#print axioms case2PortBMem106

theorem case2PortBLookup106 : case2LookupB case2BTable case2BEntry106.1 = case2BEntry106.2 := case2PortLookupMem case2BKeysNodup case2PortBMem106
#print axioms case2PortBLookup106

theorem case2PortBMem107 : case2BEntry107 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_left _ case2PortBLocal107)))
#print axioms case2PortBMem107

theorem case2PortBLookup107 : case2LookupB case2BTable case2BEntry107.1 = case2BEntry107.2 := case2PortLookupMem case2BKeysNodup case2PortBMem107
#print axioms case2PortBLookup107

theorem case2PortBMem108 : case2BEntry108 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_left _ case2PortBLocal108)))
#print axioms case2PortBMem108

theorem case2PortBLookup108 : case2LookupB case2BTable case2BEntry108.1 = case2BEntry108.2 := case2PortLookupMem case2BKeysNodup case2PortBMem108
#print axioms case2PortBLookup108

theorem case2PortBMem109 : case2BEntry109 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_left _ case2PortBLocal109)))
#print axioms case2PortBMem109

theorem case2PortBLookup109 : case2LookupB case2BTable case2BEntry109.1 = case2BEntry109.2 := case2PortLookupMem case2BKeysNodup case2PortBMem109
#print axioms case2PortBLookup109

theorem case2PortBMem110 : case2BEntry110 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_left _ case2PortBLocal110)))
#print axioms case2PortBMem110

theorem case2PortBLookup110 : case2LookupB case2BTable case2BEntry110.1 = case2BEntry110.2 := case2PortLookupMem case2BKeysNodup case2PortBMem110
#print axioms case2PortBLookup110

theorem case2PortBMem111 : case2BEntry111 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_left _ case2PortBLocal111)))
#print axioms case2PortBMem111

theorem case2PortBLookup111 : case2LookupB case2BTable case2BEntry111.1 = case2BEntry111.2 := case2PortLookupMem case2BKeysNodup case2PortBMem111
#print axioms case2PortBLookup111

theorem case2PortBMem112 : case2BEntry112 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_left _ case2PortBLocal112))))
#print axioms case2PortBMem112

theorem case2PortBLookup112 : case2LookupB case2BTable case2BEntry112.1 = case2BEntry112.2 := case2PortLookupMem case2BKeysNodup case2PortBMem112
#print axioms case2PortBLookup112

theorem case2PortBMem113 : case2BEntry113 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_left _ case2PortBLocal113))))
#print axioms case2PortBMem113

theorem case2PortBLookup113 : case2LookupB case2BTable case2BEntry113.1 = case2BEntry113.2 := case2PortLookupMem case2BKeysNodup case2PortBMem113
#print axioms case2PortBLookup113

theorem case2PortBMem114 : case2BEntry114 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_left _ case2PortBLocal114))))
#print axioms case2PortBMem114

theorem case2PortBLookup114 : case2LookupB case2BTable case2BEntry114.1 = case2BEntry114.2 := case2PortLookupMem case2BKeysNodup case2PortBMem114
#print axioms case2PortBLookup114

theorem case2PortBMem115 : case2BEntry115 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_left _ case2PortBLocal115))))
#print axioms case2PortBMem115

theorem case2PortBLookup115 : case2LookupB case2BTable case2BEntry115.1 = case2BEntry115.2 := case2PortLookupMem case2BKeysNodup case2PortBMem115
#print axioms case2PortBLookup115

theorem case2PortBMem116 : case2BEntry116 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_left _ case2PortBLocal116))))
#print axioms case2PortBMem116

theorem case2PortBLookup116 : case2LookupB case2BTable case2BEntry116.1 = case2BEntry116.2 := case2PortLookupMem case2BKeysNodup case2PortBMem116
#print axioms case2PortBLookup116

theorem case2PortBMem117 : case2BEntry117 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_left _ case2PortBLocal117))))
#print axioms case2PortBMem117

theorem case2PortBLookup117 : case2LookupB case2BTable case2BEntry117.1 = case2BEntry117.2 := case2PortLookupMem case2BKeysNodup case2PortBMem117
#print axioms case2PortBLookup117

theorem case2PortBMem118 : case2BEntry118 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_left _ case2PortBLocal118))))
#print axioms case2PortBMem118

theorem case2PortBLookup118 : case2LookupB case2BTable case2BEntry118.1 = case2BEntry118.2 := case2PortLookupMem case2BKeysNodup case2PortBMem118
#print axioms case2PortBLookup118

theorem case2PortBMem119 : case2BEntry119 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_left _ case2PortBLocal119))))
#print axioms case2PortBMem119

theorem case2PortBLookup119 : case2LookupB case2BTable case2BEntry119.1 = case2BEntry119.2 := case2PortLookupMem case2BKeysNodup case2PortBMem119
#print axioms case2PortBLookup119

theorem case2PortBMem120 : case2BEntry120 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_left _ case2PortBLocal120))))
#print axioms case2PortBMem120

theorem case2PortBLookup120 : case2LookupB case2BTable case2BEntry120.1 = case2BEntry120.2 := case2PortLookupMem case2BKeysNodup case2PortBMem120
#print axioms case2PortBLookup120

theorem case2PortBMem121 : case2BEntry121 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_left _ case2PortBLocal121))))
#print axioms case2PortBMem121

theorem case2PortBLookup121 : case2LookupB case2BTable case2BEntry121.1 = case2BEntry121.2 := case2PortLookupMem case2BKeysNodup case2PortBMem121
#print axioms case2PortBLookup121

theorem case2PortBMem122 : case2BEntry122 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_left _ case2PortBLocal122))))
#print axioms case2PortBMem122

theorem case2PortBLookup122 : case2LookupB case2BTable case2BEntry122.1 = case2BEntry122.2 := case2PortLookupMem case2BKeysNodup case2PortBMem122
#print axioms case2PortBLookup122

theorem case2PortBMem123 : case2BEntry123 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_left _ case2PortBLocal123))))
#print axioms case2PortBMem123

theorem case2PortBLookup123 : case2LookupB case2BTable case2BEntry123.1 = case2BEntry123.2 := case2PortLookupMem case2BKeysNodup case2PortBMem123
#print axioms case2PortBLookup123

theorem case2PortBMem124 : case2BEntry124 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_left _ case2PortBLocal124))))
#print axioms case2PortBMem124

theorem case2PortBLookup124 : case2LookupB case2BTable case2BEntry124.1 = case2BEntry124.2 := case2PortLookupMem case2BKeysNodup case2PortBMem124
#print axioms case2PortBLookup124

theorem case2PortBMem125 : case2BEntry125 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_left _ case2PortBLocal125))))
#print axioms case2PortBMem125

theorem case2PortBLookup125 : case2LookupB case2BTable case2BEntry125.1 = case2BEntry125.2 := case2PortLookupMem case2BKeysNodup case2PortBMem125
#print axioms case2PortBLookup125

theorem case2PortBMem126 : case2BEntry126 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_left _ case2PortBLocal126))))
#print axioms case2PortBMem126

theorem case2PortBLookup126 : case2LookupB case2BTable case2BEntry126.1 = case2BEntry126.2 := case2PortLookupMem case2BKeysNodup case2PortBMem126
#print axioms case2PortBLookup126

theorem case2PortBMem127 : case2BEntry127 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_left _ case2PortBLocal127))))
#print axioms case2PortBMem127

theorem case2PortBLookup127 : case2LookupB case2BTable case2BEntry127.1 = case2BEntry127.2 := case2PortLookupMem case2BKeysNodup case2PortBMem127
#print axioms case2PortBLookup127

theorem case2PortBMem128 : case2BEntry128 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_left _ case2PortBLocal128))))
#print axioms case2PortBMem128

theorem case2PortBLookup128 : case2LookupB case2BTable case2BEntry128.1 = case2BEntry128.2 := case2PortLookupMem case2BKeysNodup case2PortBMem128
#print axioms case2PortBLookup128

theorem case2PortBMem129 : case2BEntry129 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_left _ case2PortBLocal129))))
#print axioms case2PortBMem129

theorem case2PortBLookup129 : case2LookupB case2BTable case2BEntry129.1 = case2BEntry129.2 := case2PortLookupMem case2BKeysNodup case2PortBMem129
#print axioms case2PortBLookup129

theorem case2PortBMem130 : case2BEntry130 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_left _ case2PortBLocal130))))
#print axioms case2PortBMem130

theorem case2PortBLookup130 : case2LookupB case2BTable case2BEntry130.1 = case2BEntry130.2 := case2PortLookupMem case2BKeysNodup case2PortBMem130
#print axioms case2PortBLookup130

theorem case2PortBMem131 : case2BEntry131 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_left _ case2PortBLocal131))))
#print axioms case2PortBMem131

theorem case2PortBLookup131 : case2LookupB case2BTable case2BEntry131.1 = case2BEntry131.2 := case2PortLookupMem case2BKeysNodup case2PortBMem131
#print axioms case2PortBLookup131

theorem case2PortBMem132 : case2BEntry132 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_left _ case2PortBLocal132))))
#print axioms case2PortBMem132

theorem case2PortBLookup132 : case2LookupB case2BTable case2BEntry132.1 = case2BEntry132.2 := case2PortLookupMem case2BKeysNodup case2PortBMem132
#print axioms case2PortBLookup132

theorem case2PortBMem133 : case2BEntry133 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_left _ case2PortBLocal133))))
#print axioms case2PortBMem133

theorem case2PortBLookup133 : case2LookupB case2BTable case2BEntry133.1 = case2BEntry133.2 := case2PortLookupMem case2BKeysNodup case2PortBMem133
#print axioms case2PortBLookup133

theorem case2PortBMem134 : case2BEntry134 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_left _ case2PortBLocal134))))
#print axioms case2PortBMem134

theorem case2PortBLookup134 : case2LookupB case2BTable case2BEntry134.1 = case2BEntry134.2 := case2PortLookupMem case2BKeysNodup case2PortBMem134
#print axioms case2PortBLookup134

theorem case2PortBMem135 : case2BEntry135 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_left _ case2PortBLocal135))))
#print axioms case2PortBMem135

theorem case2PortBLookup135 : case2LookupB case2BTable case2BEntry135.1 = case2BEntry135.2 := case2PortLookupMem case2BKeysNodup case2PortBMem135
#print axioms case2PortBLookup135

theorem case2PortBMem136 : case2BEntry136 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_left _ case2PortBLocal136))))
#print axioms case2PortBMem136

theorem case2PortBLookup136 : case2LookupB case2BTable case2BEntry136.1 = case2BEntry136.2 := case2PortLookupMem case2BKeysNodup case2PortBMem136
#print axioms case2PortBLookup136

theorem case2PortBMem137 : case2BEntry137 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_left _ case2PortBLocal137))))
#print axioms case2PortBMem137

theorem case2PortBLookup137 : case2LookupB case2BTable case2BEntry137.1 = case2BEntry137.2 := case2PortLookupMem case2BKeysNodup case2PortBMem137
#print axioms case2PortBLookup137

theorem case2PortBMem138 : case2BEntry138 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_left _ case2PortBLocal138))))
#print axioms case2PortBMem138

theorem case2PortBLookup138 : case2LookupB case2BTable case2BEntry138.1 = case2BEntry138.2 := case2PortLookupMem case2BKeysNodup case2PortBMem138
#print axioms case2PortBLookup138

theorem case2PortBMem139 : case2BEntry139 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_left _ case2PortBLocal139))))
#print axioms case2PortBMem139

theorem case2PortBLookup139 : case2LookupB case2BTable case2BEntry139.1 = case2BEntry139.2 := case2PortLookupMem case2BKeysNodup case2PortBMem139
#print axioms case2PortBLookup139

theorem case2PortBMem140 : case2BEntry140 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_left _ case2PortBLocal140)))))
#print axioms case2PortBMem140

theorem case2PortBLookup140 : case2LookupB case2BTable case2BEntry140.1 = case2BEntry140.2 := case2PortLookupMem case2BKeysNodup case2PortBMem140
#print axioms case2PortBLookup140

theorem case2PortBMem141 : case2BEntry141 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_left _ case2PortBLocal141)))))
#print axioms case2PortBMem141

theorem case2PortBLookup141 : case2LookupB case2BTable case2BEntry141.1 = case2BEntry141.2 := case2PortLookupMem case2BKeysNodup case2PortBMem141
#print axioms case2PortBLookup141

theorem case2PortBMem142 : case2BEntry142 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_left _ case2PortBLocal142)))))
#print axioms case2PortBMem142

theorem case2PortBLookup142 : case2LookupB case2BTable case2BEntry142.1 = case2BEntry142.2 := case2PortLookupMem case2BKeysNodup case2PortBMem142
#print axioms case2PortBLookup142

theorem case2PortBMem143 : case2BEntry143 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_left _ case2PortBLocal143)))))
#print axioms case2PortBMem143

theorem case2PortBLookup143 : case2LookupB case2BTable case2BEntry143.1 = case2BEntry143.2 := case2PortLookupMem case2BKeysNodup case2PortBMem143
#print axioms case2PortBLookup143

theorem case2PortBMem144 : case2BEntry144 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_left _ case2PortBLocal144)))))
#print axioms case2PortBMem144

theorem case2PortBLookup144 : case2LookupB case2BTable case2BEntry144.1 = case2BEntry144.2 := case2PortLookupMem case2BKeysNodup case2PortBMem144
#print axioms case2PortBLookup144

theorem case2PortBMem145 : case2BEntry145 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_left _ case2PortBLocal145)))))
#print axioms case2PortBMem145

theorem case2PortBLookup145 : case2LookupB case2BTable case2BEntry145.1 = case2BEntry145.2 := case2PortLookupMem case2BKeysNodup case2PortBMem145
#print axioms case2PortBLookup145

theorem case2PortBMem146 : case2BEntry146 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_left _ case2PortBLocal146)))))
#print axioms case2PortBMem146

theorem case2PortBLookup146 : case2LookupB case2BTable case2BEntry146.1 = case2BEntry146.2 := case2PortLookupMem case2BKeysNodup case2PortBMem146
#print axioms case2PortBLookup146

theorem case2PortBMem147 : case2BEntry147 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_left _ case2PortBLocal147)))))
#print axioms case2PortBMem147

theorem case2PortBLookup147 : case2LookupB case2BTable case2BEntry147.1 = case2BEntry147.2 := case2PortLookupMem case2BKeysNodup case2PortBMem147
#print axioms case2PortBLookup147

theorem case2PortBMem148 : case2BEntry148 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_left _ case2PortBLocal148)))))
#print axioms case2PortBMem148

theorem case2PortBLookup148 : case2LookupB case2BTable case2BEntry148.1 = case2BEntry148.2 := case2PortLookupMem case2BKeysNodup case2PortBMem148
#print axioms case2PortBLookup148

theorem case2PortBMem149 : case2BEntry149 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_left _ case2PortBLocal149)))))
#print axioms case2PortBMem149

theorem case2PortBLookup149 : case2LookupB case2BTable case2BEntry149.1 = case2BEntry149.2 := case2PortLookupMem case2BKeysNodup case2PortBMem149
#print axioms case2PortBLookup149

theorem case2PortBMem150 : case2BEntry150 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_left _ case2PortBLocal150)))))
#print axioms case2PortBMem150

theorem case2PortBLookup150 : case2LookupB case2BTable case2BEntry150.1 = case2BEntry150.2 := case2PortLookupMem case2BKeysNodup case2PortBMem150
#print axioms case2PortBLookup150

theorem case2PortBMem151 : case2BEntry151 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_left _ case2PortBLocal151)))))
#print axioms case2PortBMem151

theorem case2PortBLookup151 : case2LookupB case2BTable case2BEntry151.1 = case2BEntry151.2 := case2PortLookupMem case2BKeysNodup case2PortBMem151
#print axioms case2PortBLookup151

theorem case2PortBMem152 : case2BEntry152 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_left _ case2PortBLocal152)))))
#print axioms case2PortBMem152

theorem case2PortBLookup152 : case2LookupB case2BTable case2BEntry152.1 = case2BEntry152.2 := case2PortLookupMem case2BKeysNodup case2PortBMem152
#print axioms case2PortBLookup152

theorem case2PortBMem153 : case2BEntry153 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_left _ case2PortBLocal153)))))
#print axioms case2PortBMem153

theorem case2PortBLookup153 : case2LookupB case2BTable case2BEntry153.1 = case2BEntry153.2 := case2PortLookupMem case2BKeysNodup case2PortBMem153
#print axioms case2PortBLookup153

theorem case2PortBMem154 : case2BEntry154 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_left _ case2PortBLocal154)))))
#print axioms case2PortBMem154

theorem case2PortBLookup154 : case2LookupB case2BTable case2BEntry154.1 = case2BEntry154.2 := case2PortLookupMem case2BKeysNodup case2PortBMem154
#print axioms case2PortBLookup154

theorem case2PortBMem155 : case2BEntry155 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_left _ case2PortBLocal155)))))
#print axioms case2PortBMem155

theorem case2PortBLookup155 : case2LookupB case2BTable case2BEntry155.1 = case2BEntry155.2 := case2PortLookupMem case2BKeysNodup case2PortBMem155
#print axioms case2PortBLookup155

theorem case2PortBMem156 : case2BEntry156 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_left _ case2PortBLocal156)))))
#print axioms case2PortBMem156

theorem case2PortBLookup156 : case2LookupB case2BTable case2BEntry156.1 = case2BEntry156.2 := case2PortLookupMem case2BKeysNodup case2PortBMem156
#print axioms case2PortBLookup156

theorem case2PortBMem157 : case2BEntry157 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_left _ case2PortBLocal157)))))
#print axioms case2PortBMem157

theorem case2PortBLookup157 : case2LookupB case2BTable case2BEntry157.1 = case2BEntry157.2 := case2PortLookupMem case2BKeysNodup case2PortBMem157
#print axioms case2PortBLookup157

theorem case2PortBMem158 : case2BEntry158 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_left _ case2PortBLocal158)))))
#print axioms case2PortBMem158

theorem case2PortBLookup158 : case2LookupB case2BTable case2BEntry158.1 = case2BEntry158.2 := case2PortLookupMem case2BKeysNodup case2PortBMem158
#print axioms case2PortBLookup158

theorem case2PortBMem159 : case2BEntry159 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_left _ case2PortBLocal159)))))
#print axioms case2PortBMem159

theorem case2PortBLookup159 : case2LookupB case2BTable case2BEntry159.1 = case2BEntry159.2 := case2PortLookupMem case2BKeysNodup case2PortBMem159
#print axioms case2PortBLookup159

theorem case2PortBMem160 : case2BEntry160 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_left _ case2PortBLocal160)))))
#print axioms case2PortBMem160

theorem case2PortBLookup160 : case2LookupB case2BTable case2BEntry160.1 = case2BEntry160.2 := case2PortLookupMem case2BKeysNodup case2PortBMem160
#print axioms case2PortBLookup160

theorem case2PortBMem161 : case2BEntry161 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_left _ case2PortBLocal161)))))
#print axioms case2PortBMem161

theorem case2PortBLookup161 : case2LookupB case2BTable case2BEntry161.1 = case2BEntry161.2 := case2PortLookupMem case2BKeysNodup case2PortBMem161
#print axioms case2PortBLookup161

theorem case2PortBMem162 : case2BEntry162 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_left _ case2PortBLocal162)))))
#print axioms case2PortBMem162

theorem case2PortBLookup162 : case2LookupB case2BTable case2BEntry162.1 = case2BEntry162.2 := case2PortLookupMem case2BKeysNodup case2PortBMem162
#print axioms case2PortBLookup162

theorem case2PortBMem163 : case2BEntry163 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_left _ case2PortBLocal163)))))
#print axioms case2PortBMem163

theorem case2PortBLookup163 : case2LookupB case2BTable case2BEntry163.1 = case2BEntry163.2 := case2PortLookupMem case2BKeysNodup case2PortBMem163
#print axioms case2PortBLookup163

theorem case2PortBMem164 : case2BEntry164 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_left _ case2PortBLocal164)))))
#print axioms case2PortBMem164

theorem case2PortBLookup164 : case2LookupB case2BTable case2BEntry164.1 = case2BEntry164.2 := case2PortLookupMem case2BKeysNodup case2PortBMem164
#print axioms case2PortBLookup164

theorem case2PortBMem165 : case2BEntry165 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_left _ case2PortBLocal165)))))
#print axioms case2PortBMem165

theorem case2PortBLookup165 : case2LookupB case2BTable case2BEntry165.1 = case2BEntry165.2 := case2PortLookupMem case2BKeysNodup case2PortBMem165
#print axioms case2PortBLookup165

theorem case2PortBMem166 : case2BEntry166 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_left _ case2PortBLocal166)))))
#print axioms case2PortBMem166

theorem case2PortBLookup166 : case2LookupB case2BTable case2BEntry166.1 = case2BEntry166.2 := case2PortLookupMem case2BKeysNodup case2PortBMem166
#print axioms case2PortBLookup166

theorem case2PortBMem167 : case2BEntry167 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_left _ case2PortBLocal167)))))
#print axioms case2PortBMem167

theorem case2PortBLookup167 : case2LookupB case2BTable case2BEntry167.1 = case2BEntry167.2 := case2PortLookupMem case2BKeysNodup case2PortBMem167
#print axioms case2PortBLookup167

theorem case2PortBMem168 : case2BEntry168 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_left _ case2PortBLocal168))))))
#print axioms case2PortBMem168

theorem case2PortBLookup168 : case2LookupB case2BTable case2BEntry168.1 = case2BEntry168.2 := case2PortLookupMem case2BKeysNodup case2PortBMem168
#print axioms case2PortBLookup168

theorem case2PortBMem169 : case2BEntry169 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_left _ case2PortBLocal169))))))
#print axioms case2PortBMem169

theorem case2PortBLookup169 : case2LookupB case2BTable case2BEntry169.1 = case2BEntry169.2 := case2PortLookupMem case2BKeysNodup case2PortBMem169
#print axioms case2PortBLookup169

theorem case2PortBMem170 : case2BEntry170 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_left _ case2PortBLocal170))))))
#print axioms case2PortBMem170

theorem case2PortBLookup170 : case2LookupB case2BTable case2BEntry170.1 = case2BEntry170.2 := case2PortLookupMem case2BKeysNodup case2PortBMem170
#print axioms case2PortBLookup170

theorem case2PortBMem171 : case2BEntry171 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_left _ case2PortBLocal171))))))
#print axioms case2PortBMem171

theorem case2PortBLookup171 : case2LookupB case2BTable case2BEntry171.1 = case2BEntry171.2 := case2PortLookupMem case2BKeysNodup case2PortBMem171
#print axioms case2PortBLookup171

theorem case2PortBMem172 : case2BEntry172 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_left _ case2PortBLocal172))))))
#print axioms case2PortBMem172

theorem case2PortBLookup172 : case2LookupB case2BTable case2BEntry172.1 = case2BEntry172.2 := case2PortLookupMem case2BKeysNodup case2PortBMem172
#print axioms case2PortBLookup172

theorem case2PortBMem173 : case2BEntry173 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_left _ case2PortBLocal173))))))
#print axioms case2PortBMem173

theorem case2PortBLookup173 : case2LookupB case2BTable case2BEntry173.1 = case2BEntry173.2 := case2PortLookupMem case2BKeysNodup case2PortBMem173
#print axioms case2PortBLookup173

theorem case2PortBMem174 : case2BEntry174 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_left _ case2PortBLocal174))))))
#print axioms case2PortBMem174

theorem case2PortBLookup174 : case2LookupB case2BTable case2BEntry174.1 = case2BEntry174.2 := case2PortLookupMem case2BKeysNodup case2PortBMem174
#print axioms case2PortBLookup174

theorem case2PortBMem175 : case2BEntry175 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_left _ case2PortBLocal175))))))
#print axioms case2PortBMem175

theorem case2PortBLookup175 : case2LookupB case2BTable case2BEntry175.1 = case2BEntry175.2 := case2PortLookupMem case2BKeysNodup case2PortBMem175
#print axioms case2PortBLookup175

theorem case2PortBMem176 : case2BEntry176 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_left _ case2PortBLocal176))))))
#print axioms case2PortBMem176

theorem case2PortBLookup176 : case2LookupB case2BTable case2BEntry176.1 = case2BEntry176.2 := case2PortLookupMem case2BKeysNodup case2PortBMem176
#print axioms case2PortBLookup176

theorem case2PortBMem177 : case2BEntry177 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_left _ case2PortBLocal177))))))
#print axioms case2PortBMem177

theorem case2PortBLookup177 : case2LookupB case2BTable case2BEntry177.1 = case2BEntry177.2 := case2PortLookupMem case2BKeysNodup case2PortBMem177
#print axioms case2PortBLookup177

theorem case2PortBMem178 : case2BEntry178 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_left _ case2PortBLocal178))))))
#print axioms case2PortBMem178

theorem case2PortBLookup178 : case2LookupB case2BTable case2BEntry178.1 = case2BEntry178.2 := case2PortLookupMem case2BKeysNodup case2PortBMem178
#print axioms case2PortBLookup178

theorem case2PortBMem179 : case2BEntry179 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_left _ case2PortBLocal179))))))
#print axioms case2PortBMem179

theorem case2PortBLookup179 : case2LookupB case2BTable case2BEntry179.1 = case2BEntry179.2 := case2PortLookupMem case2BKeysNodup case2PortBMem179
#print axioms case2PortBLookup179

theorem case2PortBMem180 : case2BEntry180 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_left _ case2PortBLocal180))))))
#print axioms case2PortBMem180

theorem case2PortBLookup180 : case2LookupB case2BTable case2BEntry180.1 = case2BEntry180.2 := case2PortLookupMem case2BKeysNodup case2PortBMem180
#print axioms case2PortBLookup180

theorem case2PortBMem181 : case2BEntry181 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_left _ case2PortBLocal181))))))
#print axioms case2PortBMem181

theorem case2PortBLookup181 : case2LookupB case2BTable case2BEntry181.1 = case2BEntry181.2 := case2PortLookupMem case2BKeysNodup case2PortBMem181
#print axioms case2PortBLookup181

theorem case2PortBMem182 : case2BEntry182 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_left _ case2PortBLocal182))))))
#print axioms case2PortBMem182

theorem case2PortBLookup182 : case2LookupB case2BTable case2BEntry182.1 = case2BEntry182.2 := case2PortLookupMem case2BKeysNodup case2PortBMem182
#print axioms case2PortBLookup182

theorem case2PortBMem183 : case2BEntry183 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_left _ case2PortBLocal183))))))
#print axioms case2PortBMem183

theorem case2PortBLookup183 : case2LookupB case2BTable case2BEntry183.1 = case2BEntry183.2 := case2PortLookupMem case2BKeysNodup case2PortBMem183
#print axioms case2PortBLookup183

theorem case2PortBMem184 : case2BEntry184 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_left _ case2PortBLocal184))))))
#print axioms case2PortBMem184

theorem case2PortBLookup184 : case2LookupB case2BTable case2BEntry184.1 = case2BEntry184.2 := case2PortLookupMem case2BKeysNodup case2PortBMem184
#print axioms case2PortBLookup184

theorem case2PortBMem185 : case2BEntry185 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_left _ case2PortBLocal185))))))
#print axioms case2PortBMem185

theorem case2PortBLookup185 : case2LookupB case2BTable case2BEntry185.1 = case2BEntry185.2 := case2PortLookupMem case2BKeysNodup case2PortBMem185
#print axioms case2PortBLookup185

theorem case2PortBMem186 : case2BEntry186 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_left _ case2PortBLocal186))))))
#print axioms case2PortBMem186

theorem case2PortBLookup186 : case2LookupB case2BTable case2BEntry186.1 = case2BEntry186.2 := case2PortLookupMem case2BKeysNodup case2PortBMem186
#print axioms case2PortBLookup186

theorem case2PortBMem187 : case2BEntry187 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_left _ case2PortBLocal187))))))
#print axioms case2PortBMem187

theorem case2PortBLookup187 : case2LookupB case2BTable case2BEntry187.1 = case2BEntry187.2 := case2PortLookupMem case2BKeysNodup case2PortBMem187
#print axioms case2PortBLookup187

theorem case2PortBMem188 : case2BEntry188 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_left _ case2PortBLocal188))))))
#print axioms case2PortBMem188

theorem case2PortBLookup188 : case2LookupB case2BTable case2BEntry188.1 = case2BEntry188.2 := case2PortLookupMem case2BKeysNodup case2PortBMem188
#print axioms case2PortBLookup188

theorem case2PortBMem189 : case2BEntry189 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_left _ case2PortBLocal189))))))
#print axioms case2PortBMem189

theorem case2PortBLookup189 : case2LookupB case2BTable case2BEntry189.1 = case2BEntry189.2 := case2PortLookupMem case2BKeysNodup case2PortBMem189
#print axioms case2PortBLookup189

theorem case2PortBMem190 : case2BEntry190 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_left _ case2PortBLocal190))))))
#print axioms case2PortBMem190

theorem case2PortBLookup190 : case2LookupB case2BTable case2BEntry190.1 = case2BEntry190.2 := case2PortLookupMem case2BKeysNodup case2PortBMem190
#print axioms case2PortBLookup190

theorem case2PortBMem191 : case2BEntry191 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_left _ case2PortBLocal191))))))
#print axioms case2PortBMem191

theorem case2PortBLookup191 : case2LookupB case2BTable case2BEntry191.1 = case2BEntry191.2 := case2PortLookupMem case2BKeysNodup case2PortBMem191
#print axioms case2PortBLookup191

theorem case2PortBMem192 : case2BEntry192 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_left _ case2PortBLocal192))))))
#print axioms case2PortBMem192

theorem case2PortBLookup192 : case2LookupB case2BTable case2BEntry192.1 = case2BEntry192.2 := case2PortLookupMem case2BKeysNodup case2PortBMem192
#print axioms case2PortBLookup192

theorem case2PortBMem193 : case2BEntry193 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_left _ case2PortBLocal193))))))
#print axioms case2PortBMem193

theorem case2PortBLookup193 : case2LookupB case2BTable case2BEntry193.1 = case2BEntry193.2 := case2PortLookupMem case2BKeysNodup case2PortBMem193
#print axioms case2PortBLookup193

theorem case2PortBMem194 : case2BEntry194 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_left _ case2PortBLocal194))))))
#print axioms case2PortBMem194

theorem case2PortBLookup194 : case2LookupB case2BTable case2BEntry194.1 = case2BEntry194.2 := case2PortLookupMem case2BKeysNodup case2PortBMem194
#print axioms case2PortBLookup194

theorem case2PortBMem195 : case2BEntry195 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_left _ case2PortBLocal195))))))
#print axioms case2PortBMem195

theorem case2PortBLookup195 : case2LookupB case2BTable case2BEntry195.1 = case2BEntry195.2 := case2PortLookupMem case2BKeysNodup case2PortBMem195
#print axioms case2PortBLookup195

theorem case2PortBMem196 : case2BEntry196 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_right case2BPart6 (List.mem_append_left _ case2PortBLocal196)))))))
#print axioms case2PortBMem196

theorem case2PortBLookup196 : case2LookupB case2BTable case2BEntry196.1 = case2BEntry196.2 := case2PortLookupMem case2BKeysNodup case2PortBMem196
#print axioms case2PortBLookup196

theorem case2PortBMem197 : case2BEntry197 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_right case2BPart6 (List.mem_append_left _ case2PortBLocal197)))))))
#print axioms case2PortBMem197

theorem case2PortBLookup197 : case2LookupB case2BTable case2BEntry197.1 = case2BEntry197.2 := case2PortLookupMem case2BKeysNodup case2PortBMem197
#print axioms case2PortBLookup197

theorem case2PortBMem198 : case2BEntry198 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_right case2BPart6 (List.mem_append_left _ case2PortBLocal198)))))))
#print axioms case2PortBMem198

theorem case2PortBLookup198 : case2LookupB case2BTable case2BEntry198.1 = case2BEntry198.2 := case2PortLookupMem case2BKeysNodup case2PortBMem198
#print axioms case2PortBLookup198

theorem case2PortBMem199 : case2BEntry199 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_right case2BPart6 (List.mem_append_left _ case2PortBLocal199)))))))
#print axioms case2PortBMem199

theorem case2PortBLookup199 : case2LookupB case2BTable case2BEntry199.1 = case2BEntry199.2 := case2PortLookupMem case2BKeysNodup case2PortBMem199
#print axioms case2PortBLookup199

theorem case2PortBMem200 : case2BEntry200 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_right case2BPart6 (List.mem_append_left _ case2PortBLocal200)))))))
#print axioms case2PortBMem200

theorem case2PortBLookup200 : case2LookupB case2BTable case2BEntry200.1 = case2BEntry200.2 := case2PortLookupMem case2BKeysNodup case2PortBMem200
#print axioms case2PortBLookup200

theorem case2PortBMem201 : case2BEntry201 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_right case2BPart6 (List.mem_append_left _ case2PortBLocal201)))))))
#print axioms case2PortBMem201

theorem case2PortBLookup201 : case2LookupB case2BTable case2BEntry201.1 = case2BEntry201.2 := case2PortLookupMem case2BKeysNodup case2PortBMem201
#print axioms case2PortBLookup201

theorem case2PortBMem202 : case2BEntry202 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_right case2BPart6 (List.mem_append_left _ case2PortBLocal202)))))))
#print axioms case2PortBMem202

theorem case2PortBLookup202 : case2LookupB case2BTable case2BEntry202.1 = case2BEntry202.2 := case2PortLookupMem case2BKeysNodup case2PortBMem202
#print axioms case2PortBLookup202

theorem case2PortBMem203 : case2BEntry203 ∈ case2BTable := List.mem_append_right case2BPart0 (List.mem_append_right case2BPart1 (List.mem_append_right case2BPart2 (List.mem_append_right case2BPart3 (List.mem_append_right case2BPart4 (List.mem_append_right case2BPart5 (List.mem_append_right case2BPart6 (List.mem_append_left _ case2PortBLocal203)))))))
#print axioms case2PortBMem203

theorem case2PortBLookup203 : case2LookupB case2BTable case2BEntry203.1 = case2BEntry203.2 := case2PortLookupMem case2BKeysNodup case2PortBMem203
#print axioms case2PortBLookup203


theorem case2PortEval (i : ℕ) (e : Case2RowKey × List (ℕ × ℤ))
    (h : case2LookupB case2BTable e.1 = e.2)
    (v : decide (case2BValue e.2 (case2LookupBlock case2BlockCache i) = 0) = true) :
    case2RowOk (i, e.1) = true := by
  unfold case2RowOk case2RowValue
  simp only [h]
  exact v

end Conjectures.Erdos.P931.FourThree
