module
public import Erdos931.FourThree.Case3.Source.FourThreeCase3SourceB0
public import Erdos931.FourThree.Case3.Source.FourThreeCase3SourceB1
public import Erdos931.FourThree.Case3.Source.FourThreeCase3SourceB2
public import Erdos931.FourThree.Case3.Source.FourThreeCase3SourceB3
public import Erdos931.FourThree.Case3.Source.FourThreeCase3SourceB4
public import Erdos931.FourThree.Case3.Source.FourThreeCase3SourceB5
public import Erdos931.FourThree.Case3.Source.FourThreeCase3SourceB6
public import Erdos931.FourThree.Case3.Source.FourThreeCase3SourceB7
public import Erdos931.FourThree.Case3.Source.FourThreeCase3SourceB8
public import Erdos931.FourThree.Case3.Source.FourThreeCase3SourceB9

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3PortBNodup10 : (case3BPartTail10.map Prod.fst).Nodup := by decide
#print axioms case3PortBNodup10

theorem case3PortBNodup9 : (case3BPartTail9.map Prod.fst).Nodup := by
  rw [case3BPartTail9, List.map_append]
  apply List.nodup_append.mpr
  refine ⟨?_, case3PortBNodup10, ?_⟩
  · simpa only [case3BKeyBatch, case3PortBatch9] using case3BKeyBatchNodup9
  · intro a ha b hb
    exact False.elim (List.not_mem_nil hb)
#print axioms case3PortBNodup9

theorem case3PortBNodup8 : (case3BPartTail8.map Prod.fst).Nodup := by
  rw [case3BPartTail8, List.map_append]
  apply List.nodup_append.mpr
  refine ⟨?_, case3PortBNodup9, ?_⟩
  · simpa only [case3BKeyBatch, case3PortBatch8] using case3BKeyBatchNodup8
  · intro a ha b hb
    rw [case3BPartTail9, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross8_9 a ha b h
    exact False.elim (List.not_mem_nil hb)
#print axioms case3PortBNodup8

theorem case3PortBNodup7 : (case3BPartTail7.map Prod.fst).Nodup := by
  rw [case3BPartTail7, List.map_append]
  apply List.nodup_append.mpr
  refine ⟨?_, case3PortBNodup8, ?_⟩
  · simpa only [case3BKeyBatch, case3PortBatch7] using case3BKeyBatchNodup7
  · intro a ha b hb
    rw [case3BPartTail8, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross7_8 a ha b h
    rw [case3BPartTail9, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross7_9 a ha b h
    exact False.elim (List.not_mem_nil hb)
#print axioms case3PortBNodup7

theorem case3PortBNodup6 : (case3BPartTail6.map Prod.fst).Nodup := by
  rw [case3BPartTail6, List.map_append]
  apply List.nodup_append.mpr
  refine ⟨?_, case3PortBNodup7, ?_⟩
  · simpa only [case3BKeyBatch, case3PortBatch6] using case3BKeyBatchNodup6
  · intro a ha b hb
    rw [case3BPartTail7, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross6_7 a ha b h
    rw [case3BPartTail8, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross6_8 a ha b h
    rw [case3BPartTail9, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross6_9 a ha b h
    exact False.elim (List.not_mem_nil hb)
#print axioms case3PortBNodup6

theorem case3PortBNodup5 : (case3BPartTail5.map Prod.fst).Nodup := by
  rw [case3BPartTail5, List.map_append]
  apply List.nodup_append.mpr
  refine ⟨?_, case3PortBNodup6, ?_⟩
  · simpa only [case3BKeyBatch, case3PortBatch5] using case3BKeyBatchNodup5
  · intro a ha b hb
    rw [case3BPartTail6, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross5_6 a ha b h
    rw [case3BPartTail7, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross5_7 a ha b h
    rw [case3BPartTail8, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross5_8 a ha b h
    rw [case3BPartTail9, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross5_9 a ha b h
    exact False.elim (List.not_mem_nil hb)
#print axioms case3PortBNodup5

theorem case3PortBNodup4 : (case3BPartTail4.map Prod.fst).Nodup := by
  rw [case3BPartTail4, List.map_append]
  apply List.nodup_append.mpr
  refine ⟨?_, case3PortBNodup5, ?_⟩
  · simpa only [case3BKeyBatch, case3PortBatch4] using case3BKeyBatchNodup4
  · intro a ha b hb
    rw [case3BPartTail5, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross4_5 a ha b h
    rw [case3BPartTail6, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross4_6 a ha b h
    rw [case3BPartTail7, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross4_7 a ha b h
    rw [case3BPartTail8, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross4_8 a ha b h
    rw [case3BPartTail9, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross4_9 a ha b h
    exact False.elim (List.not_mem_nil hb)
#print axioms case3PortBNodup4

theorem case3PortBNodup3 : (case3BPartTail3.map Prod.fst).Nodup := by
  rw [case3BPartTail3, List.map_append]
  apply List.nodup_append.mpr
  refine ⟨?_, case3PortBNodup4, ?_⟩
  · simpa only [case3BKeyBatch, case3PortBatch3] using case3BKeyBatchNodup3
  · intro a ha b hb
    rw [case3BPartTail4, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross3_4 a ha b h
    rw [case3BPartTail5, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross3_5 a ha b h
    rw [case3BPartTail6, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross3_6 a ha b h
    rw [case3BPartTail7, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross3_7 a ha b h
    rw [case3BPartTail8, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross3_8 a ha b h
    rw [case3BPartTail9, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross3_9 a ha b h
    exact False.elim (List.not_mem_nil hb)
#print axioms case3PortBNodup3

theorem case3PortBNodup2 : (case3BPartTail2.map Prod.fst).Nodup := by
  rw [case3BPartTail2, List.map_append]
  apply List.nodup_append.mpr
  refine ⟨?_, case3PortBNodup3, ?_⟩
  · simpa only [case3BKeyBatch, case3PortBatch2] using case3BKeyBatchNodup2
  · intro a ha b hb
    rw [case3BPartTail3, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross2_3 a ha b h
    rw [case3BPartTail4, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross2_4 a ha b h
    rw [case3BPartTail5, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross2_5 a ha b h
    rw [case3BPartTail6, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross2_6 a ha b h
    rw [case3BPartTail7, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross2_7 a ha b h
    rw [case3BPartTail8, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross2_8 a ha b h
    rw [case3BPartTail9, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross2_9 a ha b h
    exact False.elim (List.not_mem_nil hb)
#print axioms case3PortBNodup2

theorem case3PortBNodup1 : (case3BPartTail1.map Prod.fst).Nodup := by
  rw [case3BPartTail1, List.map_append]
  apply List.nodup_append.mpr
  refine ⟨?_, case3PortBNodup2, ?_⟩
  · simpa only [case3BKeyBatch, case3PortBatch1] using case3BKeyBatchNodup1
  · intro a ha b hb
    rw [case3BPartTail2, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross1_2 a ha b h
    rw [case3BPartTail3, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross1_3 a ha b h
    rw [case3BPartTail4, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross1_4 a ha b h
    rw [case3BPartTail5, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross1_5 a ha b h
    rw [case3BPartTail6, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross1_6 a ha b h
    rw [case3BPartTail7, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross1_7 a ha b h
    rw [case3BPartTail8, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross1_8 a ha b h
    rw [case3BPartTail9, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross1_9 a ha b h
    exact False.elim (List.not_mem_nil hb)
#print axioms case3PortBNodup1

theorem case3PortBNodup0 : (case3BPartTail0.map Prod.fst).Nodup := by
  rw [case3BPartTail0, List.map_append]
  apply List.nodup_append.mpr
  refine ⟨?_, case3PortBNodup1, ?_⟩
  · simpa only [case3BKeyBatch, case3PortBatch0] using case3BKeyBatchNodup0
  · intro a ha b hb
    rw [case3BPartTail1, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross0_1 a ha b h
    rw [case3BPartTail2, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross0_2 a ha b h
    rw [case3BPartTail3, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross0_3 a ha b h
    rw [case3BPartTail4, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross0_4 a ha b h
    rw [case3BPartTail5, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross0_5 a ha b h
    rw [case3BPartTail6, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross0_6 a ha b h
    rw [case3BPartTail7, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross0_7 a ha b h
    rw [case3BPartTail8, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross0_8 a ha b h
    rw [case3BPartTail9, List.map_append, List.mem_append] at hb
    rcases hb with h | hb
    · exact case3PortBCross0_9 a ha b h
    exact False.elim (List.not_mem_nil hb)
#print axioms case3PortBNodup0

theorem case3BKeysNodup : (case3BTable.map Prod.fst).Nodup := case3PortBNodup0
#print axioms case3BKeysNodup

theorem case3PortBMem0 : case3BEntry0 ∈ case3BTable := List.mem_append_left _ case3PortBLocal0
#print axioms case3PortBMem0

theorem case3PortBLookup0 : case3LookupB case3BTable case3BEntry0.1 = case3BEntry0.2 := case3PortLookupMem case3BKeysNodup case3PortBMem0
#print axioms case3PortBLookup0

theorem case3PortBMem1 : case3BEntry1 ∈ case3BTable := List.mem_append_left _ case3PortBLocal1
#print axioms case3PortBMem1

theorem case3PortBLookup1 : case3LookupB case3BTable case3BEntry1.1 = case3BEntry1.2 := case3PortLookupMem case3BKeysNodup case3PortBMem1
#print axioms case3PortBLookup1

theorem case3PortBMem2 : case3BEntry2 ∈ case3BTable := List.mem_append_left _ case3PortBLocal2
#print axioms case3PortBMem2

theorem case3PortBLookup2 : case3LookupB case3BTable case3BEntry2.1 = case3BEntry2.2 := case3PortLookupMem case3BKeysNodup case3PortBMem2
#print axioms case3PortBLookup2

theorem case3PortBMem3 : case3BEntry3 ∈ case3BTable := List.mem_append_left _ case3PortBLocal3
#print axioms case3PortBMem3

theorem case3PortBLookup3 : case3LookupB case3BTable case3BEntry3.1 = case3BEntry3.2 := case3PortLookupMem case3BKeysNodup case3PortBMem3
#print axioms case3PortBLookup3

theorem case3PortBMem4 : case3BEntry4 ∈ case3BTable := List.mem_append_left _ case3PortBLocal4
#print axioms case3PortBMem4

theorem case3PortBLookup4 : case3LookupB case3BTable case3BEntry4.1 = case3BEntry4.2 := case3PortLookupMem case3BKeysNodup case3PortBMem4
#print axioms case3PortBLookup4

theorem case3PortBMem5 : case3BEntry5 ∈ case3BTable := List.mem_append_left _ case3PortBLocal5
#print axioms case3PortBMem5

theorem case3PortBLookup5 : case3LookupB case3BTable case3BEntry5.1 = case3BEntry5.2 := case3PortLookupMem case3BKeysNodup case3PortBMem5
#print axioms case3PortBLookup5

theorem case3PortBMem6 : case3BEntry6 ∈ case3BTable := List.mem_append_left _ case3PortBLocal6
#print axioms case3PortBMem6

theorem case3PortBLookup6 : case3LookupB case3BTable case3BEntry6.1 = case3BEntry6.2 := case3PortLookupMem case3BKeysNodup case3PortBMem6
#print axioms case3PortBLookup6

theorem case3PortBMem7 : case3BEntry7 ∈ case3BTable := List.mem_append_left _ case3PortBLocal7
#print axioms case3PortBMem7

theorem case3PortBLookup7 : case3LookupB case3BTable case3BEntry7.1 = case3BEntry7.2 := case3PortLookupMem case3BKeysNodup case3PortBMem7
#print axioms case3PortBLookup7

theorem case3PortBMem8 : case3BEntry8 ∈ case3BTable := List.mem_append_left _ case3PortBLocal8
#print axioms case3PortBMem8

theorem case3PortBLookup8 : case3LookupB case3BTable case3BEntry8.1 = case3BEntry8.2 := case3PortLookupMem case3BKeysNodup case3PortBMem8
#print axioms case3PortBLookup8

theorem case3PortBMem9 : case3BEntry9 ∈ case3BTable := List.mem_append_left _ case3PortBLocal9
#print axioms case3PortBMem9

theorem case3PortBLookup9 : case3LookupB case3BTable case3BEntry9.1 = case3BEntry9.2 := case3PortLookupMem case3BKeysNodup case3PortBMem9
#print axioms case3PortBLookup9

theorem case3PortBMem10 : case3BEntry10 ∈ case3BTable := List.mem_append_left _ case3PortBLocal10
#print axioms case3PortBMem10

theorem case3PortBLookup10 : case3LookupB case3BTable case3BEntry10.1 = case3BEntry10.2 := case3PortLookupMem case3BKeysNodup case3PortBMem10
#print axioms case3PortBLookup10

theorem case3PortBMem11 : case3BEntry11 ∈ case3BTable := List.mem_append_left _ case3PortBLocal11
#print axioms case3PortBMem11

theorem case3PortBLookup11 : case3LookupB case3BTable case3BEntry11.1 = case3BEntry11.2 := case3PortLookupMem case3BKeysNodup case3PortBMem11
#print axioms case3PortBLookup11

theorem case3PortBMem12 : case3BEntry12 ∈ case3BTable := List.mem_append_left _ case3PortBLocal12
#print axioms case3PortBMem12

theorem case3PortBLookup12 : case3LookupB case3BTable case3BEntry12.1 = case3BEntry12.2 := case3PortLookupMem case3BKeysNodup case3PortBMem12
#print axioms case3PortBLookup12

theorem case3PortBMem13 : case3BEntry13 ∈ case3BTable := List.mem_append_left _ case3PortBLocal13
#print axioms case3PortBMem13

theorem case3PortBLookup13 : case3LookupB case3BTable case3BEntry13.1 = case3BEntry13.2 := case3PortLookupMem case3BKeysNodup case3PortBMem13
#print axioms case3PortBLookup13

theorem case3PortBMem14 : case3BEntry14 ∈ case3BTable := List.mem_append_left _ case3PortBLocal14
#print axioms case3PortBMem14

theorem case3PortBLookup14 : case3LookupB case3BTable case3BEntry14.1 = case3BEntry14.2 := case3PortLookupMem case3BKeysNodup case3PortBMem14
#print axioms case3PortBLookup14

theorem case3PortBMem15 : case3BEntry15 ∈ case3BTable := List.mem_append_left _ case3PortBLocal15
#print axioms case3PortBMem15

theorem case3PortBLookup15 : case3LookupB case3BTable case3BEntry15.1 = case3BEntry15.2 := case3PortLookupMem case3BKeysNodup case3PortBMem15
#print axioms case3PortBLookup15

theorem case3PortBMem16 : case3BEntry16 ∈ case3BTable := List.mem_append_left _ case3PortBLocal16
#print axioms case3PortBMem16

theorem case3PortBLookup16 : case3LookupB case3BTable case3BEntry16.1 = case3BEntry16.2 := case3PortLookupMem case3BKeysNodup case3PortBMem16
#print axioms case3PortBLookup16

theorem case3PortBMem17 : case3BEntry17 ∈ case3BTable := List.mem_append_left _ case3PortBLocal17
#print axioms case3PortBMem17

theorem case3PortBLookup17 : case3LookupB case3BTable case3BEntry17.1 = case3BEntry17.2 := case3PortLookupMem case3BKeysNodup case3PortBMem17
#print axioms case3PortBLookup17

theorem case3PortBMem18 : case3BEntry18 ∈ case3BTable := List.mem_append_left _ case3PortBLocal18
#print axioms case3PortBMem18

theorem case3PortBLookup18 : case3LookupB case3BTable case3BEntry18.1 = case3BEntry18.2 := case3PortLookupMem case3BKeysNodup case3PortBMem18
#print axioms case3PortBLookup18

theorem case3PortBMem19 : case3BEntry19 ∈ case3BTable := List.mem_append_left _ case3PortBLocal19
#print axioms case3PortBMem19

theorem case3PortBLookup19 : case3LookupB case3BTable case3BEntry19.1 = case3BEntry19.2 := case3PortLookupMem case3BKeysNodup case3PortBMem19
#print axioms case3PortBLookup19

theorem case3PortBMem20 : case3BEntry20 ∈ case3BTable := List.mem_append_left _ case3PortBLocal20
#print axioms case3PortBMem20

theorem case3PortBLookup20 : case3LookupB case3BTable case3BEntry20.1 = case3BEntry20.2 := case3PortLookupMem case3BKeysNodup case3PortBMem20
#print axioms case3PortBLookup20

theorem case3PortBMem21 : case3BEntry21 ∈ case3BTable := List.mem_append_left _ case3PortBLocal21
#print axioms case3PortBMem21

theorem case3PortBLookup21 : case3LookupB case3BTable case3BEntry21.1 = case3BEntry21.2 := case3PortLookupMem case3BKeysNodup case3PortBMem21
#print axioms case3PortBLookup21

theorem case3PortBMem22 : case3BEntry22 ∈ case3BTable := List.mem_append_left _ case3PortBLocal22
#print axioms case3PortBMem22

theorem case3PortBLookup22 : case3LookupB case3BTable case3BEntry22.1 = case3BEntry22.2 := case3PortLookupMem case3BKeysNodup case3PortBMem22
#print axioms case3PortBLookup22

theorem case3PortBMem23 : case3BEntry23 ∈ case3BTable := List.mem_append_left _ case3PortBLocal23
#print axioms case3PortBMem23

theorem case3PortBLookup23 : case3LookupB case3BTable case3BEntry23.1 = case3BEntry23.2 := case3PortLookupMem case3BKeysNodup case3PortBMem23
#print axioms case3PortBLookup23

theorem case3PortBMem24 : case3BEntry24 ∈ case3BTable := List.mem_append_left _ case3PortBLocal24
#print axioms case3PortBMem24

theorem case3PortBLookup24 : case3LookupB case3BTable case3BEntry24.1 = case3BEntry24.2 := case3PortLookupMem case3BKeysNodup case3PortBMem24
#print axioms case3PortBLookup24

theorem case3PortBMem25 : case3BEntry25 ∈ case3BTable := List.mem_append_left _ case3PortBLocal25
#print axioms case3PortBMem25

theorem case3PortBLookup25 : case3LookupB case3BTable case3BEntry25.1 = case3BEntry25.2 := case3PortLookupMem case3BKeysNodup case3PortBMem25
#print axioms case3PortBLookup25

theorem case3PortBMem26 : case3BEntry26 ∈ case3BTable := List.mem_append_left _ case3PortBLocal26
#print axioms case3PortBMem26

theorem case3PortBLookup26 : case3LookupB case3BTable case3BEntry26.1 = case3BEntry26.2 := case3PortLookupMem case3BKeysNodup case3PortBMem26
#print axioms case3PortBLookup26

theorem case3PortBMem27 : case3BEntry27 ∈ case3BTable := List.mem_append_left _ case3PortBLocal27
#print axioms case3PortBMem27

theorem case3PortBLookup27 : case3LookupB case3BTable case3BEntry27.1 = case3BEntry27.2 := case3PortLookupMem case3BKeysNodup case3PortBMem27
#print axioms case3PortBLookup27

theorem case3PortBMem28 : case3BEntry28 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_left _ case3PortBLocal28)
#print axioms case3PortBMem28

theorem case3PortBLookup28 : case3LookupB case3BTable case3BEntry28.1 = case3BEntry28.2 := case3PortLookupMem case3BKeysNodup case3PortBMem28
#print axioms case3PortBLookup28

theorem case3PortBMem29 : case3BEntry29 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_left _ case3PortBLocal29)
#print axioms case3PortBMem29

theorem case3PortBLookup29 : case3LookupB case3BTable case3BEntry29.1 = case3BEntry29.2 := case3PortLookupMem case3BKeysNodup case3PortBMem29
#print axioms case3PortBLookup29

theorem case3PortBMem30 : case3BEntry30 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_left _ case3PortBLocal30)
#print axioms case3PortBMem30

theorem case3PortBLookup30 : case3LookupB case3BTable case3BEntry30.1 = case3BEntry30.2 := case3PortLookupMem case3BKeysNodup case3PortBMem30
#print axioms case3PortBLookup30

theorem case3PortBMem31 : case3BEntry31 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_left _ case3PortBLocal31)
#print axioms case3PortBMem31

theorem case3PortBLookup31 : case3LookupB case3BTable case3BEntry31.1 = case3BEntry31.2 := case3PortLookupMem case3BKeysNodup case3PortBMem31
#print axioms case3PortBLookup31

theorem case3PortBMem32 : case3BEntry32 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_left _ case3PortBLocal32)
#print axioms case3PortBMem32

theorem case3PortBLookup32 : case3LookupB case3BTable case3BEntry32.1 = case3BEntry32.2 := case3PortLookupMem case3BKeysNodup case3PortBMem32
#print axioms case3PortBLookup32

theorem case3PortBMem33 : case3BEntry33 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_left _ case3PortBLocal33)
#print axioms case3PortBMem33

theorem case3PortBLookup33 : case3LookupB case3BTable case3BEntry33.1 = case3BEntry33.2 := case3PortLookupMem case3BKeysNodup case3PortBMem33
#print axioms case3PortBLookup33

theorem case3PortBMem34 : case3BEntry34 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_left _ case3PortBLocal34)
#print axioms case3PortBMem34

theorem case3PortBLookup34 : case3LookupB case3BTable case3BEntry34.1 = case3BEntry34.2 := case3PortLookupMem case3BKeysNodup case3PortBMem34
#print axioms case3PortBLookup34

theorem case3PortBMem35 : case3BEntry35 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_left _ case3PortBLocal35)
#print axioms case3PortBMem35

theorem case3PortBLookup35 : case3LookupB case3BTable case3BEntry35.1 = case3BEntry35.2 := case3PortLookupMem case3BKeysNodup case3PortBMem35
#print axioms case3PortBLookup35

theorem case3PortBMem36 : case3BEntry36 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_left _ case3PortBLocal36)
#print axioms case3PortBMem36

theorem case3PortBLookup36 : case3LookupB case3BTable case3BEntry36.1 = case3BEntry36.2 := case3PortLookupMem case3BKeysNodup case3PortBMem36
#print axioms case3PortBLookup36

theorem case3PortBMem37 : case3BEntry37 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_left _ case3PortBLocal37)
#print axioms case3PortBMem37

theorem case3PortBLookup37 : case3LookupB case3BTable case3BEntry37.1 = case3BEntry37.2 := case3PortLookupMem case3BKeysNodup case3PortBMem37
#print axioms case3PortBLookup37

theorem case3PortBMem38 : case3BEntry38 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_left _ case3PortBLocal38)
#print axioms case3PortBMem38

theorem case3PortBLookup38 : case3LookupB case3BTable case3BEntry38.1 = case3BEntry38.2 := case3PortLookupMem case3BKeysNodup case3PortBMem38
#print axioms case3PortBLookup38

theorem case3PortBMem39 : case3BEntry39 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_left _ case3PortBLocal39)
#print axioms case3PortBMem39

theorem case3PortBLookup39 : case3LookupB case3BTable case3BEntry39.1 = case3BEntry39.2 := case3PortLookupMem case3BKeysNodup case3PortBMem39
#print axioms case3PortBLookup39

theorem case3PortBMem40 : case3BEntry40 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_left _ case3PortBLocal40)
#print axioms case3PortBMem40

theorem case3PortBLookup40 : case3LookupB case3BTable case3BEntry40.1 = case3BEntry40.2 := case3PortLookupMem case3BKeysNodup case3PortBMem40
#print axioms case3PortBLookup40

theorem case3PortBMem41 : case3BEntry41 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_left _ case3PortBLocal41)
#print axioms case3PortBMem41

theorem case3PortBLookup41 : case3LookupB case3BTable case3BEntry41.1 = case3BEntry41.2 := case3PortLookupMem case3BKeysNodup case3PortBMem41
#print axioms case3PortBLookup41

theorem case3PortBMem42 : case3BEntry42 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_left _ case3PortBLocal42)
#print axioms case3PortBMem42

theorem case3PortBLookup42 : case3LookupB case3BTable case3BEntry42.1 = case3BEntry42.2 := case3PortLookupMem case3BKeysNodup case3PortBMem42
#print axioms case3PortBLookup42

theorem case3PortBMem43 : case3BEntry43 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_left _ case3PortBLocal43)
#print axioms case3PortBMem43

theorem case3PortBLookup43 : case3LookupB case3BTable case3BEntry43.1 = case3BEntry43.2 := case3PortLookupMem case3BKeysNodup case3PortBMem43
#print axioms case3PortBLookup43

theorem case3PortBMem44 : case3BEntry44 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_left _ case3PortBLocal44)
#print axioms case3PortBMem44

theorem case3PortBLookup44 : case3LookupB case3BTable case3BEntry44.1 = case3BEntry44.2 := case3PortLookupMem case3BKeysNodup case3PortBMem44
#print axioms case3PortBLookup44

theorem case3PortBMem45 : case3BEntry45 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_left _ case3PortBLocal45)
#print axioms case3PortBMem45

theorem case3PortBLookup45 : case3LookupB case3BTable case3BEntry45.1 = case3BEntry45.2 := case3PortLookupMem case3BKeysNodup case3PortBMem45
#print axioms case3PortBLookup45

theorem case3PortBMem46 : case3BEntry46 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_left _ case3PortBLocal46)
#print axioms case3PortBMem46

theorem case3PortBLookup46 : case3LookupB case3BTable case3BEntry46.1 = case3BEntry46.2 := case3PortLookupMem case3BKeysNodup case3PortBMem46
#print axioms case3PortBLookup46

theorem case3PortBMem47 : case3BEntry47 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_left _ case3PortBLocal47)
#print axioms case3PortBMem47

theorem case3PortBLookup47 : case3LookupB case3BTable case3BEntry47.1 = case3BEntry47.2 := case3PortLookupMem case3BKeysNodup case3PortBMem47
#print axioms case3PortBLookup47

theorem case3PortBMem48 : case3BEntry48 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_left _ case3PortBLocal48)
#print axioms case3PortBMem48

theorem case3PortBLookup48 : case3LookupB case3BTable case3BEntry48.1 = case3BEntry48.2 := case3PortLookupMem case3BKeysNodup case3PortBMem48
#print axioms case3PortBLookup48

theorem case3PortBMem49 : case3BEntry49 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_left _ case3PortBLocal49)
#print axioms case3PortBMem49

theorem case3PortBLookup49 : case3LookupB case3BTable case3BEntry49.1 = case3BEntry49.2 := case3PortLookupMem case3BKeysNodup case3PortBMem49
#print axioms case3PortBLookup49

theorem case3PortBMem50 : case3BEntry50 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_left _ case3PortBLocal50)
#print axioms case3PortBMem50

theorem case3PortBLookup50 : case3LookupB case3BTable case3BEntry50.1 = case3BEntry50.2 := case3PortLookupMem case3BKeysNodup case3PortBMem50
#print axioms case3PortBLookup50

theorem case3PortBMem51 : case3BEntry51 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_left _ case3PortBLocal51)
#print axioms case3PortBMem51

theorem case3PortBLookup51 : case3LookupB case3BTable case3BEntry51.1 = case3BEntry51.2 := case3PortLookupMem case3BKeysNodup case3PortBMem51
#print axioms case3PortBLookup51

theorem case3PortBMem52 : case3BEntry52 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_left _ case3PortBLocal52)
#print axioms case3PortBMem52

theorem case3PortBLookup52 : case3LookupB case3BTable case3BEntry52.1 = case3BEntry52.2 := case3PortLookupMem case3BKeysNodup case3PortBMem52
#print axioms case3PortBLookup52

theorem case3PortBMem53 : case3BEntry53 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_left _ case3PortBLocal53)
#print axioms case3PortBMem53

theorem case3PortBLookup53 : case3LookupB case3BTable case3BEntry53.1 = case3BEntry53.2 := case3PortLookupMem case3BKeysNodup case3PortBMem53
#print axioms case3PortBLookup53

theorem case3PortBMem54 : case3BEntry54 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_left _ case3PortBLocal54)
#print axioms case3PortBMem54

theorem case3PortBLookup54 : case3LookupB case3BTable case3BEntry54.1 = case3BEntry54.2 := case3PortLookupMem case3BKeysNodup case3PortBMem54
#print axioms case3PortBLookup54

theorem case3PortBMem55 : case3BEntry55 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_left _ case3PortBLocal55)
#print axioms case3PortBMem55

theorem case3PortBLookup55 : case3LookupB case3BTable case3BEntry55.1 = case3BEntry55.2 := case3PortLookupMem case3BKeysNodup case3PortBMem55
#print axioms case3PortBLookup55

theorem case3PortBMem56 : case3BEntry56 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_left _ case3PortBLocal56))
#print axioms case3PortBMem56

theorem case3PortBLookup56 : case3LookupB case3BTable case3BEntry56.1 = case3BEntry56.2 := case3PortLookupMem case3BKeysNodup case3PortBMem56
#print axioms case3PortBLookup56

theorem case3PortBMem57 : case3BEntry57 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_left _ case3PortBLocal57))
#print axioms case3PortBMem57

theorem case3PortBLookup57 : case3LookupB case3BTable case3BEntry57.1 = case3BEntry57.2 := case3PortLookupMem case3BKeysNodup case3PortBMem57
#print axioms case3PortBLookup57

theorem case3PortBMem58 : case3BEntry58 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_left _ case3PortBLocal58))
#print axioms case3PortBMem58

theorem case3PortBLookup58 : case3LookupB case3BTable case3BEntry58.1 = case3BEntry58.2 := case3PortLookupMem case3BKeysNodup case3PortBMem58
#print axioms case3PortBLookup58

theorem case3PortBMem59 : case3BEntry59 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_left _ case3PortBLocal59))
#print axioms case3PortBMem59

theorem case3PortBLookup59 : case3LookupB case3BTable case3BEntry59.1 = case3BEntry59.2 := case3PortLookupMem case3BKeysNodup case3PortBMem59
#print axioms case3PortBLookup59

theorem case3PortBMem60 : case3BEntry60 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_left _ case3PortBLocal60))
#print axioms case3PortBMem60

theorem case3PortBLookup60 : case3LookupB case3BTable case3BEntry60.1 = case3BEntry60.2 := case3PortLookupMem case3BKeysNodup case3PortBMem60
#print axioms case3PortBLookup60

theorem case3PortBMem61 : case3BEntry61 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_left _ case3PortBLocal61))
#print axioms case3PortBMem61

theorem case3PortBLookup61 : case3LookupB case3BTable case3BEntry61.1 = case3BEntry61.2 := case3PortLookupMem case3BKeysNodup case3PortBMem61
#print axioms case3PortBLookup61

theorem case3PortBMem62 : case3BEntry62 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_left _ case3PortBLocal62))
#print axioms case3PortBMem62

theorem case3PortBLookup62 : case3LookupB case3BTable case3BEntry62.1 = case3BEntry62.2 := case3PortLookupMem case3BKeysNodup case3PortBMem62
#print axioms case3PortBLookup62

theorem case3PortBMem63 : case3BEntry63 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_left _ case3PortBLocal63))
#print axioms case3PortBMem63

theorem case3PortBLookup63 : case3LookupB case3BTable case3BEntry63.1 = case3BEntry63.2 := case3PortLookupMem case3BKeysNodup case3PortBMem63
#print axioms case3PortBLookup63

theorem case3PortBMem64 : case3BEntry64 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_left _ case3PortBLocal64))
#print axioms case3PortBMem64

theorem case3PortBLookup64 : case3LookupB case3BTable case3BEntry64.1 = case3BEntry64.2 := case3PortLookupMem case3BKeysNodup case3PortBMem64
#print axioms case3PortBLookup64

theorem case3PortBMem65 : case3BEntry65 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_left _ case3PortBLocal65))
#print axioms case3PortBMem65

theorem case3PortBLookup65 : case3LookupB case3BTable case3BEntry65.1 = case3BEntry65.2 := case3PortLookupMem case3BKeysNodup case3PortBMem65
#print axioms case3PortBLookup65

theorem case3PortBMem66 : case3BEntry66 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_left _ case3PortBLocal66))
#print axioms case3PortBMem66

theorem case3PortBLookup66 : case3LookupB case3BTable case3BEntry66.1 = case3BEntry66.2 := case3PortLookupMem case3BKeysNodup case3PortBMem66
#print axioms case3PortBLookup66

theorem case3PortBMem67 : case3BEntry67 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_left _ case3PortBLocal67))
#print axioms case3PortBMem67

theorem case3PortBLookup67 : case3LookupB case3BTable case3BEntry67.1 = case3BEntry67.2 := case3PortLookupMem case3BKeysNodup case3PortBMem67
#print axioms case3PortBLookup67

theorem case3PortBMem68 : case3BEntry68 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_left _ case3PortBLocal68))
#print axioms case3PortBMem68

theorem case3PortBLookup68 : case3LookupB case3BTable case3BEntry68.1 = case3BEntry68.2 := case3PortLookupMem case3BKeysNodup case3PortBMem68
#print axioms case3PortBLookup68

theorem case3PortBMem69 : case3BEntry69 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_left _ case3PortBLocal69))
#print axioms case3PortBMem69

theorem case3PortBLookup69 : case3LookupB case3BTable case3BEntry69.1 = case3BEntry69.2 := case3PortLookupMem case3BKeysNodup case3PortBMem69
#print axioms case3PortBLookup69

theorem case3PortBMem70 : case3BEntry70 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_left _ case3PortBLocal70))
#print axioms case3PortBMem70

theorem case3PortBLookup70 : case3LookupB case3BTable case3BEntry70.1 = case3BEntry70.2 := case3PortLookupMem case3BKeysNodup case3PortBMem70
#print axioms case3PortBLookup70

theorem case3PortBMem71 : case3BEntry71 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_left _ case3PortBLocal71))
#print axioms case3PortBMem71

theorem case3PortBLookup71 : case3LookupB case3BTable case3BEntry71.1 = case3BEntry71.2 := case3PortLookupMem case3BKeysNodup case3PortBMem71
#print axioms case3PortBLookup71

theorem case3PortBMem72 : case3BEntry72 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_left _ case3PortBLocal72))
#print axioms case3PortBMem72

theorem case3PortBLookup72 : case3LookupB case3BTable case3BEntry72.1 = case3BEntry72.2 := case3PortLookupMem case3BKeysNodup case3PortBMem72
#print axioms case3PortBLookup72

theorem case3PortBMem73 : case3BEntry73 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_left _ case3PortBLocal73))
#print axioms case3PortBMem73

theorem case3PortBLookup73 : case3LookupB case3BTable case3BEntry73.1 = case3BEntry73.2 := case3PortLookupMem case3BKeysNodup case3PortBMem73
#print axioms case3PortBLookup73

theorem case3PortBMem74 : case3BEntry74 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_left _ case3PortBLocal74))
#print axioms case3PortBMem74

theorem case3PortBLookup74 : case3LookupB case3BTable case3BEntry74.1 = case3BEntry74.2 := case3PortLookupMem case3BKeysNodup case3PortBMem74
#print axioms case3PortBLookup74

theorem case3PortBMem75 : case3BEntry75 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_left _ case3PortBLocal75))
#print axioms case3PortBMem75

theorem case3PortBLookup75 : case3LookupB case3BTable case3BEntry75.1 = case3BEntry75.2 := case3PortLookupMem case3BKeysNodup case3PortBMem75
#print axioms case3PortBLookup75

theorem case3PortBMem76 : case3BEntry76 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_left _ case3PortBLocal76))
#print axioms case3PortBMem76

theorem case3PortBLookup76 : case3LookupB case3BTable case3BEntry76.1 = case3BEntry76.2 := case3PortLookupMem case3BKeysNodup case3PortBMem76
#print axioms case3PortBLookup76

theorem case3PortBMem77 : case3BEntry77 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_left _ case3PortBLocal77))
#print axioms case3PortBMem77

theorem case3PortBLookup77 : case3LookupB case3BTable case3BEntry77.1 = case3BEntry77.2 := case3PortLookupMem case3BKeysNodup case3PortBMem77
#print axioms case3PortBLookup77

theorem case3PortBMem78 : case3BEntry78 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_left _ case3PortBLocal78))
#print axioms case3PortBMem78

theorem case3PortBLookup78 : case3LookupB case3BTable case3BEntry78.1 = case3BEntry78.2 := case3PortLookupMem case3BKeysNodup case3PortBMem78
#print axioms case3PortBLookup78

theorem case3PortBMem79 : case3BEntry79 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_left _ case3PortBLocal79))
#print axioms case3PortBMem79

theorem case3PortBLookup79 : case3LookupB case3BTable case3BEntry79.1 = case3BEntry79.2 := case3PortLookupMem case3BKeysNodup case3PortBMem79
#print axioms case3PortBLookup79

theorem case3PortBMem80 : case3BEntry80 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_left _ case3PortBLocal80))
#print axioms case3PortBMem80

theorem case3PortBLookup80 : case3LookupB case3BTable case3BEntry80.1 = case3BEntry80.2 := case3PortLookupMem case3BKeysNodup case3PortBMem80
#print axioms case3PortBLookup80

theorem case3PortBMem81 : case3BEntry81 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_left _ case3PortBLocal81))
#print axioms case3PortBMem81

theorem case3PortBLookup81 : case3LookupB case3BTable case3BEntry81.1 = case3BEntry81.2 := case3PortLookupMem case3BKeysNodup case3PortBMem81
#print axioms case3PortBLookup81

theorem case3PortBMem82 : case3BEntry82 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_left _ case3PortBLocal82))
#print axioms case3PortBMem82

theorem case3PortBLookup82 : case3LookupB case3BTable case3BEntry82.1 = case3BEntry82.2 := case3PortLookupMem case3BKeysNodup case3PortBMem82
#print axioms case3PortBLookup82

theorem case3PortBMem83 : case3BEntry83 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_left _ case3PortBLocal83))
#print axioms case3PortBMem83

theorem case3PortBLookup83 : case3LookupB case3BTable case3BEntry83.1 = case3BEntry83.2 := case3PortLookupMem case3BKeysNodup case3PortBMem83
#print axioms case3PortBLookup83

theorem case3PortBMem84 : case3BEntry84 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_left _ case3PortBLocal84)))
#print axioms case3PortBMem84

theorem case3PortBLookup84 : case3LookupB case3BTable case3BEntry84.1 = case3BEntry84.2 := case3PortLookupMem case3BKeysNodup case3PortBMem84
#print axioms case3PortBLookup84

theorem case3PortBMem85 : case3BEntry85 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_left _ case3PortBLocal85)))
#print axioms case3PortBMem85

theorem case3PortBLookup85 : case3LookupB case3BTable case3BEntry85.1 = case3BEntry85.2 := case3PortLookupMem case3BKeysNodup case3PortBMem85
#print axioms case3PortBLookup85

theorem case3PortBMem86 : case3BEntry86 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_left _ case3PortBLocal86)))
#print axioms case3PortBMem86

theorem case3PortBLookup86 : case3LookupB case3BTable case3BEntry86.1 = case3BEntry86.2 := case3PortLookupMem case3BKeysNodup case3PortBMem86
#print axioms case3PortBLookup86

theorem case3PortBMem87 : case3BEntry87 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_left _ case3PortBLocal87)))
#print axioms case3PortBMem87

theorem case3PortBLookup87 : case3LookupB case3BTable case3BEntry87.1 = case3BEntry87.2 := case3PortLookupMem case3BKeysNodup case3PortBMem87
#print axioms case3PortBLookup87

theorem case3PortBMem88 : case3BEntry88 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_left _ case3PortBLocal88)))
#print axioms case3PortBMem88

theorem case3PortBLookup88 : case3LookupB case3BTable case3BEntry88.1 = case3BEntry88.2 := case3PortLookupMem case3BKeysNodup case3PortBMem88
#print axioms case3PortBLookup88

theorem case3PortBMem89 : case3BEntry89 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_left _ case3PortBLocal89)))
#print axioms case3PortBMem89

theorem case3PortBLookup89 : case3LookupB case3BTable case3BEntry89.1 = case3BEntry89.2 := case3PortLookupMem case3BKeysNodup case3PortBMem89
#print axioms case3PortBLookup89

theorem case3PortBMem90 : case3BEntry90 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_left _ case3PortBLocal90)))
#print axioms case3PortBMem90

theorem case3PortBLookup90 : case3LookupB case3BTable case3BEntry90.1 = case3BEntry90.2 := case3PortLookupMem case3BKeysNodup case3PortBMem90
#print axioms case3PortBLookup90

theorem case3PortBMem91 : case3BEntry91 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_left _ case3PortBLocal91)))
#print axioms case3PortBMem91

theorem case3PortBLookup91 : case3LookupB case3BTable case3BEntry91.1 = case3BEntry91.2 := case3PortLookupMem case3BKeysNodup case3PortBMem91
#print axioms case3PortBLookup91

theorem case3PortBMem92 : case3BEntry92 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_left _ case3PortBLocal92)))
#print axioms case3PortBMem92

theorem case3PortBLookup92 : case3LookupB case3BTable case3BEntry92.1 = case3BEntry92.2 := case3PortLookupMem case3BKeysNodup case3PortBMem92
#print axioms case3PortBLookup92

theorem case3PortBMem93 : case3BEntry93 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_left _ case3PortBLocal93)))
#print axioms case3PortBMem93

theorem case3PortBLookup93 : case3LookupB case3BTable case3BEntry93.1 = case3BEntry93.2 := case3PortLookupMem case3BKeysNodup case3PortBMem93
#print axioms case3PortBLookup93

theorem case3PortBMem94 : case3BEntry94 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_left _ case3PortBLocal94)))
#print axioms case3PortBMem94

theorem case3PortBLookup94 : case3LookupB case3BTable case3BEntry94.1 = case3BEntry94.2 := case3PortLookupMem case3BKeysNodup case3PortBMem94
#print axioms case3PortBLookup94

theorem case3PortBMem95 : case3BEntry95 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_left _ case3PortBLocal95)))
#print axioms case3PortBMem95

theorem case3PortBLookup95 : case3LookupB case3BTable case3BEntry95.1 = case3BEntry95.2 := case3PortLookupMem case3BKeysNodup case3PortBMem95
#print axioms case3PortBLookup95

theorem case3PortBMem96 : case3BEntry96 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_left _ case3PortBLocal96)))
#print axioms case3PortBMem96

theorem case3PortBLookup96 : case3LookupB case3BTable case3BEntry96.1 = case3BEntry96.2 := case3PortLookupMem case3BKeysNodup case3PortBMem96
#print axioms case3PortBLookup96

theorem case3PortBMem97 : case3BEntry97 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_left _ case3PortBLocal97)))
#print axioms case3PortBMem97

theorem case3PortBLookup97 : case3LookupB case3BTable case3BEntry97.1 = case3BEntry97.2 := case3PortLookupMem case3BKeysNodup case3PortBMem97
#print axioms case3PortBLookup97

theorem case3PortBMem98 : case3BEntry98 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_left _ case3PortBLocal98)))
#print axioms case3PortBMem98

theorem case3PortBLookup98 : case3LookupB case3BTable case3BEntry98.1 = case3BEntry98.2 := case3PortLookupMem case3BKeysNodup case3PortBMem98
#print axioms case3PortBLookup98

theorem case3PortBMem99 : case3BEntry99 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_left _ case3PortBLocal99)))
#print axioms case3PortBMem99

theorem case3PortBLookup99 : case3LookupB case3BTable case3BEntry99.1 = case3BEntry99.2 := case3PortLookupMem case3BKeysNodup case3PortBMem99
#print axioms case3PortBLookup99

theorem case3PortBMem100 : case3BEntry100 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_left _ case3PortBLocal100)))
#print axioms case3PortBMem100

theorem case3PortBLookup100 : case3LookupB case3BTable case3BEntry100.1 = case3BEntry100.2 := case3PortLookupMem case3BKeysNodup case3PortBMem100
#print axioms case3PortBLookup100

theorem case3PortBMem101 : case3BEntry101 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_left _ case3PortBLocal101)))
#print axioms case3PortBMem101

theorem case3PortBLookup101 : case3LookupB case3BTable case3BEntry101.1 = case3BEntry101.2 := case3PortLookupMem case3BKeysNodup case3PortBMem101
#print axioms case3PortBLookup101

theorem case3PortBMem102 : case3BEntry102 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_left _ case3PortBLocal102)))
#print axioms case3PortBMem102

theorem case3PortBLookup102 : case3LookupB case3BTable case3BEntry102.1 = case3BEntry102.2 := case3PortLookupMem case3BKeysNodup case3PortBMem102
#print axioms case3PortBLookup102

theorem case3PortBMem103 : case3BEntry103 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_left _ case3PortBLocal103)))
#print axioms case3PortBMem103

theorem case3PortBLookup103 : case3LookupB case3BTable case3BEntry103.1 = case3BEntry103.2 := case3PortLookupMem case3BKeysNodup case3PortBMem103
#print axioms case3PortBLookup103

theorem case3PortBMem104 : case3BEntry104 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_left _ case3PortBLocal104)))
#print axioms case3PortBMem104

theorem case3PortBLookup104 : case3LookupB case3BTable case3BEntry104.1 = case3BEntry104.2 := case3PortLookupMem case3BKeysNodup case3PortBMem104
#print axioms case3PortBLookup104

theorem case3PortBMem105 : case3BEntry105 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_left _ case3PortBLocal105)))
#print axioms case3PortBMem105

theorem case3PortBLookup105 : case3LookupB case3BTable case3BEntry105.1 = case3BEntry105.2 := case3PortLookupMem case3BKeysNodup case3PortBMem105
#print axioms case3PortBLookup105

theorem case3PortBMem106 : case3BEntry106 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_left _ case3PortBLocal106)))
#print axioms case3PortBMem106

theorem case3PortBLookup106 : case3LookupB case3BTable case3BEntry106.1 = case3BEntry106.2 := case3PortLookupMem case3BKeysNodup case3PortBMem106
#print axioms case3PortBLookup106

theorem case3PortBMem107 : case3BEntry107 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_left _ case3PortBLocal107)))
#print axioms case3PortBMem107

theorem case3PortBLookup107 : case3LookupB case3BTable case3BEntry107.1 = case3BEntry107.2 := case3PortLookupMem case3BKeysNodup case3PortBMem107
#print axioms case3PortBLookup107

theorem case3PortBMem108 : case3BEntry108 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_left _ case3PortBLocal108)))
#print axioms case3PortBMem108

theorem case3PortBLookup108 : case3LookupB case3BTable case3BEntry108.1 = case3BEntry108.2 := case3PortLookupMem case3BKeysNodup case3PortBMem108
#print axioms case3PortBLookup108

theorem case3PortBMem109 : case3BEntry109 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_left _ case3PortBLocal109)))
#print axioms case3PortBMem109

theorem case3PortBLookup109 : case3LookupB case3BTable case3BEntry109.1 = case3BEntry109.2 := case3PortLookupMem case3BKeysNodup case3PortBMem109
#print axioms case3PortBLookup109

theorem case3PortBMem110 : case3BEntry110 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_left _ case3PortBLocal110)))
#print axioms case3PortBMem110

theorem case3PortBLookup110 : case3LookupB case3BTable case3BEntry110.1 = case3BEntry110.2 := case3PortLookupMem case3BKeysNodup case3PortBMem110
#print axioms case3PortBLookup110

theorem case3PortBMem111 : case3BEntry111 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_left _ case3PortBLocal111)))
#print axioms case3PortBMem111

theorem case3PortBLookup111 : case3LookupB case3BTable case3BEntry111.1 = case3BEntry111.2 := case3PortLookupMem case3BKeysNodup case3PortBMem111
#print axioms case3PortBLookup111

theorem case3PortBMem112 : case3BEntry112 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_left _ case3PortBLocal112))))
#print axioms case3PortBMem112

theorem case3PortBLookup112 : case3LookupB case3BTable case3BEntry112.1 = case3BEntry112.2 := case3PortLookupMem case3BKeysNodup case3PortBMem112
#print axioms case3PortBLookup112

theorem case3PortBMem113 : case3BEntry113 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_left _ case3PortBLocal113))))
#print axioms case3PortBMem113

theorem case3PortBLookup113 : case3LookupB case3BTable case3BEntry113.1 = case3BEntry113.2 := case3PortLookupMem case3BKeysNodup case3PortBMem113
#print axioms case3PortBLookup113

theorem case3PortBMem114 : case3BEntry114 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_left _ case3PortBLocal114))))
#print axioms case3PortBMem114

theorem case3PortBLookup114 : case3LookupB case3BTable case3BEntry114.1 = case3BEntry114.2 := case3PortLookupMem case3BKeysNodup case3PortBMem114
#print axioms case3PortBLookup114

theorem case3PortBMem115 : case3BEntry115 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_left _ case3PortBLocal115))))
#print axioms case3PortBMem115

theorem case3PortBLookup115 : case3LookupB case3BTable case3BEntry115.1 = case3BEntry115.2 := case3PortLookupMem case3BKeysNodup case3PortBMem115
#print axioms case3PortBLookup115

theorem case3PortBMem116 : case3BEntry116 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_left _ case3PortBLocal116))))
#print axioms case3PortBMem116

theorem case3PortBLookup116 : case3LookupB case3BTable case3BEntry116.1 = case3BEntry116.2 := case3PortLookupMem case3BKeysNodup case3PortBMem116
#print axioms case3PortBLookup116

theorem case3PortBMem117 : case3BEntry117 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_left _ case3PortBLocal117))))
#print axioms case3PortBMem117

theorem case3PortBLookup117 : case3LookupB case3BTable case3BEntry117.1 = case3BEntry117.2 := case3PortLookupMem case3BKeysNodup case3PortBMem117
#print axioms case3PortBLookup117

theorem case3PortBMem118 : case3BEntry118 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_left _ case3PortBLocal118))))
#print axioms case3PortBMem118

theorem case3PortBLookup118 : case3LookupB case3BTable case3BEntry118.1 = case3BEntry118.2 := case3PortLookupMem case3BKeysNodup case3PortBMem118
#print axioms case3PortBLookup118

theorem case3PortBMem119 : case3BEntry119 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_left _ case3PortBLocal119))))
#print axioms case3PortBMem119

theorem case3PortBLookup119 : case3LookupB case3BTable case3BEntry119.1 = case3BEntry119.2 := case3PortLookupMem case3BKeysNodup case3PortBMem119
#print axioms case3PortBLookup119

theorem case3PortBMem120 : case3BEntry120 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_left _ case3PortBLocal120))))
#print axioms case3PortBMem120

theorem case3PortBLookup120 : case3LookupB case3BTable case3BEntry120.1 = case3BEntry120.2 := case3PortLookupMem case3BKeysNodup case3PortBMem120
#print axioms case3PortBLookup120

theorem case3PortBMem121 : case3BEntry121 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_left _ case3PortBLocal121))))
#print axioms case3PortBMem121

theorem case3PortBLookup121 : case3LookupB case3BTable case3BEntry121.1 = case3BEntry121.2 := case3PortLookupMem case3BKeysNodup case3PortBMem121
#print axioms case3PortBLookup121

theorem case3PortBMem122 : case3BEntry122 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_left _ case3PortBLocal122))))
#print axioms case3PortBMem122

theorem case3PortBLookup122 : case3LookupB case3BTable case3BEntry122.1 = case3BEntry122.2 := case3PortLookupMem case3BKeysNodup case3PortBMem122
#print axioms case3PortBLookup122

theorem case3PortBMem123 : case3BEntry123 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_left _ case3PortBLocal123))))
#print axioms case3PortBMem123

theorem case3PortBLookup123 : case3LookupB case3BTable case3BEntry123.1 = case3BEntry123.2 := case3PortLookupMem case3BKeysNodup case3PortBMem123
#print axioms case3PortBLookup123

theorem case3PortBMem124 : case3BEntry124 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_left _ case3PortBLocal124))))
#print axioms case3PortBMem124

theorem case3PortBLookup124 : case3LookupB case3BTable case3BEntry124.1 = case3BEntry124.2 := case3PortLookupMem case3BKeysNodup case3PortBMem124
#print axioms case3PortBLookup124

theorem case3PortBMem125 : case3BEntry125 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_left _ case3PortBLocal125))))
#print axioms case3PortBMem125

theorem case3PortBLookup125 : case3LookupB case3BTable case3BEntry125.1 = case3BEntry125.2 := case3PortLookupMem case3BKeysNodup case3PortBMem125
#print axioms case3PortBLookup125

theorem case3PortBMem126 : case3BEntry126 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_left _ case3PortBLocal126))))
#print axioms case3PortBMem126

theorem case3PortBLookup126 : case3LookupB case3BTable case3BEntry126.1 = case3BEntry126.2 := case3PortLookupMem case3BKeysNodup case3PortBMem126
#print axioms case3PortBLookup126

theorem case3PortBMem127 : case3BEntry127 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_left _ case3PortBLocal127))))
#print axioms case3PortBMem127

theorem case3PortBLookup127 : case3LookupB case3BTable case3BEntry127.1 = case3BEntry127.2 := case3PortLookupMem case3BKeysNodup case3PortBMem127
#print axioms case3PortBLookup127

theorem case3PortBMem128 : case3BEntry128 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_left _ case3PortBLocal128))))
#print axioms case3PortBMem128

theorem case3PortBLookup128 : case3LookupB case3BTable case3BEntry128.1 = case3BEntry128.2 := case3PortLookupMem case3BKeysNodup case3PortBMem128
#print axioms case3PortBLookup128

theorem case3PortBMem129 : case3BEntry129 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_left _ case3PortBLocal129))))
#print axioms case3PortBMem129

theorem case3PortBLookup129 : case3LookupB case3BTable case3BEntry129.1 = case3BEntry129.2 := case3PortLookupMem case3BKeysNodup case3PortBMem129
#print axioms case3PortBLookup129

theorem case3PortBMem130 : case3BEntry130 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_left _ case3PortBLocal130))))
#print axioms case3PortBMem130

theorem case3PortBLookup130 : case3LookupB case3BTable case3BEntry130.1 = case3BEntry130.2 := case3PortLookupMem case3BKeysNodup case3PortBMem130
#print axioms case3PortBLookup130

theorem case3PortBMem131 : case3BEntry131 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_left _ case3PortBLocal131))))
#print axioms case3PortBMem131

theorem case3PortBLookup131 : case3LookupB case3BTable case3BEntry131.1 = case3BEntry131.2 := case3PortLookupMem case3BKeysNodup case3PortBMem131
#print axioms case3PortBLookup131

theorem case3PortBMem132 : case3BEntry132 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_left _ case3PortBLocal132))))
#print axioms case3PortBMem132

theorem case3PortBLookup132 : case3LookupB case3BTable case3BEntry132.1 = case3BEntry132.2 := case3PortLookupMem case3BKeysNodup case3PortBMem132
#print axioms case3PortBLookup132

theorem case3PortBMem133 : case3BEntry133 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_left _ case3PortBLocal133))))
#print axioms case3PortBMem133

theorem case3PortBLookup133 : case3LookupB case3BTable case3BEntry133.1 = case3BEntry133.2 := case3PortLookupMem case3BKeysNodup case3PortBMem133
#print axioms case3PortBLookup133

theorem case3PortBMem134 : case3BEntry134 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_left _ case3PortBLocal134))))
#print axioms case3PortBMem134

theorem case3PortBLookup134 : case3LookupB case3BTable case3BEntry134.1 = case3BEntry134.2 := case3PortLookupMem case3BKeysNodup case3PortBMem134
#print axioms case3PortBLookup134

theorem case3PortBMem135 : case3BEntry135 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_left _ case3PortBLocal135))))
#print axioms case3PortBMem135

theorem case3PortBLookup135 : case3LookupB case3BTable case3BEntry135.1 = case3BEntry135.2 := case3PortLookupMem case3BKeysNodup case3PortBMem135
#print axioms case3PortBLookup135

theorem case3PortBMem136 : case3BEntry136 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_left _ case3PortBLocal136))))
#print axioms case3PortBMem136

theorem case3PortBLookup136 : case3LookupB case3BTable case3BEntry136.1 = case3BEntry136.2 := case3PortLookupMem case3BKeysNodup case3PortBMem136
#print axioms case3PortBLookup136

theorem case3PortBMem137 : case3BEntry137 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_left _ case3PortBLocal137))))
#print axioms case3PortBMem137

theorem case3PortBLookup137 : case3LookupB case3BTable case3BEntry137.1 = case3BEntry137.2 := case3PortLookupMem case3BKeysNodup case3PortBMem137
#print axioms case3PortBLookup137

theorem case3PortBMem138 : case3BEntry138 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_left _ case3PortBLocal138))))
#print axioms case3PortBMem138

theorem case3PortBLookup138 : case3LookupB case3BTable case3BEntry138.1 = case3BEntry138.2 := case3PortLookupMem case3BKeysNodup case3PortBMem138
#print axioms case3PortBLookup138

theorem case3PortBMem139 : case3BEntry139 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_left _ case3PortBLocal139))))
#print axioms case3PortBMem139

theorem case3PortBLookup139 : case3LookupB case3BTable case3BEntry139.1 = case3BEntry139.2 := case3PortLookupMem case3BKeysNodup case3PortBMem139
#print axioms case3PortBLookup139

theorem case3PortBMem140 : case3BEntry140 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_left _ case3PortBLocal140)))))
#print axioms case3PortBMem140

theorem case3PortBLookup140 : case3LookupB case3BTable case3BEntry140.1 = case3BEntry140.2 := case3PortLookupMem case3BKeysNodup case3PortBMem140
#print axioms case3PortBLookup140

theorem case3PortBMem141 : case3BEntry141 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_left _ case3PortBLocal141)))))
#print axioms case3PortBMem141

theorem case3PortBLookup141 : case3LookupB case3BTable case3BEntry141.1 = case3BEntry141.2 := case3PortLookupMem case3BKeysNodup case3PortBMem141
#print axioms case3PortBLookup141

theorem case3PortBMem142 : case3BEntry142 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_left _ case3PortBLocal142)))))
#print axioms case3PortBMem142

theorem case3PortBLookup142 : case3LookupB case3BTable case3BEntry142.1 = case3BEntry142.2 := case3PortLookupMem case3BKeysNodup case3PortBMem142
#print axioms case3PortBLookup142

theorem case3PortBMem143 : case3BEntry143 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_left _ case3PortBLocal143)))))
#print axioms case3PortBMem143

theorem case3PortBLookup143 : case3LookupB case3BTable case3BEntry143.1 = case3BEntry143.2 := case3PortLookupMem case3BKeysNodup case3PortBMem143
#print axioms case3PortBLookup143

theorem case3PortBMem144 : case3BEntry144 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_left _ case3PortBLocal144)))))
#print axioms case3PortBMem144

theorem case3PortBLookup144 : case3LookupB case3BTable case3BEntry144.1 = case3BEntry144.2 := case3PortLookupMem case3BKeysNodup case3PortBMem144
#print axioms case3PortBLookup144

theorem case3PortBMem145 : case3BEntry145 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_left _ case3PortBLocal145)))))
#print axioms case3PortBMem145

theorem case3PortBLookup145 : case3LookupB case3BTable case3BEntry145.1 = case3BEntry145.2 := case3PortLookupMem case3BKeysNodup case3PortBMem145
#print axioms case3PortBLookup145

theorem case3PortBMem146 : case3BEntry146 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_left _ case3PortBLocal146)))))
#print axioms case3PortBMem146

theorem case3PortBLookup146 : case3LookupB case3BTable case3BEntry146.1 = case3BEntry146.2 := case3PortLookupMem case3BKeysNodup case3PortBMem146
#print axioms case3PortBLookup146

theorem case3PortBMem147 : case3BEntry147 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_left _ case3PortBLocal147)))))
#print axioms case3PortBMem147

theorem case3PortBLookup147 : case3LookupB case3BTable case3BEntry147.1 = case3BEntry147.2 := case3PortLookupMem case3BKeysNodup case3PortBMem147
#print axioms case3PortBLookup147

theorem case3PortBMem148 : case3BEntry148 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_left _ case3PortBLocal148)))))
#print axioms case3PortBMem148

theorem case3PortBLookup148 : case3LookupB case3BTable case3BEntry148.1 = case3BEntry148.2 := case3PortLookupMem case3BKeysNodup case3PortBMem148
#print axioms case3PortBLookup148

theorem case3PortBMem149 : case3BEntry149 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_left _ case3PortBLocal149)))))
#print axioms case3PortBMem149

theorem case3PortBLookup149 : case3LookupB case3BTable case3BEntry149.1 = case3BEntry149.2 := case3PortLookupMem case3BKeysNodup case3PortBMem149
#print axioms case3PortBLookup149

theorem case3PortBMem150 : case3BEntry150 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_left _ case3PortBLocal150)))))
#print axioms case3PortBMem150

theorem case3PortBLookup150 : case3LookupB case3BTable case3BEntry150.1 = case3BEntry150.2 := case3PortLookupMem case3BKeysNodup case3PortBMem150
#print axioms case3PortBLookup150

theorem case3PortBMem151 : case3BEntry151 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_left _ case3PortBLocal151)))))
#print axioms case3PortBMem151

theorem case3PortBLookup151 : case3LookupB case3BTable case3BEntry151.1 = case3BEntry151.2 := case3PortLookupMem case3BKeysNodup case3PortBMem151
#print axioms case3PortBLookup151

theorem case3PortBMem152 : case3BEntry152 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_left _ case3PortBLocal152)))))
#print axioms case3PortBMem152

theorem case3PortBLookup152 : case3LookupB case3BTable case3BEntry152.1 = case3BEntry152.2 := case3PortLookupMem case3BKeysNodup case3PortBMem152
#print axioms case3PortBLookup152

theorem case3PortBMem153 : case3BEntry153 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_left _ case3PortBLocal153)))))
#print axioms case3PortBMem153

theorem case3PortBLookup153 : case3LookupB case3BTable case3BEntry153.1 = case3BEntry153.2 := case3PortLookupMem case3BKeysNodup case3PortBMem153
#print axioms case3PortBLookup153

theorem case3PortBMem154 : case3BEntry154 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_left _ case3PortBLocal154)))))
#print axioms case3PortBMem154

theorem case3PortBLookup154 : case3LookupB case3BTable case3BEntry154.1 = case3BEntry154.2 := case3PortLookupMem case3BKeysNodup case3PortBMem154
#print axioms case3PortBLookup154

theorem case3PortBMem155 : case3BEntry155 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_left _ case3PortBLocal155)))))
#print axioms case3PortBMem155

theorem case3PortBLookup155 : case3LookupB case3BTable case3BEntry155.1 = case3BEntry155.2 := case3PortLookupMem case3BKeysNodup case3PortBMem155
#print axioms case3PortBLookup155

theorem case3PortBMem156 : case3BEntry156 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_left _ case3PortBLocal156)))))
#print axioms case3PortBMem156

theorem case3PortBLookup156 : case3LookupB case3BTable case3BEntry156.1 = case3BEntry156.2 := case3PortLookupMem case3BKeysNodup case3PortBMem156
#print axioms case3PortBLookup156

theorem case3PortBMem157 : case3BEntry157 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_left _ case3PortBLocal157)))))
#print axioms case3PortBMem157

theorem case3PortBLookup157 : case3LookupB case3BTable case3BEntry157.1 = case3BEntry157.2 := case3PortLookupMem case3BKeysNodup case3PortBMem157
#print axioms case3PortBLookup157

theorem case3PortBMem158 : case3BEntry158 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_left _ case3PortBLocal158)))))
#print axioms case3PortBMem158

theorem case3PortBLookup158 : case3LookupB case3BTable case3BEntry158.1 = case3BEntry158.2 := case3PortLookupMem case3BKeysNodup case3PortBMem158
#print axioms case3PortBLookup158

theorem case3PortBMem159 : case3BEntry159 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_left _ case3PortBLocal159)))))
#print axioms case3PortBMem159

theorem case3PortBLookup159 : case3LookupB case3BTable case3BEntry159.1 = case3BEntry159.2 := case3PortLookupMem case3BKeysNodup case3PortBMem159
#print axioms case3PortBLookup159

theorem case3PortBMem160 : case3BEntry160 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_left _ case3PortBLocal160)))))
#print axioms case3PortBMem160

theorem case3PortBLookup160 : case3LookupB case3BTable case3BEntry160.1 = case3BEntry160.2 := case3PortLookupMem case3BKeysNodup case3PortBMem160
#print axioms case3PortBLookup160

theorem case3PortBMem161 : case3BEntry161 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_left _ case3PortBLocal161)))))
#print axioms case3PortBMem161

theorem case3PortBLookup161 : case3LookupB case3BTable case3BEntry161.1 = case3BEntry161.2 := case3PortLookupMem case3BKeysNodup case3PortBMem161
#print axioms case3PortBLookup161

theorem case3PortBMem162 : case3BEntry162 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_left _ case3PortBLocal162)))))
#print axioms case3PortBMem162

theorem case3PortBLookup162 : case3LookupB case3BTable case3BEntry162.1 = case3BEntry162.2 := case3PortLookupMem case3BKeysNodup case3PortBMem162
#print axioms case3PortBLookup162

theorem case3PortBMem163 : case3BEntry163 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_left _ case3PortBLocal163)))))
#print axioms case3PortBMem163

theorem case3PortBLookup163 : case3LookupB case3BTable case3BEntry163.1 = case3BEntry163.2 := case3PortLookupMem case3BKeysNodup case3PortBMem163
#print axioms case3PortBLookup163

theorem case3PortBMem164 : case3BEntry164 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_left _ case3PortBLocal164)))))
#print axioms case3PortBMem164

theorem case3PortBLookup164 : case3LookupB case3BTable case3BEntry164.1 = case3BEntry164.2 := case3PortLookupMem case3BKeysNodup case3PortBMem164
#print axioms case3PortBLookup164

theorem case3PortBMem165 : case3BEntry165 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_left _ case3PortBLocal165)))))
#print axioms case3PortBMem165

theorem case3PortBLookup165 : case3LookupB case3BTable case3BEntry165.1 = case3BEntry165.2 := case3PortLookupMem case3BKeysNodup case3PortBMem165
#print axioms case3PortBLookup165

theorem case3PortBMem166 : case3BEntry166 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_left _ case3PortBLocal166)))))
#print axioms case3PortBMem166

theorem case3PortBLookup166 : case3LookupB case3BTable case3BEntry166.1 = case3BEntry166.2 := case3PortLookupMem case3BKeysNodup case3PortBMem166
#print axioms case3PortBLookup166

theorem case3PortBMem167 : case3BEntry167 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_left _ case3PortBLocal167)))))
#print axioms case3PortBMem167

theorem case3PortBLookup167 : case3LookupB case3BTable case3BEntry167.1 = case3BEntry167.2 := case3PortLookupMem case3BKeysNodup case3PortBMem167
#print axioms case3PortBLookup167

theorem case3PortBMem168 : case3BEntry168 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_left _ case3PortBLocal168))))))
#print axioms case3PortBMem168

theorem case3PortBLookup168 : case3LookupB case3BTable case3BEntry168.1 = case3BEntry168.2 := case3PortLookupMem case3BKeysNodup case3PortBMem168
#print axioms case3PortBLookup168

theorem case3PortBMem169 : case3BEntry169 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_left _ case3PortBLocal169))))))
#print axioms case3PortBMem169

theorem case3PortBLookup169 : case3LookupB case3BTable case3BEntry169.1 = case3BEntry169.2 := case3PortLookupMem case3BKeysNodup case3PortBMem169
#print axioms case3PortBLookup169

theorem case3PortBMem170 : case3BEntry170 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_left _ case3PortBLocal170))))))
#print axioms case3PortBMem170

theorem case3PortBLookup170 : case3LookupB case3BTable case3BEntry170.1 = case3BEntry170.2 := case3PortLookupMem case3BKeysNodup case3PortBMem170
#print axioms case3PortBLookup170

theorem case3PortBMem171 : case3BEntry171 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_left _ case3PortBLocal171))))))
#print axioms case3PortBMem171

theorem case3PortBLookup171 : case3LookupB case3BTable case3BEntry171.1 = case3BEntry171.2 := case3PortLookupMem case3BKeysNodup case3PortBMem171
#print axioms case3PortBLookup171

theorem case3PortBMem172 : case3BEntry172 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_left _ case3PortBLocal172))))))
#print axioms case3PortBMem172

theorem case3PortBLookup172 : case3LookupB case3BTable case3BEntry172.1 = case3BEntry172.2 := case3PortLookupMem case3BKeysNodup case3PortBMem172
#print axioms case3PortBLookup172

theorem case3PortBMem173 : case3BEntry173 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_left _ case3PortBLocal173))))))
#print axioms case3PortBMem173

theorem case3PortBLookup173 : case3LookupB case3BTable case3BEntry173.1 = case3BEntry173.2 := case3PortLookupMem case3BKeysNodup case3PortBMem173
#print axioms case3PortBLookup173

theorem case3PortBMem174 : case3BEntry174 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_left _ case3PortBLocal174))))))
#print axioms case3PortBMem174

theorem case3PortBLookup174 : case3LookupB case3BTable case3BEntry174.1 = case3BEntry174.2 := case3PortLookupMem case3BKeysNodup case3PortBMem174
#print axioms case3PortBLookup174

theorem case3PortBMem175 : case3BEntry175 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_left _ case3PortBLocal175))))))
#print axioms case3PortBMem175

theorem case3PortBLookup175 : case3LookupB case3BTable case3BEntry175.1 = case3BEntry175.2 := case3PortLookupMem case3BKeysNodup case3PortBMem175
#print axioms case3PortBLookup175

theorem case3PortBMem176 : case3BEntry176 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_left _ case3PortBLocal176))))))
#print axioms case3PortBMem176

theorem case3PortBLookup176 : case3LookupB case3BTable case3BEntry176.1 = case3BEntry176.2 := case3PortLookupMem case3BKeysNodup case3PortBMem176
#print axioms case3PortBLookup176

theorem case3PortBMem177 : case3BEntry177 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_left _ case3PortBLocal177))))))
#print axioms case3PortBMem177

theorem case3PortBLookup177 : case3LookupB case3BTable case3BEntry177.1 = case3BEntry177.2 := case3PortLookupMem case3BKeysNodup case3PortBMem177
#print axioms case3PortBLookup177

theorem case3PortBMem178 : case3BEntry178 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_left _ case3PortBLocal178))))))
#print axioms case3PortBMem178

theorem case3PortBLookup178 : case3LookupB case3BTable case3BEntry178.1 = case3BEntry178.2 := case3PortLookupMem case3BKeysNodup case3PortBMem178
#print axioms case3PortBLookup178

theorem case3PortBMem179 : case3BEntry179 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_left _ case3PortBLocal179))))))
#print axioms case3PortBMem179

theorem case3PortBLookup179 : case3LookupB case3BTable case3BEntry179.1 = case3BEntry179.2 := case3PortLookupMem case3BKeysNodup case3PortBMem179
#print axioms case3PortBLookup179

theorem case3PortBMem180 : case3BEntry180 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_left _ case3PortBLocal180))))))
#print axioms case3PortBMem180

theorem case3PortBLookup180 : case3LookupB case3BTable case3BEntry180.1 = case3BEntry180.2 := case3PortLookupMem case3BKeysNodup case3PortBMem180
#print axioms case3PortBLookup180

theorem case3PortBMem181 : case3BEntry181 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_left _ case3PortBLocal181))))))
#print axioms case3PortBMem181

theorem case3PortBLookup181 : case3LookupB case3BTable case3BEntry181.1 = case3BEntry181.2 := case3PortLookupMem case3BKeysNodup case3PortBMem181
#print axioms case3PortBLookup181

theorem case3PortBMem182 : case3BEntry182 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_left _ case3PortBLocal182))))))
#print axioms case3PortBMem182

theorem case3PortBLookup182 : case3LookupB case3BTable case3BEntry182.1 = case3BEntry182.2 := case3PortLookupMem case3BKeysNodup case3PortBMem182
#print axioms case3PortBLookup182

theorem case3PortBMem183 : case3BEntry183 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_left _ case3PortBLocal183))))))
#print axioms case3PortBMem183

theorem case3PortBLookup183 : case3LookupB case3BTable case3BEntry183.1 = case3BEntry183.2 := case3PortLookupMem case3BKeysNodup case3PortBMem183
#print axioms case3PortBLookup183

theorem case3PortBMem184 : case3BEntry184 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_left _ case3PortBLocal184))))))
#print axioms case3PortBMem184

theorem case3PortBLookup184 : case3LookupB case3BTable case3BEntry184.1 = case3BEntry184.2 := case3PortLookupMem case3BKeysNodup case3PortBMem184
#print axioms case3PortBLookup184

theorem case3PortBMem185 : case3BEntry185 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_left _ case3PortBLocal185))))))
#print axioms case3PortBMem185

theorem case3PortBLookup185 : case3LookupB case3BTable case3BEntry185.1 = case3BEntry185.2 := case3PortLookupMem case3BKeysNodup case3PortBMem185
#print axioms case3PortBLookup185

theorem case3PortBMem186 : case3BEntry186 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_left _ case3PortBLocal186))))))
#print axioms case3PortBMem186

theorem case3PortBLookup186 : case3LookupB case3BTable case3BEntry186.1 = case3BEntry186.2 := case3PortLookupMem case3BKeysNodup case3PortBMem186
#print axioms case3PortBLookup186

theorem case3PortBMem187 : case3BEntry187 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_left _ case3PortBLocal187))))))
#print axioms case3PortBMem187

theorem case3PortBLookup187 : case3LookupB case3BTable case3BEntry187.1 = case3BEntry187.2 := case3PortLookupMem case3BKeysNodup case3PortBMem187
#print axioms case3PortBLookup187

theorem case3PortBMem188 : case3BEntry188 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_left _ case3PortBLocal188))))))
#print axioms case3PortBMem188

theorem case3PortBLookup188 : case3LookupB case3BTable case3BEntry188.1 = case3BEntry188.2 := case3PortLookupMem case3BKeysNodup case3PortBMem188
#print axioms case3PortBLookup188

theorem case3PortBMem189 : case3BEntry189 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_left _ case3PortBLocal189))))))
#print axioms case3PortBMem189

theorem case3PortBLookup189 : case3LookupB case3BTable case3BEntry189.1 = case3BEntry189.2 := case3PortLookupMem case3BKeysNodup case3PortBMem189
#print axioms case3PortBLookup189

theorem case3PortBMem190 : case3BEntry190 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_left _ case3PortBLocal190))))))
#print axioms case3PortBMem190

theorem case3PortBLookup190 : case3LookupB case3BTable case3BEntry190.1 = case3BEntry190.2 := case3PortLookupMem case3BKeysNodup case3PortBMem190
#print axioms case3PortBLookup190

theorem case3PortBMem191 : case3BEntry191 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_left _ case3PortBLocal191))))))
#print axioms case3PortBMem191

theorem case3PortBLookup191 : case3LookupB case3BTable case3BEntry191.1 = case3BEntry191.2 := case3PortLookupMem case3BKeysNodup case3PortBMem191
#print axioms case3PortBLookup191

theorem case3PortBMem192 : case3BEntry192 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_left _ case3PortBLocal192))))))
#print axioms case3PortBMem192

theorem case3PortBLookup192 : case3LookupB case3BTable case3BEntry192.1 = case3BEntry192.2 := case3PortLookupMem case3BKeysNodup case3PortBMem192
#print axioms case3PortBLookup192

theorem case3PortBMem193 : case3BEntry193 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_left _ case3PortBLocal193))))))
#print axioms case3PortBMem193

theorem case3PortBLookup193 : case3LookupB case3BTable case3BEntry193.1 = case3BEntry193.2 := case3PortLookupMem case3BKeysNodup case3PortBMem193
#print axioms case3PortBLookup193

theorem case3PortBMem194 : case3BEntry194 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_left _ case3PortBLocal194))))))
#print axioms case3PortBMem194

theorem case3PortBLookup194 : case3LookupB case3BTable case3BEntry194.1 = case3BEntry194.2 := case3PortLookupMem case3BKeysNodup case3PortBMem194
#print axioms case3PortBLookup194

theorem case3PortBMem195 : case3BEntry195 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_left _ case3PortBLocal195))))))
#print axioms case3PortBMem195

theorem case3PortBLookup195 : case3LookupB case3BTable case3BEntry195.1 = case3BEntry195.2 := case3PortLookupMem case3BKeysNodup case3PortBMem195
#print axioms case3PortBLookup195

theorem case3PortBMem196 : case3BEntry196 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_left _ case3PortBLocal196)))))))
#print axioms case3PortBMem196

theorem case3PortBLookup196 : case3LookupB case3BTable case3BEntry196.1 = case3BEntry196.2 := case3PortLookupMem case3BKeysNodup case3PortBMem196
#print axioms case3PortBLookup196

theorem case3PortBMem197 : case3BEntry197 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_left _ case3PortBLocal197)))))))
#print axioms case3PortBMem197

theorem case3PortBLookup197 : case3LookupB case3BTable case3BEntry197.1 = case3BEntry197.2 := case3PortLookupMem case3BKeysNodup case3PortBMem197
#print axioms case3PortBLookup197

theorem case3PortBMem198 : case3BEntry198 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_left _ case3PortBLocal198)))))))
#print axioms case3PortBMem198

theorem case3PortBLookup198 : case3LookupB case3BTable case3BEntry198.1 = case3BEntry198.2 := case3PortLookupMem case3BKeysNodup case3PortBMem198
#print axioms case3PortBLookup198

theorem case3PortBMem199 : case3BEntry199 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_left _ case3PortBLocal199)))))))
#print axioms case3PortBMem199

theorem case3PortBLookup199 : case3LookupB case3BTable case3BEntry199.1 = case3BEntry199.2 := case3PortLookupMem case3BKeysNodup case3PortBMem199
#print axioms case3PortBLookup199

theorem case3PortBMem200 : case3BEntry200 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_left _ case3PortBLocal200)))))))
#print axioms case3PortBMem200

theorem case3PortBLookup200 : case3LookupB case3BTable case3BEntry200.1 = case3BEntry200.2 := case3PortLookupMem case3BKeysNodup case3PortBMem200
#print axioms case3PortBLookup200

theorem case3PortBMem201 : case3BEntry201 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_left _ case3PortBLocal201)))))))
#print axioms case3PortBMem201

theorem case3PortBLookup201 : case3LookupB case3BTable case3BEntry201.1 = case3BEntry201.2 := case3PortLookupMem case3BKeysNodup case3PortBMem201
#print axioms case3PortBLookup201

theorem case3PortBMem202 : case3BEntry202 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_left _ case3PortBLocal202)))))))
#print axioms case3PortBMem202

theorem case3PortBLookup202 : case3LookupB case3BTable case3BEntry202.1 = case3BEntry202.2 := case3PortLookupMem case3BKeysNodup case3PortBMem202
#print axioms case3PortBLookup202

theorem case3PortBMem203 : case3BEntry203 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_left _ case3PortBLocal203)))))))
#print axioms case3PortBMem203

theorem case3PortBLookup203 : case3LookupB case3BTable case3BEntry203.1 = case3BEntry203.2 := case3PortLookupMem case3BKeysNodup case3PortBMem203
#print axioms case3PortBLookup203

theorem case3PortBMem204 : case3BEntry204 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_left _ case3PortBLocal204)))))))
#print axioms case3PortBMem204

theorem case3PortBLookup204 : case3LookupB case3BTable case3BEntry204.1 = case3BEntry204.2 := case3PortLookupMem case3BKeysNodup case3PortBMem204
#print axioms case3PortBLookup204

theorem case3PortBMem205 : case3BEntry205 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_left _ case3PortBLocal205)))))))
#print axioms case3PortBMem205

theorem case3PortBLookup205 : case3LookupB case3BTable case3BEntry205.1 = case3BEntry205.2 := case3PortLookupMem case3BKeysNodup case3PortBMem205
#print axioms case3PortBLookup205

theorem case3PortBMem206 : case3BEntry206 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_left _ case3PortBLocal206)))))))
#print axioms case3PortBMem206

theorem case3PortBLookup206 : case3LookupB case3BTable case3BEntry206.1 = case3BEntry206.2 := case3PortLookupMem case3BKeysNodup case3PortBMem206
#print axioms case3PortBLookup206

theorem case3PortBMem207 : case3BEntry207 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_left _ case3PortBLocal207)))))))
#print axioms case3PortBMem207

theorem case3PortBLookup207 : case3LookupB case3BTable case3BEntry207.1 = case3BEntry207.2 := case3PortLookupMem case3BKeysNodup case3PortBMem207
#print axioms case3PortBLookup207

theorem case3PortBMem208 : case3BEntry208 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_left _ case3PortBLocal208)))))))
#print axioms case3PortBMem208

theorem case3PortBLookup208 : case3LookupB case3BTable case3BEntry208.1 = case3BEntry208.2 := case3PortLookupMem case3BKeysNodup case3PortBMem208
#print axioms case3PortBLookup208

theorem case3PortBMem209 : case3BEntry209 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_left _ case3PortBLocal209)))))))
#print axioms case3PortBMem209

theorem case3PortBLookup209 : case3LookupB case3BTable case3BEntry209.1 = case3BEntry209.2 := case3PortLookupMem case3BKeysNodup case3PortBMem209
#print axioms case3PortBLookup209

theorem case3PortBMem210 : case3BEntry210 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_left _ case3PortBLocal210)))))))
#print axioms case3PortBMem210

theorem case3PortBLookup210 : case3LookupB case3BTable case3BEntry210.1 = case3BEntry210.2 := case3PortLookupMem case3BKeysNodup case3PortBMem210
#print axioms case3PortBLookup210

theorem case3PortBMem211 : case3BEntry211 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_left _ case3PortBLocal211)))))))
#print axioms case3PortBMem211

theorem case3PortBLookup211 : case3LookupB case3BTable case3BEntry211.1 = case3BEntry211.2 := case3PortLookupMem case3BKeysNodup case3PortBMem211
#print axioms case3PortBLookup211

theorem case3PortBMem212 : case3BEntry212 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_left _ case3PortBLocal212)))))))
#print axioms case3PortBMem212

theorem case3PortBLookup212 : case3LookupB case3BTable case3BEntry212.1 = case3BEntry212.2 := case3PortLookupMem case3BKeysNodup case3PortBMem212
#print axioms case3PortBLookup212

theorem case3PortBMem213 : case3BEntry213 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_left _ case3PortBLocal213)))))))
#print axioms case3PortBMem213

theorem case3PortBLookup213 : case3LookupB case3BTable case3BEntry213.1 = case3BEntry213.2 := case3PortLookupMem case3BKeysNodup case3PortBMem213
#print axioms case3PortBLookup213

theorem case3PortBMem214 : case3BEntry214 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_left _ case3PortBLocal214)))))))
#print axioms case3PortBMem214

theorem case3PortBLookup214 : case3LookupB case3BTable case3BEntry214.1 = case3BEntry214.2 := case3PortLookupMem case3BKeysNodup case3PortBMem214
#print axioms case3PortBLookup214

theorem case3PortBMem215 : case3BEntry215 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_left _ case3PortBLocal215)))))))
#print axioms case3PortBMem215

theorem case3PortBLookup215 : case3LookupB case3BTable case3BEntry215.1 = case3BEntry215.2 := case3PortLookupMem case3BKeysNodup case3PortBMem215
#print axioms case3PortBLookup215

theorem case3PortBMem216 : case3BEntry216 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_left _ case3PortBLocal216)))))))
#print axioms case3PortBMem216

theorem case3PortBLookup216 : case3LookupB case3BTable case3BEntry216.1 = case3BEntry216.2 := case3PortLookupMem case3BKeysNodup case3PortBMem216
#print axioms case3PortBLookup216

theorem case3PortBMem217 : case3BEntry217 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_left _ case3PortBLocal217)))))))
#print axioms case3PortBMem217

theorem case3PortBLookup217 : case3LookupB case3BTable case3BEntry217.1 = case3BEntry217.2 := case3PortLookupMem case3BKeysNodup case3PortBMem217
#print axioms case3PortBLookup217

theorem case3PortBMem218 : case3BEntry218 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_left _ case3PortBLocal218)))))))
#print axioms case3PortBMem218

theorem case3PortBLookup218 : case3LookupB case3BTable case3BEntry218.1 = case3BEntry218.2 := case3PortLookupMem case3BKeysNodup case3PortBMem218
#print axioms case3PortBLookup218

theorem case3PortBMem219 : case3BEntry219 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_left _ case3PortBLocal219)))))))
#print axioms case3PortBMem219

theorem case3PortBLookup219 : case3LookupB case3BTable case3BEntry219.1 = case3BEntry219.2 := case3PortLookupMem case3BKeysNodup case3PortBMem219
#print axioms case3PortBLookup219

theorem case3PortBMem220 : case3BEntry220 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_left _ case3PortBLocal220)))))))
#print axioms case3PortBMem220

theorem case3PortBLookup220 : case3LookupB case3BTable case3BEntry220.1 = case3BEntry220.2 := case3PortLookupMem case3BKeysNodup case3PortBMem220
#print axioms case3PortBLookup220

theorem case3PortBMem221 : case3BEntry221 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_left _ case3PortBLocal221)))))))
#print axioms case3PortBMem221

theorem case3PortBLookup221 : case3LookupB case3BTable case3BEntry221.1 = case3BEntry221.2 := case3PortLookupMem case3BKeysNodup case3PortBMem221
#print axioms case3PortBLookup221

theorem case3PortBMem222 : case3BEntry222 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_left _ case3PortBLocal222)))))))
#print axioms case3PortBMem222

theorem case3PortBLookup222 : case3LookupB case3BTable case3BEntry222.1 = case3BEntry222.2 := case3PortLookupMem case3BKeysNodup case3PortBMem222
#print axioms case3PortBLookup222

theorem case3PortBMem223 : case3BEntry223 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_left _ case3PortBLocal223)))))))
#print axioms case3PortBMem223

theorem case3PortBLookup223 : case3LookupB case3BTable case3BEntry223.1 = case3BEntry223.2 := case3PortLookupMem case3BKeysNodup case3PortBMem223
#print axioms case3PortBLookup223

theorem case3PortBMem224 : case3BEntry224 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_left _ case3PortBLocal224))))))))
#print axioms case3PortBMem224

theorem case3PortBLookup224 : case3LookupB case3BTable case3BEntry224.1 = case3BEntry224.2 := case3PortLookupMem case3BKeysNodup case3PortBMem224
#print axioms case3PortBLookup224

theorem case3PortBMem225 : case3BEntry225 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_left _ case3PortBLocal225))))))))
#print axioms case3PortBMem225

theorem case3PortBLookup225 : case3LookupB case3BTable case3BEntry225.1 = case3BEntry225.2 := case3PortLookupMem case3BKeysNodup case3PortBMem225
#print axioms case3PortBLookup225

theorem case3PortBMem226 : case3BEntry226 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_left _ case3PortBLocal226))))))))
#print axioms case3PortBMem226

theorem case3PortBLookup226 : case3LookupB case3BTable case3BEntry226.1 = case3BEntry226.2 := case3PortLookupMem case3BKeysNodup case3PortBMem226
#print axioms case3PortBLookup226

theorem case3PortBMem227 : case3BEntry227 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_left _ case3PortBLocal227))))))))
#print axioms case3PortBMem227

theorem case3PortBLookup227 : case3LookupB case3BTable case3BEntry227.1 = case3BEntry227.2 := case3PortLookupMem case3BKeysNodup case3PortBMem227
#print axioms case3PortBLookup227

theorem case3PortBMem228 : case3BEntry228 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_left _ case3PortBLocal228))))))))
#print axioms case3PortBMem228

theorem case3PortBLookup228 : case3LookupB case3BTable case3BEntry228.1 = case3BEntry228.2 := case3PortLookupMem case3BKeysNodup case3PortBMem228
#print axioms case3PortBLookup228

theorem case3PortBMem229 : case3BEntry229 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_left _ case3PortBLocal229))))))))
#print axioms case3PortBMem229

theorem case3PortBLookup229 : case3LookupB case3BTable case3BEntry229.1 = case3BEntry229.2 := case3PortLookupMem case3BKeysNodup case3PortBMem229
#print axioms case3PortBLookup229

theorem case3PortBMem230 : case3BEntry230 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_left _ case3PortBLocal230))))))))
#print axioms case3PortBMem230

theorem case3PortBLookup230 : case3LookupB case3BTable case3BEntry230.1 = case3BEntry230.2 := case3PortLookupMem case3BKeysNodup case3PortBMem230
#print axioms case3PortBLookup230

theorem case3PortBMem231 : case3BEntry231 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_left _ case3PortBLocal231))))))))
#print axioms case3PortBMem231

theorem case3PortBLookup231 : case3LookupB case3BTable case3BEntry231.1 = case3BEntry231.2 := case3PortLookupMem case3BKeysNodup case3PortBMem231
#print axioms case3PortBLookup231

theorem case3PortBMem232 : case3BEntry232 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_left _ case3PortBLocal232))))))))
#print axioms case3PortBMem232

theorem case3PortBLookup232 : case3LookupB case3BTable case3BEntry232.1 = case3BEntry232.2 := case3PortLookupMem case3BKeysNodup case3PortBMem232
#print axioms case3PortBLookup232

theorem case3PortBMem233 : case3BEntry233 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_left _ case3PortBLocal233))))))))
#print axioms case3PortBMem233

theorem case3PortBLookup233 : case3LookupB case3BTable case3BEntry233.1 = case3BEntry233.2 := case3PortLookupMem case3BKeysNodup case3PortBMem233
#print axioms case3PortBLookup233

theorem case3PortBMem234 : case3BEntry234 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_left _ case3PortBLocal234))))))))
#print axioms case3PortBMem234

theorem case3PortBLookup234 : case3LookupB case3BTable case3BEntry234.1 = case3BEntry234.2 := case3PortLookupMem case3BKeysNodup case3PortBMem234
#print axioms case3PortBLookup234

theorem case3PortBMem235 : case3BEntry235 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_left _ case3PortBLocal235))))))))
#print axioms case3PortBMem235

theorem case3PortBLookup235 : case3LookupB case3BTable case3BEntry235.1 = case3BEntry235.2 := case3PortLookupMem case3BKeysNodup case3PortBMem235
#print axioms case3PortBLookup235

theorem case3PortBMem236 : case3BEntry236 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_left _ case3PortBLocal236))))))))
#print axioms case3PortBMem236

theorem case3PortBLookup236 : case3LookupB case3BTable case3BEntry236.1 = case3BEntry236.2 := case3PortLookupMem case3BKeysNodup case3PortBMem236
#print axioms case3PortBLookup236

theorem case3PortBMem237 : case3BEntry237 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_left _ case3PortBLocal237))))))))
#print axioms case3PortBMem237

theorem case3PortBLookup237 : case3LookupB case3BTable case3BEntry237.1 = case3BEntry237.2 := case3PortLookupMem case3BKeysNodup case3PortBMem237
#print axioms case3PortBLookup237

theorem case3PortBMem238 : case3BEntry238 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_left _ case3PortBLocal238))))))))
#print axioms case3PortBMem238

theorem case3PortBLookup238 : case3LookupB case3BTable case3BEntry238.1 = case3BEntry238.2 := case3PortLookupMem case3BKeysNodup case3PortBMem238
#print axioms case3PortBLookup238

theorem case3PortBMem239 : case3BEntry239 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_left _ case3PortBLocal239))))))))
#print axioms case3PortBMem239

theorem case3PortBLookup239 : case3LookupB case3BTable case3BEntry239.1 = case3BEntry239.2 := case3PortLookupMem case3BKeysNodup case3PortBMem239
#print axioms case3PortBLookup239

theorem case3PortBMem240 : case3BEntry240 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_left _ case3PortBLocal240))))))))
#print axioms case3PortBMem240

theorem case3PortBLookup240 : case3LookupB case3BTable case3BEntry240.1 = case3BEntry240.2 := case3PortLookupMem case3BKeysNodup case3PortBMem240
#print axioms case3PortBLookup240

theorem case3PortBMem241 : case3BEntry241 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_left _ case3PortBLocal241))))))))
#print axioms case3PortBMem241

theorem case3PortBLookup241 : case3LookupB case3BTable case3BEntry241.1 = case3BEntry241.2 := case3PortLookupMem case3BKeysNodup case3PortBMem241
#print axioms case3PortBLookup241

theorem case3PortBMem242 : case3BEntry242 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_left _ case3PortBLocal242))))))))
#print axioms case3PortBMem242

theorem case3PortBLookup242 : case3LookupB case3BTable case3BEntry242.1 = case3BEntry242.2 := case3PortLookupMem case3BKeysNodup case3PortBMem242
#print axioms case3PortBLookup242

theorem case3PortBMem243 : case3BEntry243 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_left _ case3PortBLocal243))))))))
#print axioms case3PortBMem243

theorem case3PortBLookup243 : case3LookupB case3BTable case3BEntry243.1 = case3BEntry243.2 := case3PortLookupMem case3BKeysNodup case3PortBMem243
#print axioms case3PortBLookup243

theorem case3PortBMem244 : case3BEntry244 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_left _ case3PortBLocal244))))))))
#print axioms case3PortBMem244

theorem case3PortBLookup244 : case3LookupB case3BTable case3BEntry244.1 = case3BEntry244.2 := case3PortLookupMem case3BKeysNodup case3PortBMem244
#print axioms case3PortBLookup244

theorem case3PortBMem245 : case3BEntry245 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_left _ case3PortBLocal245))))))))
#print axioms case3PortBMem245

theorem case3PortBLookup245 : case3LookupB case3BTable case3BEntry245.1 = case3BEntry245.2 := case3PortLookupMem case3BKeysNodup case3PortBMem245
#print axioms case3PortBLookup245

theorem case3PortBMem246 : case3BEntry246 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_left _ case3PortBLocal246))))))))
#print axioms case3PortBMem246

theorem case3PortBLookup246 : case3LookupB case3BTable case3BEntry246.1 = case3BEntry246.2 := case3PortLookupMem case3BKeysNodup case3PortBMem246
#print axioms case3PortBLookup246

theorem case3PortBMem247 : case3BEntry247 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_left _ case3PortBLocal247))))))))
#print axioms case3PortBMem247

theorem case3PortBLookup247 : case3LookupB case3BTable case3BEntry247.1 = case3BEntry247.2 := case3PortLookupMem case3BKeysNodup case3PortBMem247
#print axioms case3PortBLookup247

theorem case3PortBMem248 : case3BEntry248 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_left _ case3PortBLocal248))))))))
#print axioms case3PortBMem248

theorem case3PortBLookup248 : case3LookupB case3BTable case3BEntry248.1 = case3BEntry248.2 := case3PortLookupMem case3BKeysNodup case3PortBMem248
#print axioms case3PortBLookup248

theorem case3PortBMem249 : case3BEntry249 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_left _ case3PortBLocal249))))))))
#print axioms case3PortBMem249

theorem case3PortBLookup249 : case3LookupB case3BTable case3BEntry249.1 = case3BEntry249.2 := case3PortLookupMem case3BKeysNodup case3PortBMem249
#print axioms case3PortBLookup249

theorem case3PortBMem250 : case3BEntry250 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_left _ case3PortBLocal250))))))))
#print axioms case3PortBMem250

theorem case3PortBLookup250 : case3LookupB case3BTable case3BEntry250.1 = case3BEntry250.2 := case3PortLookupMem case3BKeysNodup case3PortBMem250
#print axioms case3PortBLookup250

theorem case3PortBMem251 : case3BEntry251 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_left _ case3PortBLocal251))))))))
#print axioms case3PortBMem251

theorem case3PortBLookup251 : case3LookupB case3BTable case3BEntry251.1 = case3BEntry251.2 := case3PortLookupMem case3BKeysNodup case3PortBMem251
#print axioms case3PortBLookup251

theorem case3PortBMem252 : case3BEntry252 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_right case3BPart8 (List.mem_append_left _ case3PortBLocal252)))))))))
#print axioms case3PortBMem252

theorem case3PortBLookup252 : case3LookupB case3BTable case3BEntry252.1 = case3BEntry252.2 := case3PortLookupMem case3BKeysNodup case3PortBMem252
#print axioms case3PortBLookup252

theorem case3PortBMem253 : case3BEntry253 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_right case3BPart8 (List.mem_append_left _ case3PortBLocal253)))))))))
#print axioms case3PortBMem253

theorem case3PortBLookup253 : case3LookupB case3BTable case3BEntry253.1 = case3BEntry253.2 := case3PortLookupMem case3BKeysNodup case3PortBMem253
#print axioms case3PortBLookup253

theorem case3PortBMem254 : case3BEntry254 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_right case3BPart8 (List.mem_append_left _ case3PortBLocal254)))))))))
#print axioms case3PortBMem254

theorem case3PortBLookup254 : case3LookupB case3BTable case3BEntry254.1 = case3BEntry254.2 := case3PortLookupMem case3BKeysNodup case3PortBMem254
#print axioms case3PortBLookup254

theorem case3PortBMem255 : case3BEntry255 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_right case3BPart8 (List.mem_append_left _ case3PortBLocal255)))))))))
#print axioms case3PortBMem255

theorem case3PortBLookup255 : case3LookupB case3BTable case3BEntry255.1 = case3BEntry255.2 := case3PortLookupMem case3BKeysNodup case3PortBMem255
#print axioms case3PortBLookup255

theorem case3PortBMem256 : case3BEntry256 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_right case3BPart8 (List.mem_append_left _ case3PortBLocal256)))))))))
#print axioms case3PortBMem256

theorem case3PortBLookup256 : case3LookupB case3BTable case3BEntry256.1 = case3BEntry256.2 := case3PortLookupMem case3BKeysNodup case3PortBMem256
#print axioms case3PortBLookup256

theorem case3PortBMem257 : case3BEntry257 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_right case3BPart8 (List.mem_append_left _ case3PortBLocal257)))))))))
#print axioms case3PortBMem257

theorem case3PortBLookup257 : case3LookupB case3BTable case3BEntry257.1 = case3BEntry257.2 := case3PortLookupMem case3BKeysNodup case3PortBMem257
#print axioms case3PortBLookup257

theorem case3PortBMem258 : case3BEntry258 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_right case3BPart8 (List.mem_append_left _ case3PortBLocal258)))))))))
#print axioms case3PortBMem258

theorem case3PortBLookup258 : case3LookupB case3BTable case3BEntry258.1 = case3BEntry258.2 := case3PortLookupMem case3BKeysNodup case3PortBMem258
#print axioms case3PortBLookup258

theorem case3PortBMem259 : case3BEntry259 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_right case3BPart8 (List.mem_append_left _ case3PortBLocal259)))))))))
#print axioms case3PortBMem259

theorem case3PortBLookup259 : case3LookupB case3BTable case3BEntry259.1 = case3BEntry259.2 := case3PortLookupMem case3BKeysNodup case3PortBMem259
#print axioms case3PortBLookup259

theorem case3PortBMem260 : case3BEntry260 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_right case3BPart8 (List.mem_append_left _ case3PortBLocal260)))))))))
#print axioms case3PortBMem260

theorem case3PortBLookup260 : case3LookupB case3BTable case3BEntry260.1 = case3BEntry260.2 := case3PortLookupMem case3BKeysNodup case3PortBMem260
#print axioms case3PortBLookup260

theorem case3PortBMem261 : case3BEntry261 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_right case3BPart8 (List.mem_append_left _ case3PortBLocal261)))))))))
#print axioms case3PortBMem261

theorem case3PortBLookup261 : case3LookupB case3BTable case3BEntry261.1 = case3BEntry261.2 := case3PortLookupMem case3BKeysNodup case3PortBMem261
#print axioms case3PortBLookup261

theorem case3PortBMem262 : case3BEntry262 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_right case3BPart8 (List.mem_append_left _ case3PortBLocal262)))))))))
#print axioms case3PortBMem262

theorem case3PortBLookup262 : case3LookupB case3BTable case3BEntry262.1 = case3BEntry262.2 := case3PortLookupMem case3BKeysNodup case3PortBMem262
#print axioms case3PortBLookup262

theorem case3PortBMem263 : case3BEntry263 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_right case3BPart8 (List.mem_append_left _ case3PortBLocal263)))))))))
#print axioms case3PortBMem263

theorem case3PortBLookup263 : case3LookupB case3BTable case3BEntry263.1 = case3BEntry263.2 := case3PortLookupMem case3BKeysNodup case3PortBMem263
#print axioms case3PortBLookup263

theorem case3PortBMem264 : case3BEntry264 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_right case3BPart8 (List.mem_append_left _ case3PortBLocal264)))))))))
#print axioms case3PortBMem264

theorem case3PortBLookup264 : case3LookupB case3BTable case3BEntry264.1 = case3BEntry264.2 := case3PortLookupMem case3BKeysNodup case3PortBMem264
#print axioms case3PortBLookup264

theorem case3PortBMem265 : case3BEntry265 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_right case3BPart8 (List.mem_append_left _ case3PortBLocal265)))))))))
#print axioms case3PortBMem265

theorem case3PortBLookup265 : case3LookupB case3BTable case3BEntry265.1 = case3BEntry265.2 := case3PortLookupMem case3BKeysNodup case3PortBMem265
#print axioms case3PortBLookup265

theorem case3PortBMem266 : case3BEntry266 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_right case3BPart8 (List.mem_append_left _ case3PortBLocal266)))))))))
#print axioms case3PortBMem266

theorem case3PortBLookup266 : case3LookupB case3BTable case3BEntry266.1 = case3BEntry266.2 := case3PortLookupMem case3BKeysNodup case3PortBMem266
#print axioms case3PortBLookup266

theorem case3PortBMem267 : case3BEntry267 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_right case3BPart8 (List.mem_append_left _ case3PortBLocal267)))))))))
#print axioms case3PortBMem267

theorem case3PortBLookup267 : case3LookupB case3BTable case3BEntry267.1 = case3BEntry267.2 := case3PortLookupMem case3BKeysNodup case3PortBMem267
#print axioms case3PortBLookup267

theorem case3PortBMem268 : case3BEntry268 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_right case3BPart8 (List.mem_append_left _ case3PortBLocal268)))))))))
#print axioms case3PortBMem268

theorem case3PortBLookup268 : case3LookupB case3BTable case3BEntry268.1 = case3BEntry268.2 := case3PortLookupMem case3BKeysNodup case3PortBMem268
#print axioms case3PortBLookup268

theorem case3PortBMem269 : case3BEntry269 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_right case3BPart8 (List.mem_append_left _ case3PortBLocal269)))))))))
#print axioms case3PortBMem269

theorem case3PortBLookup269 : case3LookupB case3BTable case3BEntry269.1 = case3BEntry269.2 := case3PortLookupMem case3BKeysNodup case3PortBMem269
#print axioms case3PortBLookup269

theorem case3PortBMem270 : case3BEntry270 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_right case3BPart8 (List.mem_append_left _ case3PortBLocal270)))))))))
#print axioms case3PortBMem270

theorem case3PortBLookup270 : case3LookupB case3BTable case3BEntry270.1 = case3BEntry270.2 := case3PortLookupMem case3BKeysNodup case3PortBMem270
#print axioms case3PortBLookup270

theorem case3PortBMem271 : case3BEntry271 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_right case3BPart8 (List.mem_append_left _ case3PortBLocal271)))))))))
#print axioms case3PortBMem271

theorem case3PortBLookup271 : case3LookupB case3BTable case3BEntry271.1 = case3BEntry271.2 := case3PortLookupMem case3BKeysNodup case3PortBMem271
#print axioms case3PortBLookup271

theorem case3PortBMem272 : case3BEntry272 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_right case3BPart8 (List.mem_append_left _ case3PortBLocal272)))))))))
#print axioms case3PortBMem272

theorem case3PortBLookup272 : case3LookupB case3BTable case3BEntry272.1 = case3BEntry272.2 := case3PortLookupMem case3BKeysNodup case3PortBMem272
#print axioms case3PortBLookup272

theorem case3PortBMem273 : case3BEntry273 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_right case3BPart8 (List.mem_append_left _ case3PortBLocal273)))))))))
#print axioms case3PortBMem273

theorem case3PortBLookup273 : case3LookupB case3BTable case3BEntry273.1 = case3BEntry273.2 := case3PortLookupMem case3BKeysNodup case3PortBMem273
#print axioms case3PortBLookup273

theorem case3PortBMem274 : case3BEntry274 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_right case3BPart8 (List.mem_append_left _ case3PortBLocal274)))))))))
#print axioms case3PortBMem274

theorem case3PortBLookup274 : case3LookupB case3BTable case3BEntry274.1 = case3BEntry274.2 := case3PortLookupMem case3BKeysNodup case3PortBMem274
#print axioms case3PortBLookup274

theorem case3PortBMem275 : case3BEntry275 ∈ case3BTable := List.mem_append_right case3BPart0 (List.mem_append_right case3BPart1 (List.mem_append_right case3BPart2 (List.mem_append_right case3BPart3 (List.mem_append_right case3BPart4 (List.mem_append_right case3BPart5 (List.mem_append_right case3BPart6 (List.mem_append_right case3BPart7 (List.mem_append_right case3BPart8 (List.mem_append_left _ case3PortBLocal275)))))))))
#print axioms case3PortBMem275

theorem case3PortBLookup275 : case3LookupB case3BTable case3BEntry275.1 = case3BEntry275.2 := case3PortLookupMem case3BKeysNodup case3PortBMem275
#print axioms case3PortBLookup275


theorem case3PortEval (i : ℕ) (e : Case3RowKey × List (ℕ × ℤ))
    (h : case3LookupB case3BTable e.1 = e.2)
    (v : decide (case3BValue e.2 (case3LookupBlock case3BlockCache i) = 0) = true) :
    case3RowOk (i, e.1) = true := by
  unfold case3RowOk case3RowValue
  simp only [h]
  exact v

end Conjectures.Erdos.P931.FourThree
