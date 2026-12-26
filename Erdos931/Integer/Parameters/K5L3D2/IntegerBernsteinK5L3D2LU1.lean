module
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2U

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerBernsteinK5L3D2
open GeneralFirstOrder IntegerMultiChecks IntegerBernsteinChecks
noncomputable section

def lRows_1 : List (List (ℕ × ℕ)) := [
  [(184,756),(220,1)],
  [(184,820),(220,504),(221,1)],
  [(185,756),(222,1)],
  [(185,820),(222,504),(223,1)],
  [(170,84),(224,1)],
  [(171,84),(225,1)],
  [(226,1)],
  [(227,1)],
  [(192,84),(228,1)],
  [(193,84),(229,1)],
  [(230,1)],
  [(231,1)],
  [(180,67),(181,946),(202,252),(232,1)],
  [(182,67),(183,946),(203,252),(233,1)],
  [(184,268),(220,946),(221,252),(234,1)],
  [(185,268),(222,946),(223,252),(235,1)],
  [(236,1)],
  [(236,378),(237,1)],
  [(236,946),(237,504),(238,1)],
  [(236,67),(237,946),(238,252),(239,1)],
  [(240,1)],
  [(240,378),(241,1)],
  [(240,946),(241,504),(242,1)],
  [(240,67),(241,946),(242,252),(243,1)],
  [(244,1)],
  [(244,378),(245,1)],
  [(246,1)],
  [(246,378),(247,1)],
  [(248,1)],
  [(248,378),(249,1)],
  [(250,1)],
  [(250,378),(251,1)],
  [(252,1)],
  [(252,378),(253,1)],
  [(254,1)],
  [(254,378),(255,1)],
  [(256,1)],
  [(256,378),(257,1)],
  [(258,1)],
  [(258,378),(259,1)],
  [(260,1)],
  [(261,1)],
  [(262,1)],
  [(263,1)],
  [(264,1)],
  [(265,1)],
  [(266,1)],
  [(267,1)],
  [(268,1)],
  [(269,1)],
  [(210,504),(270,1)],
  [(210,946),(270,252),(271,1)],
  [(211,504),(272,1)],
  [(211,946),(272,252),(273,1)],
  [(230,252),(274,1)],
  [(231,252),(275,1)],
  [(276,1)],
  [(276,378),(277,1)],
  [(278,1)],
  [(279,1)],
  [(280,1)],
  [(281,1)],
  [(282,1)],
  [(283,1)],
  [(284,1)],
  [(285,1)],
  [(286,1)],
  [(287,1)],
  [(288,1)],
  [(289,1)],
  [(290,1)],
  [(291,1)],
  [(244,946),(245,504),(292,1)],
  [(244,67),(245,946),(292,252),(293,1)],
  [(246,946),(247,504),(294,1)],
  [(246,67),(247,946),(294,252),(295,1)],
  [(252,946),(253,504),(296,1)],
  [(254,946),(255,504),(297,1)],
  [(256,946),(257,504),(298,1)],
  [(258,946),(259,504),(299,1)],
  [(248,946),(249,504),(300,1)],
  [(276,946),(277,504),(301,1)],
  [(250,946),(251,504),(302,1)],
  [(230,988),(274,252),(303,1)],
  [(231,988),(275,252),(304,1)],
  [(218,84),(305,1)],
  [(219,84),(306,1)],
  [(282,126),(307,1)],
  [(283,126),(308,1)],
  [(309,1)],
  [(310,1)],
  [(311,1)],
  [(312,1)],
  [(313,1)],
  [(314,1)],
  [(250,67),(251,946),(302,252),(315,1)],
  [(252,67),(253,946),(296,252),(316,1)],
  [(254,67),(255,946),(297,252),(317,1)],
  [(256,67),(257,946),(298,252),(318,1)],
  [(258,67),(259,946),(299,252),(319,1)],
  [(248,67),(249,946),(300,252),(320,1)],
  [(276,67),(277,946),(301,252),(321,1)],
  [(280,504),(322,1)],
  [(280,946),(322,252),(323,1)],
  [(281,504),(324,1)],
  [(281,946),(324,252),(325,1)],
  [(288,504),(326,1)],
  [(288,946),(326,252),(327,1)],
  [(289,504),(328,1)],
  [(289,946),(328,252),(329,1)],
  [(290,504),(330,1)],
  [(291,504),(331,1)],
  [(313,252),(332,1)],
  [(314,252),(333,1)],
  [(334,1)],
  [(335,1)],
  [(336,1)],
  [(337,1)],
  [(338,1)],
  [(339,1)],
  [(340,1)],
  [(341,1)],
  [(342,1)],
  [(309,84),(343,1)],
  [(310,84),(344,1)],
  [(334,126),(345,1)],
  [(335,126),(346,1)],
  [(337,126),(347,1)],
  [(338,126),(348,1)],
  [(290,946),(330,252),(349,1)],
  [(291,946),(331,252),(350,1)],
  [(313,988),(332,252),(351,1)],
  [(314,988),(333,252),(352,1)],
  [(353,1)],
  [(353,504),(354,1)],
  [(353,946),(354,252),(355,1)],
  [(356,1)],
  [(356,504),(357,1)],
  [(356,946),(357,252),(358,1)],
  [(359,1)],
  [(360,1)],
  [(361,1)],
  [(336,504),(362,1)],
  [(363,1)],
  [(364,1)],
  [(365,1)],
  [(366,1)],
  [(367,1)],
  [(368,1)],
  [(369,1)],
  [(370,1)],
  [(371,1)],
  [(372,1)],
  [(373,1)],
  [(374,1)],
  [(375,1)],
  [(376,1)],
  [(377,1)],
  [(378,1)],
  [(379,1)],
  [(380,1)],
  [(381,1)],
  [(382,1)],
  [(361,504),(383,1)],
  [(359,504),(384,1)],
  [(359,946),(384,252),(385,1)],
  [(360,504),(386,1)],
  [(360,946),(386,252),(387,1)],
  [(336,946),(362,252),(388,1)],
  [(389,1)],
  [(390,1)],
  [(391,1)],
  [(361,391),(392,1)],
  [(393,1)],
  [(394,1)],
  [(339,126),(395,1)],
  [(340,126),(396,1)],
  [(373,84),(397,1)],
  [(374,84),(398,1)],
  [(379,252),(399,1)],
  [(380,252),(400,1)],
  [(393,126),(401,1)],
  [(394,126),(402,1)],
  [(361,946),(383,252),(403,1)],
  [(404,1)],
  [(405,1)],
  [(406,1)],
  [(407,1)],
  [(276,410),(408,1)],
  [(321,202),(409,1)],
  [(4,1),(111,4),(410,1)],
  [(5,1),(112,4),(123,196),(125,784),(411,1)],
  [(1,1),(108,4),(364,16),(412,1)],
  [(111,4),(410,4),(413,1)],
  [(2,1),(109,4),(365,16),(414,1)],
  [(3,1),(110,4),(366,16),(415,1)],
  [(112,4),(123,755),(125,777),(411,4),(416,1)],
  [(6,1),(113,4),(417,1)],
  [(113,4),(417,4),(418,1)],
  [(7,1),(114,4),(172,196),(174,784),(419,1)],
  [(15,1),(82,274),(83,87),(141,900),(142,573),(150,4),(214,813),(215,225),(368,16),(388,731),(403,629),(420,1)],
  [(108,4),(364,32),(412,4),(421,1)],
  [(1,1),(108,16),(364,256),(412,256),(421,768),(422,1)],
  [(4,1),(111,16),(410,256),(413,192),(423,1)],
  [(111,8),(410,512),(413,416),(423,171),(424,1)],
  [(8,1),(115,4),(176,196),(178,784),(425,1)],
  [(9,1),(116,4),(180,196),(182,784),(426,1)],
  [(10,1),(427,1)],
  [(427,4),(428,1)],
  [(16,1),(92,274),(93,87),(151,4),(160,900),(161,573),(224,813),(225,225),(369,16),(388,909),(403,303),(429,1)],
  [(29,277),(50,1),(130,730),(430,1)],
  [(109,4),(365,32),(414,4),(431,1)],
  [(2,1),(109,16),(365,256),(414,256),(431,768),(432,1)],
  [(18,1),(104,274),(105,87),(153,4),(216,900),(217,573),(305,813),(306,225),(388,251),(423,588),(424,548),(433,1)],
  [(5,1),(112,16),(123,935),(125,834),(411,256),(416,192),(434,1)],
  [(112,8),(123,676),(125,134),(411,512),(416,416),(434,171),(435,1)],
  [(29,318),(50,1),(130,73),(430,401),(436,1)],
  [(114,4),(172,755),(174,777),(419,4),(437,1)],
  [(11,1),(236,196),(240,784),(438,1)],
  [(116,4),(180,755),(182,777),(426,4),(439,1)]
]
private def checkLAt_1 (i : ℕ) : Bool := checkLRow770 i (lRows_1.getD (i - 220) [])
private def checkLUAt_1 (i : ℕ) : Bool := checkLURowMergeTree (lRows_1.getD (i - 220) []) uTree invCpermTree (origMRow (rpermL.getD i 770))
private theorem lChk_1_0 : ((List.range 20).all fun off => checkLAt_1 (220 + off)) = true := by decide +kernel
private theorem luChk_1_0 : ((List.range 20).all fun off => checkLUAt_1 (220 + off)) = true := by decide +kernel
private theorem lChk_1_1 : ((List.range 20).all fun off => checkLAt_1 (240 + off)) = true := by decide +kernel
private theorem luChk_1_1 : ((List.range 20).all fun off => checkLUAt_1 (240 + off)) = true := by decide +kernel
private theorem lChk_1_2 : ((List.range 20).all fun off => checkLAt_1 (260 + off)) = true := by decide +kernel
private theorem luChk_1_2 : ((List.range 20).all fun off => checkLUAt_1 (260 + off)) = true := by decide +kernel
private theorem lChk_1_3 : ((List.range 20).all fun off => checkLAt_1 (280 + off)) = true := by decide +kernel
private theorem luChk_1_3 : ((List.range 20).all fun off => checkLUAt_1 (280 + off)) = true := by decide +kernel
private theorem lChk_1_4 : ((List.range 20).all fun off => checkLAt_1 (300 + off)) = true := by decide +kernel
private theorem luChk_1_4 : ((List.range 20).all fun off => checkLUAt_1 (300 + off)) = true := by decide +kernel
private theorem lChk_1_5 : ((List.range 20).all fun off => checkLAt_1 (320 + off)) = true := by decide +kernel
private theorem luChk_1_5 : ((List.range 20).all fun off => checkLUAt_1 (320 + off)) = true := by decide +kernel
private theorem lChk_1_6 : ((List.range 20).all fun off => checkLAt_1 (340 + off)) = true := by decide +kernel
private theorem luChk_1_6 : ((List.range 20).all fun off => checkLUAt_1 (340 + off)) = true := by decide +kernel
private theorem lChk_1_7 : ((List.range 20).all fun off => checkLAt_1 (360 + off)) = true := by decide +kernel
private theorem luChk_1_7 : ((List.range 20).all fun off => checkLUAt_1 (360 + off)) = true := by decide +kernel
private theorem lChk_1_8 : ((List.range 20).all fun off => checkLAt_1 (380 + off)) = true := by decide +kernel
private theorem luChk_1_8 : ((List.range 20).all fun off => checkLUAt_1 (380 + off)) = true := by decide +kernel
private theorem lChk_1_9 : ((List.range 20).all fun off => checkLAt_1 (400 + off)) = true := by decide +kernel
private theorem luChk_1_9 : ((List.range 20).all fun off => checkLUAt_1 (400 + off)) = true := by decide +kernel
private theorem lChk_1_10 : ((List.range 20).all fun off => checkLAt_1 (420 + off)) = true := by decide +kernel
private theorem luChk_1_10 : ((List.range 20).all fun off => checkLUAt_1 (420 + off)) = true := by decide +kernel

theorem lOk_1 (i : Fin 770) (_hlo : 220 ≤ i.val) (_hhi : i.val < 440) : checkLRow770 i.val (lRows_1.getD (i.val - 220) []) = true := by
  change checkLAt_1 i.val = true
  by_cases h_0_11 : i.val < 320
  ·
    by_cases h_0_5 : i.val < 260
    ·
      by_cases h_0_2 : i.val < 240
      ·
        have h := List.all_eq_true.mp lChk_1_0 (i.val - 220) (List.mem_range.mpr (by omega))
        rw [show 220 + (i.val - 220) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp lChk_1_1 (i.val - 240) (List.mem_range.mpr (by omega))
        rw [show 240 + (i.val - 240) = i.val by omega] at h
        exact h
    ·
      by_cases h_2_5 : i.val < 280
      ·
        have h := List.all_eq_true.mp lChk_1_2 (i.val - 260) (List.mem_range.mpr (by omega))
        rw [show 260 + (i.val - 260) = i.val by omega] at h
        exact h
      ·
        by_cases h_3_5 : i.val < 300
        ·
          have h := List.all_eq_true.mp lChk_1_3 (i.val - 280) (List.mem_range.mpr (by omega))
          rw [show 280 + (i.val - 280) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp lChk_1_4 (i.val - 300) (List.mem_range.mpr (by omega))
          rw [show 300 + (i.val - 300) = i.val by omega] at h
          exact h
  ·
    by_cases h_5_11 : i.val < 380
    ·
      by_cases h_5_8 : i.val < 340
      ·
        have h := List.all_eq_true.mp lChk_1_5 (i.val - 320) (List.mem_range.mpr (by omega))
        rw [show 320 + (i.val - 320) = i.val by omega] at h
        exact h
      ·
        by_cases h_6_8 : i.val < 360
        ·
          have h := List.all_eq_true.mp lChk_1_6 (i.val - 340) (List.mem_range.mpr (by omega))
          rw [show 340 + (i.val - 340) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp lChk_1_7 (i.val - 360) (List.mem_range.mpr (by omega))
          rw [show 360 + (i.val - 360) = i.val by omega] at h
          exact h
    ·
      by_cases h_8_11 : i.val < 400
      ·
        have h := List.all_eq_true.mp lChk_1_8 (i.val - 380) (List.mem_range.mpr (by omega))
        rw [show 380 + (i.val - 380) = i.val by omega] at h
        exact h
      ·
        by_cases h_9_11 : i.val < 420
        ·
          have h := List.all_eq_true.mp lChk_1_9 (i.val - 400) (List.mem_range.mpr (by omega))
          rw [show 400 + (i.val - 400) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp lChk_1_10 (i.val - 420) (List.mem_range.mpr (by omega))
          rw [show 420 + (i.val - 420) = i.val by omega] at h
          exact h

theorem luOk_1 (i : Fin 770) (_hlo : 220 ≤ i.val) (_hhi : i.val < 440) (c : Fin 770) :
    ((lRows_1.getD (i.val - 220) []).map fun p => (p.2 : ZMod 1009) * (evalSparseList (uRows.getD p.1 []) c.val : ZMod 1009)).sum = matM (rperm i) (cperm c) := by
  have hchk : checkLUAt_1 i.val = true := by
    by_cases h_0_11 : i.val < 320
    ·
      by_cases h_0_5 : i.val < 260
      ·
        by_cases h_0_2 : i.val < 240
        ·
          have h := List.all_eq_true.mp luChk_1_0 (i.val - 220) (List.mem_range.mpr (by omega))
          rw [show 220 + (i.val - 220) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp luChk_1_1 (i.val - 240) (List.mem_range.mpr (by omega))
          rw [show 240 + (i.val - 240) = i.val by omega] at h
          exact h
      ·
        by_cases h_2_5 : i.val < 280
        ·
          have h := List.all_eq_true.mp luChk_1_2 (i.val - 260) (List.mem_range.mpr (by omega))
          rw [show 260 + (i.val - 260) = i.val by omega] at h
          exact h
        ·
          by_cases h_3_5 : i.val < 300
          ·
            have h := List.all_eq_true.mp luChk_1_3 (i.val - 280) (List.mem_range.mpr (by omega))
            rw [show 280 + (i.val - 280) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp luChk_1_4 (i.val - 300) (List.mem_range.mpr (by omega))
            rw [show 300 + (i.val - 300) = i.val by omega] at h
            exact h
    ·
      by_cases h_5_11 : i.val < 380
      ·
        by_cases h_5_8 : i.val < 340
        ·
          have h := List.all_eq_true.mp luChk_1_5 (i.val - 320) (List.mem_range.mpr (by omega))
          rw [show 320 + (i.val - 320) = i.val by omega] at h
          exact h
        ·
          by_cases h_6_8 : i.val < 360
          ·
            have h := List.all_eq_true.mp luChk_1_6 (i.val - 340) (List.mem_range.mpr (by omega))
            rw [show 340 + (i.val - 340) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp luChk_1_7 (i.val - 360) (List.mem_range.mpr (by omega))
            rw [show 360 + (i.val - 360) = i.val by omega] at h
            exact h
      ·
        by_cases h_8_11 : i.val < 400
        ·
          have h := List.all_eq_true.mp luChk_1_8 (i.val - 380) (List.mem_range.mpr (by omega))
          rw [show 380 + (i.val - 380) = i.val by omega] at h
          exact h
        ·
          by_cases h_9_11 : i.val < 420
          ·
            have h := List.all_eq_true.mp luChk_1_9 (i.val - 400) (List.mem_range.mpr (by omega))
            rw [show 400 + (i.val - 400) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp luChk_1_10 (i.val - 420) (List.mem_range.mpr (by omega))
            rw [show 420 + (i.val - 420) = i.val by omega] at h
            exact h
  have hl : (lRows_1.getD (i.val - 220) []).length ≤ 512 := by
    have hall : lRows_1.all (fun r => decide (r.length ≤ 512)) = true := by decide +kernel
    have hlen : lRows_1.length = 220 := by decide +kernel
    have hm : lRows_1.getD (i.val - 220) [] ∈ lRows_1 := by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    exact of_decide_eq_true (List.all_eq_true.mp hall _ hm)
  have hri : rpermL.getD i.val 770 < 770 := by rw [← rperm_val_eq i]; exact (rperm i).isLt
  obtain ⟨hm, hmb⟩ := origMRow_props (rpermL.getD i.val 770) hri
  have hlb : ∀ p ∈ lRows_1.getD (i.val - 220) [], p.1 < 770 := by
    intro p hp
    have hall : lRows_1.all (fun r => r.all fun q => decide (q.1 < 770)) = true := by decide +kernel
    have hlen : lRows_1.length = 220 := by decide +kernel
    have hrm : lRows_1.getD (i.val - 220) [] ∈ lRows_1 := by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall _ hrm) p hp)
  have hUs : ∀ p ∈ lRows_1.getD (i.val - 220) [], isSortedLt (uRows.getD p.1 []) = true := by
    intro p hp
    exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (uOk ⟨p.1, hlb p hp⟩)).1).1
  have hchkL : checkLURowMerge (lRows_1.getD (i.val - 220) []) uRows invCpermL (origMRow (rpermL.getD i.val 770)) = true :=
    checkLURowMerge_of_take _ uTree invCpermTree _ uTree_depth invCpermTree_depth hlb hmb hchk
  have h := checkLURowMerge_sound _ hl uRows hUs cpermL invCpermL cperm_ok _ hm hmb hchkL c
  rw [← rperm_val_eq i, ← cperm_val_eq c] at h
  exact h

end
end Conjectures.Erdos.P931.IntegerBernsteinK5L3D2
