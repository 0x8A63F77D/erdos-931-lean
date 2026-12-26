module
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2U

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerBernsteinK5L3D2
open GeneralFirstOrder IntegerMultiChecks IntegerBernsteinChecks
noncomputable section

def lRows_0 : List (List (ℕ × ℕ)) := [
  [(0,1)],
  [(1,1)],
  [(2,1)],
  [(3,1)],
  [(4,1)],
  [(5,1)],
  [(6,1)],
  [(7,1)],
  [(8,1)],
  [(9,1)],
  [(10,1)],
  [(11,1)],
  [(12,1)],
  [(13,1)],
  [(14,1)],
  [(15,1)],
  [(16,1)],
  [(17,1)],
  [(18,1)],
  [(19,1)],
  [(20,1)],
  [(21,1)],
  [(22,1)],
  [(23,1)],
  [(24,1)],
  [(25,1)],
  [(26,1)],
  [(27,1)],
  [(28,1)],
  [(28,1008),(29,1)],
  [(28,631),(29,756),(30,1)],
  [(28,63),(29,820),(30,504),(31,1)],
  [(28,942),(29,268),(30,946),(31,252),(32,1)],
  [(33,1)],
  [(34,1)],
  [(35,1)],
  [(36,1)],
  [(37,1)],
  [(38,1)],
  [(39,1)],
  [(40,1)],
  [(41,1)],
  [(42,1)],
  [(43,1)],
  [(44,1)],
  [(45,1)],
  [(46,1)],
  [(47,1)],
  [(48,1)],
  [(49,1)],
  [(50,1)],
  [(51,1)],
  [(52,1)],
  [(53,1)],
  [(54,1)],
  [(55,1)],
  [(56,1)],
  [(57,1)],
  [(58,1)],
  [(59,1)],
  [(60,1)],
  [(61,1)],
  [(62,1)],
  [(63,1)],
  [(64,1)],
  [(65,1)],
  [(66,1)],
  [(66,756),(67,1)],
  [(66,820),(67,504),(68,1)],
  [(69,1)],
  [(69,756),(70,1)],
  [(69,820),(70,504),(71,1)],
  [(72,1)],
  [(72,756),(73,1)],
  [(72,820),(73,504),(74,1)],
  [(75,1)],
  [(75,756),(76,1)],
  [(75,820),(76,504),(77,1)],
  [(78,1)],
  [(79,1)],
  [(66,268),(67,946),(68,252),(80,1)],
  [(69,268),(70,946),(71,252),(81,1)],
  [(72,268),(73,946),(74,252),(82,1)],
  [(75,268),(76,946),(77,252),(83,1)],
  [(78,756),(84,1)],
  [(79,756),(85,1)],
  [(78,820),(84,504),(86,1)],
  [(79,820),(85,504),(87,1)],
  [(88,1)],
  [(88,756),(89,1)],
  [(90,1)],
  [(90,756),(91,1)],
  [(78,268),(84,946),(86,252),(92,1)],
  [(79,268),(85,946),(87,252),(93,1)],
  [(94,1)],
  [(95,1)],
  [(88,820),(89,504),(96,1)],
  [(88,268),(89,946),(96,252),(97,1)],
  [(90,820),(91,504),(98,1)],
  [(90,268),(91,946),(98,252),(99,1)],
  [(94,756),(100,1)],
  [(94,820),(100,504),(101,1)],
  [(95,756),(102,1)],
  [(95,820),(102,504),(103,1)],
  [(94,268),(100,946),(101,252),(104,1)],
  [(95,268),(102,946),(103,252),(105,1)],
  [(13,631),(106,1)],
  [(107,1)],
  [(108,1)],
  [(109,1)],
  [(110,1)],
  [(111,1)],
  [(112,1)],
  [(113,1)],
  [(114,1)],
  [(115,1)],
  [(116,1)],
  [(117,1)],
  [(118,1)],
  [(119,1)],
  [(120,1)],
  [(121,1)],
  [(122,1)],
  [(123,1)],
  [(123,378),(124,1)],
  [(125,1)],
  [(125,378),(126,1)],
  [(127,1)],
  [(128,1)],
  [(13,63),(106,504),(129,1)],
  [(13,942),(27,942),(106,946),(129,252),(130,1)],
  [(117,252),(131,1)],
  [(118,252),(132,1)],
  [(119,252),(133,1)],
  [(120,252),(134,1)],
  [(123,946),(124,504),(135,1)],
  [(123,67),(124,946),(135,252),(136,1)],
  [(125,946),(126,504),(137,1)],
  [(125,67),(126,946),(137,252),(138,1)],
  [(117,988),(131,252),(139,1)],
  [(118,988),(132,252),(140,1)],
  [(119,988),(133,252),(141,1)],
  [(120,988),(134,252),(142,1)],
  [(143,1)],
  [(144,1)],
  [(127,756),(145,1)],
  [(127,820),(145,504),(146,1)],
  [(128,756),(147,1)],
  [(128,820),(147,504),(148,1)],
  [(149,1)],
  [(150,1)],
  [(151,1)],
  [(152,1)],
  [(153,1)],
  [(154,1)],
  [(155,1)],
  [(156,1)],
  [(157,1)],
  [(121,252),(158,1)],
  [(122,252),(159,1)],
  [(121,988),(158,252),(160,1)],
  [(122,988),(159,252),(161,1)],
  [(162,1)],
  [(163,1)],
  [(127,268),(145,946),(146,252),(164,1)],
  [(128,268),(147,946),(148,252),(165,1)],
  [(166,1)],
  [(167,1)],
  [(168,1)],
  [(169,1)],
  [(170,1)],
  [(171,1)],
  [(172,1)],
  [(172,378),(173,1)],
  [(174,1)],
  [(174,378),(175,1)],
  [(176,1)],
  [(176,378),(177,1)],
  [(178,1)],
  [(178,378),(179,1)],
  [(180,1)],
  [(180,378),(181,1)],
  [(182,1)],
  [(182,378),(183,1)],
  [(184,1)],
  [(185,1)],
  [(143,252),(186,1)],
  [(143,988),(186,252),(187,1)],
  [(144,252),(188,1)],
  [(144,988),(188,252),(189,1)],
  [(162,252),(190,1)],
  [(163,252),(191,1)],
  [(192,1)],
  [(193,1)],
  [(172,946),(173,504),(194,1)],
  [(172,67),(173,946),(194,252),(195,1)],
  [(174,946),(175,504),(196,1)],
  [(174,67),(175,946),(196,252),(197,1)],
  [(176,946),(177,504),(198,1)],
  [(176,67),(177,946),(198,252),(199,1)],
  [(178,946),(179,504),(200,1)],
  [(178,67),(179,946),(200,252),(201,1)],
  [(180,946),(181,504),(202,1)],
  [(182,946),(183,504),(203,1)],
  [(204,1)],
  [(205,1)],
  [(206,1)],
  [(207,1)],
  [(208,1)],
  [(209,1)],
  [(210,1)],
  [(211,1)],
  [(166,84),(212,1)],
  [(167,84),(213,1)],
  [(168,84),(214,1)],
  [(169,84),(215,1)],
  [(162,988),(190,252),(216,1)],
  [(163,988),(191,252),(217,1)],
  [(218,1)],
  [(219,1)]
]
private def checkLAt_0 (i : ℕ) : Bool := checkLRow770 i (lRows_0.getD (i - 0) [])
private def checkLUAt_0 (i : ℕ) : Bool := checkLURowMergeTree (lRows_0.getD (i - 0) []) uTree invCpermTree (origMRow (rpermL.getD i 770))
private theorem lChk_0_0 : ((List.range 20).all fun off => checkLAt_0 (0 + off)) = true := by decide +kernel
private theorem luChk_0_0 : ((List.range 20).all fun off => checkLUAt_0 (0 + off)) = true := by decide +kernel
private theorem lChk_0_1 : ((List.range 20).all fun off => checkLAt_0 (20 + off)) = true := by decide +kernel
private theorem luChk_0_1 : ((List.range 20).all fun off => checkLUAt_0 (20 + off)) = true := by decide +kernel
private theorem lChk_0_2 : ((List.range 20).all fun off => checkLAt_0 (40 + off)) = true := by decide +kernel
private theorem luChk_0_2 : ((List.range 20).all fun off => checkLUAt_0 (40 + off)) = true := by decide +kernel
private theorem lChk_0_3 : ((List.range 20).all fun off => checkLAt_0 (60 + off)) = true := by decide +kernel
private theorem luChk_0_3 : ((List.range 20).all fun off => checkLUAt_0 (60 + off)) = true := by decide +kernel
private theorem lChk_0_4 : ((List.range 20).all fun off => checkLAt_0 (80 + off)) = true := by decide +kernel
private theorem luChk_0_4 : ((List.range 20).all fun off => checkLUAt_0 (80 + off)) = true := by decide +kernel
private theorem lChk_0_5 : ((List.range 20).all fun off => checkLAt_0 (100 + off)) = true := by decide +kernel
private theorem luChk_0_5 : ((List.range 20).all fun off => checkLUAt_0 (100 + off)) = true := by decide +kernel
private theorem lChk_0_6 : ((List.range 20).all fun off => checkLAt_0 (120 + off)) = true := by decide +kernel
private theorem luChk_0_6 : ((List.range 20).all fun off => checkLUAt_0 (120 + off)) = true := by decide +kernel
private theorem lChk_0_7 : ((List.range 20).all fun off => checkLAt_0 (140 + off)) = true := by decide +kernel
private theorem luChk_0_7 : ((List.range 20).all fun off => checkLUAt_0 (140 + off)) = true := by decide +kernel
private theorem lChk_0_8 : ((List.range 20).all fun off => checkLAt_0 (160 + off)) = true := by decide +kernel
private theorem luChk_0_8 : ((List.range 20).all fun off => checkLUAt_0 (160 + off)) = true := by decide +kernel
private theorem lChk_0_9 : ((List.range 20).all fun off => checkLAt_0 (180 + off)) = true := by decide +kernel
private theorem luChk_0_9 : ((List.range 20).all fun off => checkLUAt_0 (180 + off)) = true := by decide +kernel
private theorem lChk_0_10 : ((List.range 20).all fun off => checkLAt_0 (200 + off)) = true := by decide +kernel
private theorem luChk_0_10 : ((List.range 20).all fun off => checkLUAt_0 (200 + off)) = true := by decide +kernel

theorem lOk_0 (i : Fin 770) (_hlo : 0 ≤ i.val) (_hhi : i.val < 220) : checkLRow770 i.val (lRows_0.getD (i.val - 0) []) = true := by
  change checkLAt_0 i.val = true
  by_cases h_0_11 : i.val < 100
  ·
    by_cases h_0_5 : i.val < 40
    ·
      by_cases h_0_2 : i.val < 20
      ·
        have h := List.all_eq_true.mp lChk_0_0 (i.val - 0) (List.mem_range.mpr (by omega))
        rw [show 0 + (i.val - 0) = i.val by omega] at h
        exact h
      ·
        have h := List.all_eq_true.mp lChk_0_1 (i.val - 20) (List.mem_range.mpr (by omega))
        rw [show 20 + (i.val - 20) = i.val by omega] at h
        exact h
    ·
      by_cases h_2_5 : i.val < 60
      ·
        have h := List.all_eq_true.mp lChk_0_2 (i.val - 40) (List.mem_range.mpr (by omega))
        rw [show 40 + (i.val - 40) = i.val by omega] at h
        exact h
      ·
        by_cases h_3_5 : i.val < 80
        ·
          have h := List.all_eq_true.mp lChk_0_3 (i.val - 60) (List.mem_range.mpr (by omega))
          rw [show 60 + (i.val - 60) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp lChk_0_4 (i.val - 80) (List.mem_range.mpr (by omega))
          rw [show 80 + (i.val - 80) = i.val by omega] at h
          exact h
  ·
    by_cases h_5_11 : i.val < 160
    ·
      by_cases h_5_8 : i.val < 120
      ·
        have h := List.all_eq_true.mp lChk_0_5 (i.val - 100) (List.mem_range.mpr (by omega))
        rw [show 100 + (i.val - 100) = i.val by omega] at h
        exact h
      ·
        by_cases h_6_8 : i.val < 140
        ·
          have h := List.all_eq_true.mp lChk_0_6 (i.val - 120) (List.mem_range.mpr (by omega))
          rw [show 120 + (i.val - 120) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp lChk_0_7 (i.val - 140) (List.mem_range.mpr (by omega))
          rw [show 140 + (i.val - 140) = i.val by omega] at h
          exact h
    ·
      by_cases h_8_11 : i.val < 180
      ·
        have h := List.all_eq_true.mp lChk_0_8 (i.val - 160) (List.mem_range.mpr (by omega))
        rw [show 160 + (i.val - 160) = i.val by omega] at h
        exact h
      ·
        by_cases h_9_11 : i.val < 200
        ·
          have h := List.all_eq_true.mp lChk_0_9 (i.val - 180) (List.mem_range.mpr (by omega))
          rw [show 180 + (i.val - 180) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp lChk_0_10 (i.val - 200) (List.mem_range.mpr (by omega))
          rw [show 200 + (i.val - 200) = i.val by omega] at h
          exact h

theorem luOk_0 (i : Fin 770) (_hlo : 0 ≤ i.val) (_hhi : i.val < 220) (c : Fin 770) :
    ((lRows_0.getD (i.val - 0) []).map fun p => (p.2 : ZMod 1009) * (evalSparseList (uRows.getD p.1 []) c.val : ZMod 1009)).sum = matM (rperm i) (cperm c) := by
  have hchk : checkLUAt_0 i.val = true := by
    by_cases h_0_11 : i.val < 100
    ·
      by_cases h_0_5 : i.val < 40
      ·
        by_cases h_0_2 : i.val < 20
        ·
          have h := List.all_eq_true.mp luChk_0_0 (i.val - 0) (List.mem_range.mpr (by omega))
          rw [show 0 + (i.val - 0) = i.val by omega] at h
          exact h
        ·
          have h := List.all_eq_true.mp luChk_0_1 (i.val - 20) (List.mem_range.mpr (by omega))
          rw [show 20 + (i.val - 20) = i.val by omega] at h
          exact h
      ·
        by_cases h_2_5 : i.val < 60
        ·
          have h := List.all_eq_true.mp luChk_0_2 (i.val - 40) (List.mem_range.mpr (by omega))
          rw [show 40 + (i.val - 40) = i.val by omega] at h
          exact h
        ·
          by_cases h_3_5 : i.val < 80
          ·
            have h := List.all_eq_true.mp luChk_0_3 (i.val - 60) (List.mem_range.mpr (by omega))
            rw [show 60 + (i.val - 60) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp luChk_0_4 (i.val - 80) (List.mem_range.mpr (by omega))
            rw [show 80 + (i.val - 80) = i.val by omega] at h
            exact h
    ·
      by_cases h_5_11 : i.val < 160
      ·
        by_cases h_5_8 : i.val < 120
        ·
          have h := List.all_eq_true.mp luChk_0_5 (i.val - 100) (List.mem_range.mpr (by omega))
          rw [show 100 + (i.val - 100) = i.val by omega] at h
          exact h
        ·
          by_cases h_6_8 : i.val < 140
          ·
            have h := List.all_eq_true.mp luChk_0_6 (i.val - 120) (List.mem_range.mpr (by omega))
            rw [show 120 + (i.val - 120) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp luChk_0_7 (i.val - 140) (List.mem_range.mpr (by omega))
            rw [show 140 + (i.val - 140) = i.val by omega] at h
            exact h
      ·
        by_cases h_8_11 : i.val < 180
        ·
          have h := List.all_eq_true.mp luChk_0_8 (i.val - 160) (List.mem_range.mpr (by omega))
          rw [show 160 + (i.val - 160) = i.val by omega] at h
          exact h
        ·
          by_cases h_9_11 : i.val < 200
          ·
            have h := List.all_eq_true.mp luChk_0_9 (i.val - 180) (List.mem_range.mpr (by omega))
            rw [show 180 + (i.val - 180) = i.val by omega] at h
            exact h
          ·
            have h := List.all_eq_true.mp luChk_0_10 (i.val - 200) (List.mem_range.mpr (by omega))
            rw [show 200 + (i.val - 200) = i.val by omega] at h
            exact h
  have hl : (lRows_0.getD (i.val - 0) []).length ≤ 512 := by
    have hall : lRows_0.all (fun r => decide (r.length ≤ 512)) = true := by decide +kernel
    have hlen : lRows_0.length = 220 := by decide +kernel
    have hm : lRows_0.getD (i.val - 0) [] ∈ lRows_0 := by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    exact of_decide_eq_true (List.all_eq_true.mp hall _ hm)
  have hri : rpermL.getD i.val 770 < 770 := by rw [← rperm_val_eq i]; exact (rperm i).isLt
  obtain ⟨hm, hmb⟩ := origMRow_props (rpermL.getD i.val 770) hri
  have hlb : ∀ p ∈ lRows_0.getD (i.val - 0) [], p.1 < 770 := by
    intro p hp
    have hall : lRows_0.all (fun r => r.all fun q => decide (q.1 < 770)) = true := by decide +kernel
    have hlen : lRows_0.length = 220 := by decide +kernel
    have hrm : lRows_0.getD (i.val - 0) [] ∈ lRows_0 := by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hall _ hrm) p hp)
  have hUs : ∀ p ∈ lRows_0.getD (i.val - 0) [], isSortedLt (uRows.getD p.1 []) = true := by
    intro p hp
    exact ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (uOk ⟨p.1, hlb p hp⟩)).1).1
  have hchkL : checkLURowMerge (lRows_0.getD (i.val - 0) []) uRows invCpermL (origMRow (rpermL.getD i.val 770)) = true :=
    checkLURowMerge_of_take _ uTree invCpermTree _ uTree_depth invCpermTree_depth hlb hmb hchk
  have h := checkLURowMerge_sound _ hl uRows hUs cpermL invCpermL cperm_ok _ hm hmb hchkL c
  rw [← rperm_val_eq i, ← cperm_val_eq c] at h
  exact h

end
end Conjectures.Erdos.P931.IntegerBernsteinK5L3D2
