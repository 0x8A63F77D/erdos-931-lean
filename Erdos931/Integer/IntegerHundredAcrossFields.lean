module
public import Erdos931.Integer.Parameters.K10L3D4.IntegerK10L3D4
public import Erdos931.Integer.Parameters.K10L4D3.IntegerK10L4D3
public import Erdos931.Integer.Parameters.K11L3D4.IntegerK11L3D4
public import Erdos931.Integer.Parameters.K11L3D5.IntegerK11L3D5
public import Erdos931.Integer.Parameters.K12L3D5.IntegerK12L3D5
public import Erdos931.Integer.Parameters.K12L4D3.IntegerK12L4D3
public import Erdos931.Integer.Parameters.K13L3D5.IntegerK13L3D5
public import Erdos931.Integer.Parameters.K13L3D6.IntegerK13L3D6
public import Erdos931.Integer.Parameters.K13L4D4.IntegerK13L4D4
public import Erdos931.Integer.Parameters.K14L3D5.IntegerK14L3D5
public import Erdos931.Integer.Parameters.K14L3D6.IntegerK14L3D6
public import Erdos931.Integer.Parameters.K14L4D4.IntegerK14L4D4
public import Erdos931.Integer.Parameters.K15L3D6.IntegerK15L3D6
public import Erdos931.Integer.Parameters.K15L3D7.IntegerK15L3D7
public import Erdos931.Integer.Parameters.K16L3D7.IntegerK16L3D7
public import Erdos931.Integer.Parameters.K16L4D5.IntegerK16L4D5
public import Erdos931.Integer.Parameters.K17L3D7.IntegerK17L3D7
public import Erdos931.Integer.Parameters.K19L3D8.IntegerK19L3D8
public import Erdos931.Integer.Parameters.K20L3D8.IntegerK20L3D8
public import Erdos931.Integer.Parameters.K21L3D9.IntegerK21L3D9
public import Erdos931.Integer.Parameters.K7L3D3.IntegerK7L3D3
public import Erdos931.Integer.Parameters.K9L3D4.IntegerK9L3D4
public import Erdos931.Integer.Parameters.K10L5D2.IntegerMultiK10L5D2
public import Erdos931.Integer.Parameters.K11L4D3.IntegerMultiK11L4D3
public import Erdos931.Integer.Parameters.K12L3D4.IntegerMultiK12L3D4
public import Erdos931.Integer.Parameters.K17L4D5.IntegerMultiK17L4D5
public import Erdos931.Integer.Parameters.K18L3D7.IntegerMultiK18L3D7
public import Erdos931.Integer.Parameters.K19L4D5.IntegerMultiK19L4D5
public import Erdos931.Integer.Parameters.K24L3D8.IntegerMultiK24L3D8
public import Erdos931.Integer.Parameters.K24L3D9.IntegerMultiK24L3D9
public import Erdos931.Integer.Parameters.K24L4D7.IntegerMultiK24L4D7
public import Erdos931.Integer.Parameters.K7L4D2.IntegerMultiK7L4D2
public import Erdos931.Integer.Parameters.K8L4D2.IntegerMultiK8L4D2
public import Erdos931.Integer.IntegerNineThreeThree
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch10
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch11
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch12
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch13
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch14
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch15
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch16
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch17
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch18
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch19
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch2
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch20
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch21
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch22
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch23
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch24
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch25
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch26
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch27
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch28
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch29
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch3
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch30
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch31
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch32
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch33
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch34
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch35
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch36
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch37
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch4
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch5
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch6
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch7
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch8
public import Erdos931.Integer.Ordinary.IntegerOrdinaryBatch9
public import Erdos931.Triple.IntegerCenteredTriples

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerCenteredDispatch
open GeneralFirstOrder

private def AcrossFields (t : ℕ × ℕ × ℕ) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K],
    ∀ F G : InfinityPoleMap K, F.poles = ∅ → G.poles = ∅ →
      (exceptional (centeredLabels t.1) (centeredLabels t.2.1) F G).card ≤ 1 →
      G.M = t.2.2 * F.M → False

private def CoveredList (xs : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ t ∈ xs, AcrossFields t

private theorem emptyListCovered : CoveredList [] := by
  intro t ht
  exact False.elim (List.not_mem_nil ht)

private theorem prependCase {t : ℕ × ℕ × ℕ} {xs : List (ℕ × ℕ × ℕ)}
    (h : AcrossFields t) (hs : CoveredList xs) : CoveredList (t :: xs) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact h
  · exact hs a ha

private theorem joinCases {xs ys : List (ℕ × ℕ × ℕ)}
    (h : CoveredList xs) (g : CoveredList ys) : CoveredList (xs ++ ys) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (h a) (g a)

private theorem knownChunk0 : CoveredList [(7, 3, 3), (7, 4, 2), (8, 4, 2), (9, 3, 3), (9, 3, 4), (9, 5, 2), (10, 3, 4), (10, 4, 3), (10, 5, 2), (11, 3, 4)] := by
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK7L3D3.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerMultiK7L4D2.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerMultiK8L4D2.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerNineThreeThree.no_centered_nine_three_three F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK9L3D4.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK9L5D2.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK10L3D4.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK10L4D3.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerMultiK10L5D2.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK11L3D4.no_centered F G hF hG hj hD
  exact emptyListCovered

private theorem knownChunk1 : CoveredList [(11, 3, 5), (11, 4, 3), (11, 6, 2), (12, 3, 4), (12, 3, 5), (12, 4, 3), (12, 6, 2), (13, 3, 5), (13, 3, 6), (13, 4, 4)] := by
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK11L3D5.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerMultiK11L4D3.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK11L6D2.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerMultiK12L3D4.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK12L3D5.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK12L4D3.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK12L6D2.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK13L3D5.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK13L3D6.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK13L4D4.no_centered F G hF hG hj hD
  exact emptyListCovered

private theorem knownChunk2 : CoveredList [(13, 5, 3), (13, 7, 2), (14, 3, 5), (14, 3, 6), (14, 4, 4), (14, 5, 3), (14, 7, 2), (15, 3, 5), (15, 3, 6), (15, 3, 7)] := by
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK13L5D3.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK13L7D2.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK14L3D5.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK14L3D6.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK14L4D4.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK14L5D3.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK14L7D2.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK15L3D5.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK15L3D6.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK15L3D7.no_centered F G hF hG hj hD
  exact emptyListCovered

private theorem knownChunk3 : CoveredList [(15, 4, 4), (15, 5, 3), (15, 8, 2), (16, 3, 7), (16, 4, 4), (16, 4, 5), (16, 6, 3), (16, 8, 2), (17, 3, 6), (17, 3, 7)] := by
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK15L4D4.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK15L5D3.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK15L8D2.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK16L3D7.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK16L4D4.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK16L4D5.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK16L6D3.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK16L8D2.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK17L3D6.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK17L3D7.no_centered F G hF hG hj hD
  exact emptyListCovered

private theorem knownChunk4 : CoveredList [(17, 3, 8), (17, 4, 5), (17, 5, 4), (17, 6, 3), (17, 9, 2), (18, 3, 6), (18, 3, 7), (18, 3, 8), (18, 4, 5), (18, 5, 4)] := by
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK17L3D8.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerMultiK17L4D5.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK17L5D4.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK17L6D3.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK17L9D2.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK18L3D6.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerMultiK18L3D7.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK18L3D8.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK18L4D5.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK18L5D4.no_centered F G hF hG hj hD
  exact emptyListCovered

private theorem knownChunk5 : CoveredList [(18, 6, 3), (18, 9, 2), (19, 3, 7), (19, 3, 8), (19, 3, 9), (19, 4, 5), (19, 5, 4), (19, 7, 3), (19, 10, 2), (20, 3, 7)] := by
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK18L6D3.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK18L9D2.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK19L3D7.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK19L3D8.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK19L3D9.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerMultiK19L4D5.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK19L5D4.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK19L7D3.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK19L10D2.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK20L3D7.no_centered F G hF hG hj hD
  exact emptyListCovered

private theorem knownChunk6 : CoveredList [(20, 3, 8), (20, 3, 9), (20, 4, 5), (20, 4, 6), (20, 5, 4), (20, 7, 3), (20, 10, 2), (21, 3, 7), (21, 3, 9), (21, 3, 10)] := by
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK20L3D8.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK20L3D9.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK20L4D5.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK20L4D6.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK20L5D4.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK20L7D3.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK20L10D2.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK21L3D7.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK21L3D9.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK21L3D10.no_centered F G hF hG hj hD
  exact emptyListCovered

private theorem knownChunk7 : CoveredList [(21, 4, 6), (21, 5, 5), (21, 6, 4), (21, 7, 3), (21, 11, 2), (22, 3, 8), (22, 3, 10), (22, 4, 6), (22, 5, 5), (22, 6, 4)] := by
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK21L4D6.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK21L5D5.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK21L6D4.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK21L7D3.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK21L11D2.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK22L3D8.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK22L3D10.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK22L4D6.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK22L5D5.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK22L6D4.no_centered F G hF hG hj hD
  exact emptyListCovered

private theorem knownChunk8 : CoveredList [(22, 8, 3), (22, 11, 2), (23, 3, 8), (23, 3, 10), (23, 3, 11), (23, 4, 6), (23, 4, 7), (23, 5, 5), (23, 6, 4), (23, 8, 3)] := by
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK22L8D3.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK22L11D2.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK23L3D8.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK23L3D10.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK23L3D11.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK23L4D6.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK23L4D7.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK23L5D5.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK23L6D4.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK23L8D3.no_centered F G hF hG hj hD
  exact emptyListCovered

private theorem knownChunk9 : CoveredList [(23, 12, 2), (24, 3, 8), (24, 3, 9), (24, 3, 11), (24, 4, 6), (24, 4, 7), (24, 5, 5), (24, 6, 4), (24, 8, 3), (24, 12, 2)] := by
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK23L12D2.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerMultiK24L3D8.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerMultiK24L3D9.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK24L3D11.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK24L4D6.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerMultiK24L4D7.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK24L5D5.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK24L6D4.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK24L8D3.no_centered F G hF hG hj hD
  refine prependCase ?_ ?_
  · intro K _ _ _ _ F G hF hG hj hD
    exact IntegerK24L12D2.no_centered F G hF hG hj hD
  exact emptyListCovered

theorem verifiedHundredAcrossFields (k l d : ℕ) (h : (k,l,d) ∈ verifiedTriples)
    (K : Type) [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]
    (F G : InfinityPoleMap K) (hF : F.poles = ∅) (hG : G.poles = ∅)
    (hj : (exceptional (centeredLabels k) (centeredLabels l) F G).card ≤ 1)
    (hD : G.M = d * F.M) : False := by
  have allCovered : CoveredList verifiedTriples :=
    (joinCases (joinCases (joinCases knownChunk0 knownChunk1) (joinCases knownChunk2 (joinCases knownChunk3 knownChunk4))) (joinCases (joinCases knownChunk5 knownChunk6) (joinCases knownChunk7 (joinCases knownChunk8 knownChunk9))))
  exact allCovered (k,l,d) h K F G hF hG hj hD

end Conjectures.Erdos.P931.IntegerCenteredDispatch
#print axioms Conjectures.Erdos.P931.IntegerCenteredDispatch.verifiedHundredAcrossFields
