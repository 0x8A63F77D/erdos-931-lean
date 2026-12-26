module
public import Erdos931.Geometry.Projective.ProjectiveInfinityMap

public section
noncomputable section
namespace P931.UpstreamCurve
open Conjectures.Erdos.P931
open Conjectures.Erdos.P931.ProjectiveTransport
open Conjectures.Erdos.P931.TripleProjective

variable {L : Type*} [Field L] [CharZero L] [IsAlgClosed L] [DecidableEq L]

theorem projective_degree_window (f g : RatFunc L) (S T : Finset L)
    (hf : ∀ c, f ≠ RatFunc.C c) (hg : ∀ c, g ≠ RatFunc.C c)
    (hp : pPoles f = pPoles g)
    (hb : (pPoles f).card + ((pMarks f S \ pMarks g T) ∪ (pMarks g T \ pMarks f S)).card ≤ 2) :
    ((S.card:ℤ)-1)*pDegree f ≤ (T.card:ℤ)*pDegree g ∧
      ((T.card:ℤ)-1)*pDegree g ≤ (S.card:ℤ)*pDegree f := by
  obtain ⟨base, hbase⟩ := pPoles_nonempty f hf
  let e := pointChange base
  have hf0 : f ≠ 0 := by simpa only [map_zero] using hf 0
  have hg0 : g ≠ 0 := by simpa only [map_zero] using hg 0
  have hF : pOrder none (parameterChange base f) < 0 := by
    rw [parameterChange_order base none hf0,pointChange_infinity]
    exact (mem_pPoles _ hf0 _).mp hbase
  have hG : pOrder none (parameterChange base g) < 0 := by
    rw [parameterChange_order base none hg0,pointChange_infinity]
    exact (mem_pPoles _ hg0 _).mp (hp ▸ hbase)
  let F : InfinityPoleMap L := infinityMap (parameterChange base f) hF
  let G : InfinityPoleMap L := infinityMap (parameterChange base g) hG
  have hfp : (pPoles F.map).map e.toEmbedding = pPoles f := pPoles_change base hf0
  have hgp : (pPoles G.map).map e.toEmbedding = pPoles g := pPoles_change base hg0
  have hmF : (pMarks F.map S).map e.toEmbedding = pMarks f S := pMarks_change base hf S
  have hmG : (pMarks G.map T).map e.toEmbedding = pMarks g T := pMarks_change base hg T
  have hp' : pPoles F.map = pPoles G.map :=
    (Finset.map_injective e.toEmbedding) (hfp.trans (hp.trans hgp.symm))
  have hP' : F.poles = G.poles := by
    ext z
    have H := congrArg (fun t : Finset (Option L) => some z ∈ t) hp'
    rw [infinityMap_pPoles,infinityMap_pPoles] at H
    simpa using H
  have hdF : (F.M : ℤ) = pDegree f := by
    have h : pDegree F.map = (F.M : ℤ) := by
      unfold pDegree InfinityPoleMap.M
      exact max_eq_left (by exact_mod_cast F.degree_lt.le)
    rw [← h]
    exact pDegree_change base hf0
  have hdG : (G.M : ℤ) = pDegree g := by
    have h : pDegree G.map = (G.M : ℤ) := by
      unfold pDegree InfinityPoleMap.M
      exact max_eq_left (by exact_mod_cast G.degree_lt.le)
    rw [← h]
    exact pDegree_change base hg0
  rw [← hfp,← hmF,← hmG,← Finset.map_sdiff,← Finset.map_sdiff,← Finset.map_union,
    Finset.card_map,Finset.card_map,infinityMap_pPoles,infinityMap_pMarks,infinityMap_pMarks] at hb
  rw [Finset.card_insert_of_notMem (none_not_mem_lift _)] at hb
  unfold finiteLift at hb
  rw [← Finset.map_sdiff,← Finset.map_sdiff,← Finset.map_union,Finset.card_map,
    Finset.card_map,Finset.card_union_of_disjoint
      (Finset.disjoint_left.mpr (fun a ha hb => (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1))] at hb
  have hE : (((F.marks S \ G.marks T).card : ℤ) + ((G.marks T \ F.marks S).card : ℤ)) ≤
      2-(F.b : ℤ) := by
    unfold InfinityPoleMap.b
    omega
  rw [← hdF,← hdG]
  exact mapDegreeWindow F G S T hP' hE

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.projective_degree_window
