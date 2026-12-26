module
public import Erdos931.Geometry.Projective.ProjectiveInfinityMap
public import Erdos931.Geometry.Disks.StrictDiskProjectiveWronskian

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial ProjectiveTransport
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [DecidableEq K] [IsAlgClosed K]

/-- Reduced rational map in a chart moving an actual selected pole
to infinity. The existing chart is valid in arbitrary characteristic. -/
def strictDiskInfinityChart (f : RatFunc K) (hf : f≠0) (base : Point K)
    (hb : base∈pPoles f) : InfinityPoleMap K :=
  ⟨parameterChange base f,by
    have hp := (mem_pPoles f hf base).mp hb
    have he := parameterChange_order base none hf
    rw [pointChange_infinity] at he
    have h : pOrder none (parameterChange base f)<0 := he ▸ hp
    change -(((parameterChange base f).num.natDegree:ℤ)-(parameterChange base f).denom.natDegree)<0 at h
    omega⟩

theorem strictDiskChart_degree (f : RatFunc K) (hf : f≠0) (base : Point K) (hb : base∈pPoles f) :
    ((strictDiskInfinityChart f hf base hb).M:ℤ)=pDegree f := by
  rw [←pDegree_change base hf]
  have hd := (strictDiskInfinityChart f hf base hb).degree_lt
  change (strictDiskInfinityChart f hf base hb).Q<(strictDiskInfinityChart f hf base hb).M at hd
  change ((strictDiskInfinityChart f hf base hb).M:ℤ)=max
    ((strictDiskInfinityChart f hf base hb).M:ℤ) ((strictDiskInfinityChart f hf base hb).Q:ℤ)
  omega

theorem strictDiskChart_poles (f : RatFunc K) (hf : f≠0) (base : Point K) (hb : base∈pPoles f) :
    (insert none (finiteLift (strictDiskInfinityChart f hf base hb).poles)).map
      (pointChange base).toEmbedding=pPoles f := by
  rw [←TripleProjective.infinityMap_pPoles]
  exact pPoles_change base hf

theorem strictDiskChart_marks (f : RatFunc K) (hf : ∀ c : K,f≠RatFunc.C c)
    (base : Point K) (hb : base∈pPoles f) (S : Finset K) :
    (finiteLift ((strictDiskInfinityChart f (by simpa only [map_zero] using hf 0) base hb).marks S)).map
      (pointChange base).toEmbedding=pMarks f S := by
  rw [←TripleProjective.infinityMap_pMarks]
  exact pMarks_change base hf S

/-- Exact pole multiplicity, including the old exterior direction. -/
theorem strictDiskChart_polePart (f : RatFunc K) (hf : f≠0) (base : Point K) (hb : base∈pPoles f)
    (a : K) :
    (rootMultiplicity a (strictDiskInfinityChart f hf base hb).map.denom:ℤ)=
      polePart (pointChange base (some a)) f := by
  let F := strictDiskInfinityChart f hf base hb
  have hf' : F.map≠0 := (_root_.map_ne_zero _).mpr hf
  rw [←polePart_change base (some a) hf]
  change (rootMultiplicity a F.map.denom:ℤ)=
    max 0 (-((rootMultiplicity a F.map.num:ℤ)-rootMultiplicity a F.map.denom))
  by_cases hpos : 0<rootMultiplicity a F.map.denom
  · rw [numMult_zero F.map hf' a hpos]
    simp
  · have h := not_lt.mp hpos
    omega

theorem strictDiskChart_polePart_infty (f : RatFunc K) (hf : f≠0) (base : Point K)
    (hb : base∈pPoles f) :
    ((strictDiskInfinityChart f hf base hb).M:ℤ)-(strictDiskInfinityChart f hf base hb).Q=polePart base f := by
  change ((strictDiskInfinityChart f hf base hb).map.num.natDegree:ℤ)-(strictDiskInfinityChart f hf base hb).map.denom.natDegree=polePart base f
  rw [←TripleProjective.infinityMap_polePart_infty]
  change polePart none (parameterChange base f)=polePart base f
  rw [polePart_change base none hf,pointChange_infinity]

/-- Every finite target fiber multiplicity is exactly the positive
projective order in the original (finite or exterior) direction. -/
theorem strictDiskChart_fiberPart (f : RatFunc K) (hf : ∀ c : K,f≠RatFunc.C c)
    (base : Point K) (hb : base∈pPoles f) (a c : K) :
    let F := strictDiskInfinityChart f (by simpa only [map_zero] using hf 0) base hb
    rootMultiplicity a (F.fiberPoly c)=
      (pOrder (pointChange base (some a)) (f-RatFunc.C c)).toNat := by
  dsimp only
  let F := strictDiskInfinityChart f (by simpa only [map_zero] using hf 0) base hb
  have he : parameterChange base (f-RatFunc.C c)=F.map-RatFunc.C c := by
    rw [map_sub,parameterChange_const]
    rfl
  rw [←parameterChange_order base (some a) (sub_ne_zero.mpr (hf c)),he]
  rw [TripleProjective.infinityMap_order_shift,pOrder_poly,pOrder_poly]
  change rootMultiplicity a (F.fiberPoly c)=
      ((rootMultiplicity a (F.fiberPoly c):ℤ)-rootMultiplicity a F.map.denom).toNat
  by_cases hp : 0<rootMultiplicity a (F.fiberPoly c)
  · have hE := (rootMultiplicity_pos (F.fiberPoly_ne_zero c)).mp hp
    have hq : rootMultiplicity a F.map.denom=0 :=
      rootMultiplicity_eq_zero (by exact F.fiber_eval_denom_ne_zero c a hE)
    rw [hq,Nat.cast_zero,sub_zero,Int.toNat_natCast]
  · omega

/-- Explicit transfer of a projective finite-label fiber into the
new chart, with its actual finite coordinate. The selected base
is a pole and therefore cannot be a member of any finite fiber. -/
theorem strictDiskChart_fiber_lift (f : RatFunc K) (hf : ∀ c : K,f≠RatFunc.C c)
    (base : Point K) (hb : base∈pPoles f) (P : Point K) (c : K)
    (hP : 0<pOrder P (f-RatFunc.C c)) :
    ∃ a : K,pointChange base (some a)=P ∧
      rootMultiplicity a ((strictDiskInfinityChart f (by simpa only [map_zero] using hf 0) base hb).fiberPoly c)=
        (pOrder P (f-RatFunc.C c)).toNat := by
  let F := strictDiskInfinityChart f (by simpa only [map_zero] using hf 0) base hb
  let Q := (pointChange base).symm P
  have hQ : pointChange base Q=P := Equiv.apply_symm_apply _ _
  cases h : Q with
  | none =>
    have h' : pOrder none (F.map-RatFunc.C c)>0 := by
      have he := parameterChange_order base none (sub_ne_zero.mpr (hf c))
      rw [map_sub,parameterChange_const] at he
      rw [h] at hQ
      rw [hQ] at he
      change pOrder none (parameterChange base f-RatFunc.C c)>0
      exact he.symm ▸ hP
    rw [TripleProjective.infinityMap_order_shift,pOrder_poly,pOrder_poly,F.fiberPoly_degree] at h'
    have hd := F.degree_lt
    change F.Q<F.M at hd
    change 0 < -(F.M:ℤ)-(-(F.Q:ℤ)) at h'
    omega
  | some a =>
    rw [h] at hQ
    exact ⟨a,hQ,by rw [←hQ]; exact strictDiskChart_fiberPart f hf base hb a c⟩

/-- The selected pole coordinate also preserves the actual separable
Wronskian, in prime characteristic. -/
theorem strictDiskChart_separable (p : ℕ) [Fact p.Prime] [CharP K p]
    (f : RatFunc K) (hf : f≠0) (base : Point K) (hb : base∈pPoles f) :
    (strictDiskInfinityChart f hf base hb).W≠0 ↔ wronskian f.num f.denom≠0 := by
  exact not_congr (strictDisk_wronskian_change p base f hf)

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDiskChart_degree
#print axioms Conjectures.Erdos.P931.strictDiskChart_poles
#print axioms Conjectures.Erdos.P931.strictDiskChart_marks
#print axioms Conjectures.Erdos.P931.strictDiskChart_polePart
#print axioms Conjectures.Erdos.P931.strictDiskChart_polePart_infty
#print axioms Conjectures.Erdos.P931.strictDiskChart_fiberPart
#print axioms Conjectures.Erdos.P931.strictDiskChart_fiber_lift
#print axioms Conjectures.Erdos.P931.strictDiskChart_separable
