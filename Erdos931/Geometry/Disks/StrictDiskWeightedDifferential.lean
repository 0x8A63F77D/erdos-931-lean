module
public import Erdos931.Geometry.Disks.StrictDiskResidueExclusion
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderLocal

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial GeneralFirstOrder
open scoped LaurentSeries BigOperators
noncomputable section
variable {K : Type*} [Field K]

def strictDiskWeightedLog (S : Finset K) (F G : InfinityPoleMap K) (a : ℕ) : RatFunc K :=
  F.map^a*markedLogForm S G.map

theorem strictDisk_omega_ne_zero [DecidableEq K] (S : Finset K)
    (F G : InfinityPoleMap K) (a : ℕ) (hW : G.W≠0) :
    strictDiskWeightedLog S F G a≠0 := by
  unfold strictDiskWeightedLog markedLogForm rationalDerivative
  exact mul_ne_zero (pow_ne_zero _ (mapNe F)) (div_ne_zero
    (div_ne_zero (RatFunc.algebraMap_ne_zero hW)
      (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 G.map.denom_ne_zero)))
    (Finset.prod_ne_zero_iff.mpr fun c _=>subLabelNe G c))

/-- A finite shift by a constant leaves an actual pole index unchanged
over every coefficient characteristic. -/
theorem strictDisk_pole_shift_order {g : LS K} (hg : g≠0) (d : ℤ) (hd : 0<d)
    (ho : g.order= -d) (c : K) :
    g-seriesConstant c≠0 ∧ (g-seriesConstant c).order= -d := by
  have hJ := jetOrder_of_order ho.ge
  have hreg : jetOrder (-d) (seriesConstant c) := fun j hj=>
    seriesConstant_order c j (by omega)
  have hc : (g-seriesConstant c).coeff (-d)≠0 := by
    rw [HahnSeries.coeff_sub,seriesConstant_order c (-d) (by omega),sub_zero,←ho]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hg
  exact ⟨HahnSeries.ne_zero_of_coeff_ne_zero hc,exactOrder_of_coeff (jetOrder_sub hJ hreg) hc⟩

theorem strictDisk_pole_product (g : LS K) (hg : g≠0) (d : ℤ) (hd : 0<d)
    (ho : g.order= -d) (S : Finset K) :
    (∏ c∈S,(g-seriesConstant c))≠0 ∧
      (∏ c∈S,(g-seriesConstant c)).order= -((S.card:ℤ)*d) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [HahnSeries.order_one]
  | @insert c S hc ih =>
    have h := strictDisk_pole_shift_order hg d hd ho c
    rw [Finset.prod_insert hc,Finset.card_insert_of_notMem hc]
    refine ⟨mul_ne_zero h.1 ih.1,?_⟩
    rw [HahnSeries.order_mul h.1 ih.1,h.2,ih.2]
    push_cast
    ring

theorem strictDisk_map_pole_bound [DecidableEq K] (F : InfinityPoleMap K) (z : K) :
    jetOrder (-(pole F z:ℤ)) (localRatAlg z F.map) := by
  by_cases hz : z∈F.poles
  · apply jetOrder_of_order
    rw [localOrder z F.map (mapNe F),poleOrder F z hz]
  · rw [pole,finitePoleAbsent F z hz,Int.natCast_zero,neg_zero]
    exact mapRegular F z hz

/-- At finite reduced poles, strict slope margin makes the weighted
logarithmic form regular, regardless of wild ramification. -/
theorem strictDisk_weighted_local_pole [DecidableEq K] (S : Finset K)
    (F G : InfinityPoleMap K) (a : ℕ) (z : K) (hz : z∈G.poles)
    (hm : (S.card:ℤ)*pole G z-(pole G z:ℤ)>(a:ℤ)*pole F z) :
    jetOrder 0 (localRatAlg z (strictDiskWeightedLog S F G a)) := by
  let g := localRatAlg z G.map
  let d : ℤ := (pole G z:ℤ)
  have hg0 : g≠0 := (map_ne_zero_iff _ (localRatAlg_injective z)).mpr (mapNe G)
  have hd : 0<d := by dsimp [d]; exact_mod_cast (polePos G z).mpr hz
  have horder : g.order= -d := by rw [localOrder z G.map (mapNe G),poleOrder G z hz]
  have hprod := strictDisk_pole_product g hg0 d hd horder S
  have hpc : (∏ c∈S,(g-seriesConstant c)).coeff (-((S.card:ℤ)*d))≠0 := by
    rw [←hprod.2]
    exact HahnSeries.coeff_order_eq_zero.not.mpr hprod.1
  have hlog := strictDisk_coeff_div (jetOrder_derivative (jetOrder_of_order horder.ge))
    (jetOrder_of_order hprod.2.ge) hpc
  have hp := (polePowLeading (localRatAlg z F.map) (strictDisk_map_pole_bound F z) a).1
  unfold strictDiskWeightedLog markedLogForm
  rw [map_mul,map_pow,map_div₀,localRatDerivative_commutes,map_prod]
  simp_rw [map_sub,localRatAlg_constant]
  intro j hj
  apply jetOrder_mul hp hlog.1
  dsimp [d]
  linarith

/-- At a genuine reduced marked point with F regular, the finite
residue is the map value power times the actual fiber multiplicity.
This includes wild multiplicities without assuming a nonzero residue. -/
theorem strictDisk_weighted_residue [DecidableEq K] (S : Finset K)
    (F G : InfinityPoleMap K) (a : ℕ) (z c : K) (hc : c∈S)
    (hz : z∈G.fiberSet c) (hf : z∉F.poles) :
    jetOrder (-1) (localRatAlg z (strictDiskWeightedLog S F G a)) ∧
      (localRatAlg z (strictDiskWeightedLog S F G a)).coeff (-1)=
        (localRatAlg z F.map).coeff 0 ^ a *
        ((rootMultiplicity z (G.fiberPoly c):K)/∏ j∈S.erase c,(c-j)) := by
  have hlog := strictDisk_markedLogForm_residue_of_fiber S G z c hc hz
  rw [←localRatAlg_eq] at hlog
  have hp := polePowLeading (localRatAlg z F.map) (mapRegular F z hf) a
  rw [mul_zero] at hp
  unfold strictDiskWeightedLog
  rw [map_mul,map_pow]
  have hh := coeff_mul_at_bound hp.1 hlog.1
  rw [zero_add,hp.2,hlog.2] at hh
  exact ⟨by simpa only [zero_add] using jetOrder_mul hp.1 hlog.1,hh⟩

/-- At any finite nonpole and nonmark of G the weighted form is
regular provided F has no pole there. -/
theorem strictDisk_weighted_regular [DecidableEq K] (S : Finset K)
    (F G : InfinityPoleMap K) (a : ℕ) (z : K) (hf : z∉F.poles) (hg : z∉G.poles)
    (hm : z∉G.marks S) :
    jetOrder 0 (localRatAlg z (strictDiskWeightedLog S F G a)) := by
  unfold strictDiskWeightedLog
  rw [map_mul,map_pow]
  have hp := polePowLeading (localRatAlg z F.map) (mapRegular F z hf) a
  rw [mul_zero] at hp
  simpa only [add_zero] using jetOrder_mul hp.1 (logRegular G S z hg hm)

/-- Exact leading coefficient order at infinity, using the actual wild
derivative exponent e rather than incorrectly substituting pole order
when p divides it. -/
theorem strictDisk_weighted_infinity_order [DecidableEq K] (S : Finset K)
    (F G : InfinityPoleMap K) (a : ℕ) (hW : G.W≠0) :
    (infRatAlg (strictDiskWeightedLog S F G a)).order=
      (S.card:ℤ)*((G.M:ℤ)-G.Q)-strictDiskPoleLeadIndex (infRatAlg G.map)-
        (a:ℤ)*((F.M:ℤ)-F.Q)+1 := by
  let g := infRatAlg G.map
  let d : ℤ := (G.M:ℤ)-G.Q
  let n : ℤ := (F.M:ℤ)-F.Q
  have hG := G.degree_lt
  have hd : 0<d := by dsimp [d]; change G.Q<G.M at hG; omega
  have hg0 : g≠0 := (map_ne_zero_iff _ infRatAlg_injective).mpr (mapNe G)
  have hgo : g.order= -d := infRatAlg_order G.map (mapNe G)
  have hfo : (infRatAlg F.map).order= -n := infRatAlg_order F.map (mapNe F)
  have hprod := strictDisk_pole_product g hg0 d hd hgo S
  have hder : rationalDerivative G.map≠0 :=
    div_ne_zero (RatFunc.algebraMap_ne_zero hW)
      (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 G.map.denom_ne_zero))
  have hDer := (map_ne_zero_iff _ infRatAlg_injective).mpr hder
  have hdf := infRatDerivative_commutes G.map
  have hdo : (LaurentSeries.derivative K g).order=
      (-2:ℤ)+(infRatAlg (rationalDerivative G.map)).order := by
    change (LaurentSeries.derivative K (infRatAlg G.map)).order=_
    rw [hdf]
    change (inverseJacobian*infRatAlg (rationalDerivative G.map)).order=_
    rw [HahnSeries.order_mul inverseJacobian_ne_zero hDer]
    congr 1
    simp [inverseJacobian]
  have hde : (infRatAlg (rationalDerivative G.map)).order=
      1-strictDiskPoleLeadIndex g := by
    unfold strictDiskPoleLeadIndex
    omega
  have hF0 := (map_ne_zero_iff _ infRatAlg_injective).mpr (mapNe F)
  unfold strictDiskWeightedLog markedLogForm
  rw [map_mul,map_pow,map_div₀,map_prod]
  simp_rw [map_sub,AlgHom.commutes,LaurentSeries.algebraMap_apply,HahnSeries.C_apply]
  change ((infRatAlg F.map)^a*(infRatAlg (rationalDerivative G.map)/
      ∏ c∈S,(g-seriesConstant c))).order=_
  rw [HahnSeries.order_mul (pow_ne_zero _ hF0) (div_ne_zero hDer hprod.1),
    HahnSeries.order_pow,order_div_exact hDer hprod.1,hfo,hprod.2,hde]
  simp only [nsmul_eq_mul]
  dsimp [n,d,g]
  ring

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_omega_ne_zero
#print axioms Conjectures.Erdos.P931.strictDisk_pole_shift_order
#print axioms Conjectures.Erdos.P931.strictDisk_pole_product
#print axioms Conjectures.Erdos.P931.strictDisk_map_pole_bound
#print axioms Conjectures.Erdos.P931.strictDisk_weighted_local_pole
#print axioms Conjectures.Erdos.P931.strictDisk_weighted_residue
#print axioms Conjectures.Erdos.P931.strictDisk_weighted_regular
#print axioms Conjectures.Erdos.P931.strictDisk_weighted_infinity_order
