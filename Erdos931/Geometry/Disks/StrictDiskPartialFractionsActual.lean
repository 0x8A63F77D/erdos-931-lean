module
public import Erdos931.Geometry.Disks.StrictDiskWildLaurent
public import Erdos931.Geometry.Disks.StrictDiskResidueMoments

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped LaurentSeries PowerSeries BigOperators
noncomputable section
variable {K : Type*} [Field K]

def strictDiskSimpleTerm (a c : K) : RatFunc K :=
  algebraMap K[X] (RatFunc K) (C c) / algebraMap K[X] (RatFunc K) (X-C a)

def strictDiskSimpleSum (S : Finset K) (r : K→K) : RatFunc K :=
  ∑ a∈S,strictDiskSimpleTerm a (r a)

theorem strictDisk_polyRegular (P : K[X]) : jetOrder 0 (polyAsLaurent P) := by
  intro j hj
  rw [polyAsLaurent,PowerSeries.coeff_coe,ite_eq_left hj]

theorem strictDisk_localPoly_C (z c : K) :
    localPolyAlg z (C c)=seriesConstant c := by
  change localPolyAlg z (algebraMap K K[X] c)=seriesConstant c
  rw [AlgHom.commutes,LaurentSeries.algebraMap_apply,HahnSeries.C_apply]
  rfl

/-- Local simple term and its actual residue. -/
theorem strictDisk_simpleTerm_local [DecidableEq K] (a c z : K) :
    jetOrder (-1) (localRatAlg z (strictDiskSimpleTerm a c)) ∧
      (localRatAlg z (strictDiskSimpleTerm a c)).coeff (-1)=
        if z=a then c else 0 := by
  classical
  rw [strictDiskSimpleTerm,localRatAlg_apply_fraction,strictDisk_localPoly_C]
  rw [localPolyAlg_apply]
  have he : (X-C a : K[X]).comp (X+C z)=X+C (z-a) := by
    simp [sub_eq_add_neg]
    ring
  rw [he]
  by_cases h : z=a
  · subst z
    simp only [sub_self,C_0,add_zero,ite_true]
    have ho : (polyAsLaurent (X:K[X])).order=1 := by
      rw [polyAsLaurent_order X_ne_zero,natTrailingDegree_X]
      rfl
    have hc : (polyAsLaurent (X:K[X])).coeff 1=1 := by
      rw [show (1:ℤ)=((1:ℕ):ℤ) by rfl,polyAsLaurent_coeff]
      simp
    have hh := strictDisk_coeff_div (seriesConstant_order c) (jetOrder_of_order ho.ge)
      (by rw [hc]; exact one_ne_zero)
    change jetOrder (0-1) _ ∧ _=_ at hh
    simpa only [zero_sub,seriesConstant_coeff,hc,div_one] using hh
  · rw [ite_eq_right h]
    have hc : (polyAsLaurent (X+C (z-a))).coeff 0=z-a := by
      rw [show (0:ℤ)=((0:ℕ):ℤ) by rfl,polyAsLaurent_coeff]
      simp
    have hh := strictDisk_coeff_div (seriesConstant_order c) (strictDisk_polyRegular _)
      (by rw [hc]; exact sub_ne_zero.mpr h)
    have hreg : jetOrder 0 (seriesConstant c/polyAsLaurent (X+C (z-a))) := by
      simpa only [sub_zero] using hh.1
    exact ⟨fun j hj=>hreg j (by omega),hreg (-1) (by omega)⟩

theorem strictDisk_jetOrder_sum {ι : Type*} (S : Finset ι) (f : ι→LS K) (n : ℤ)
    (h : ∀ i∈S,jetOrder n (f i)) : jetOrder n (∑ i∈S,f i) := by
  intro j hj
  rw [HahnSeries.coeff_sum]
  exact Finset.sum_eq_zero (fun i hi=>h i hi j hj)

/-- The entire actual partial fraction expansion has residue r(z) at
a listed pole, and residue zero at all other finite points. -/
theorem strictDisk_simpleSum_local (S : Finset K) (r : K→K) (z : K) [DecidableEq K] :
    jetOrder (-1) (localRatAlg z (strictDiskSimpleSum S r)) ∧
      (localRatAlg z (strictDiskSimpleSum S r)).coeff (-1)=
        if z∈S then r z else 0 := by
  unfold strictDiskSimpleSum
  rw [map_sum]
  refine ⟨strictDisk_jetOrder_sum S _ _ (fun a _=>(strictDisk_simpleTerm_local a (r a) z).1),?_⟩
  rw [HahnSeries.coeff_sum]
  change (∑ a∈S,(localRatAlg z (strictDiskSimpleTerm a (r a))).coeff (-1))=_
  simp_rw [(strictDisk_simpleTerm_local _ _ _).2]
  by_cases hz : z∈S
  · rw [ite_eq_left hz,Finset.sum_eq_single z]
    · simp
    · intro a ha hne
      simp [Ne.symm hne]
    · exact fun h=>False.elim (h hz)
  · rw [ite_eq_right hz]
    apply Finset.sum_eq_zero
    intro a ha
    have h : z≠a := fun h=>hz (h ▸ ha)
    simp [h]

theorem strictDisk_infPoly_C (c : K) : infPolyAlg (C c)=seriesConstant c := by
  change infPolyAlg (algebraMap K K[X] c)=_
  rw [AlgHom.commutes,LaurentSeries.algebraMap_apply,HahnSeries.C_apply]
  rfl

theorem strictDisk_simpleTerm_inf (a c : K) :
    infRatAlg (strictDiskSimpleTerm a c)=
      seriesConstant c/(HahnSeries.single (-1:ℤ) (1:K)-seriesConstant a) := by
  rw [strictDiskSimpleTerm,infRatAlg_apply_fraction,strictDisk_infPoly_C,map_sub,strictDisk_infPoly_C]
  simp [infPolyAlg]

theorem strictDisk_infDen_leading (a : K) :
    jetOrder (-1) (HahnSeries.single (-1:ℤ) (1:K)-seriesConstant a) ∧
      (HahnSeries.single (-1:ℤ) (1:K)-seriesConstant a).coeff (-1)=1 := by
  constructor
  · intro j hj
    simp [HahnSeries.coeff_sub,seriesConstant,show j≠0 by omega,show j≠ -1 by omega]
  · simp [HahnSeries.coeff_sub,seriesConstant]

theorem strictDisk_simpleTerm_inf_regular (a c : K) :
    jetOrder 1 (infRatAlg (strictDiskSimpleTerm a c)) := by
  rw [strictDisk_simpleTerm_inf]
  have h := strictDisk_infDen_leading a
  have hh := strictDisk_coeff_div (seriesConstant_order c) h.1 (by rw [h.2]; exact one_ne_zero)
  simpa only [zero_sub,neg_neg] using hh.1

theorem strictDisk_simpleSum_inf_regular (S : Finset K) (r : K→K) :
    jetOrder 1 (infRatAlg (strictDiskSimpleSum S r)) := by
  rw [strictDiskSimpleSum,map_sum]
  exact strictDisk_jetOrder_sum S _ _ (fun a _=>strictDisk_simpleTerm_inf_regular a (r a))

/-- The exact actual infinity coefficient recurrence for 1/(t-a),
proved by multiplying by its Laurent denominator. -/
theorem strictDisk_simpleTerm_inf_coeff (a c : K) (n : ℕ) :
    (infRatAlg (strictDiskSimpleTerm a c)).coeff ((n:ℤ)+1)=c*a^n := by
  let s := infRatAlg (strictDiskSimpleTerm a c)
  have hs : jetOrder 1 s := strictDisk_simpleTerm_inf_regular a c
  have hden := strictDisk_infDen_leading a
  have hb : HahnSeries.single (-1:ℤ) (1:K)-seriesConstant a≠0 :=
    HahnSeries.ne_zero_of_coeff_ne_zero (by rw [hden.2]; exact one_ne_zero)
  have he : (HahnSeries.single (-1:ℤ) (1:K)-seriesConstant a)*s=seriesConstant c := by
    rw [mul_comm]
    change infRatAlg (strictDiskSimpleTerm a c)*_=_
    rw [strictDisk_simpleTerm_inf,div_mul_cancel₀ _ hb]
  have hrec (j : ℤ) :
      s.coeff (j+1)-a*s.coeff j=(seriesConstant c).coeff j := by
    have hh := congrArg (fun t : LS K=>t.coeff j) he
    rw [sub_mul,HahnSeries.coeff_sub,HahnSeries.coeff_single_mul] at hh
    change 1*s.coeff (j-(-1))-(HahnSeries.single 0 a*s).coeff j=_ at hh
    rw [HahnSeries.coeff_single_mul,one_mul,sub_zero,show j-(-1)=j+1 by omega] at hh
    exact hh
  change s.coeff ((n:ℤ)+1)=_
  induction n with
  | zero =>
    have hh := hrec 0
    rw [hs 0 (by decide),mul_zero,sub_zero,seriesConstant_coeff] at hh
    simpa using hh
  | succ n ih =>
    have hh := hrec ((n:ℤ)+1)
    rw [show (seriesConstant c).coeff ((n:ℤ)+1)=0 by
      simp [seriesConstant,show (n:ℤ)+1≠0 by omega],ih] at hh
    have h1 := sub_eq_zero.mp hh
    simpa only [Nat.cast_succ,pow_succ,mul_comm a (c*a^n),mul_assoc] using h1

theorem strictDisk_simpleSum_inf_coeff (S : Finset K) (r : K→K) (n : ℕ) :
    (infRatAlg (strictDiskSimpleSum S r)).coeff ((n:ℤ)+1)=strictDiskMoment S r n := by
  rw [strictDiskSimpleSum,map_sum,HahnSeries.coeff_sum]
  exact Finset.sum_congr rfl (fun a _=>strictDisk_simpleTerm_inf_coeff a (r a) n)

/-- Decomposition of an actual rational function with only simple
finite poles and vanishing at infinity. No characteristic-zero
assumption is used. The remainder has no finite poles and no
polynomial part because of its positive infinity order. -/
theorem strictDisk_actual_partialFractions [IsAlgClosed K] [DecidableEq K]
    (f : RatFunc K) (S : Finset K)
    (hloc : ∀ z,jetOrder (-1) (localRatAlg z f))
    (hout : ∀ z∉S,jetOrder 0 (localRatAlg z f))
    (hinf : jetOrder 1 (infRatAlg f)) :
    f=strictDiskSimpleSum S (fun z=>(localRatAlg z f).coeff (-1)) := by
  let r := fun z=>(localRatAlg z f).coeff (-1)
  let g := f-strictDiskSimpleSum S r
  have hreg (z : K) : jetOrder 0 (localRatAlg z g) := by
    change jetOrder 0 (localRatAlg z (f-strictDiskSimpleSum S r))
    rw [map_sub]
    have hs := strictDisk_simpleSum_local S r z
    have hh := jetOrder_sub (hloc z) hs.1
    apply jetOrder_succ hh
    rw [HahnSeries.coeff_sub,hs.2]
    by_cases hz : z∈S
    · simp [hz,r]
    · rw [ite_eq_right hz,hout z hz (-1) (by omega),sub_zero]
  have hginf : jetOrder 1 (infRatAlg g) := by
    change jetOrder 1 (infRatAlg (f-strictDiskSimpleSum S r))
    rw [map_sub]
    exact jetOrder_sub hinf (strictDisk_simpleSum_inf_regular S r)
  change f=strictDiskSimpleSum S r
  by_contra h
  have hg : g≠0 := sub_ne_zero.mpr h
  have hden : g.denom.natDegree=0 := by
    by_contra hn
    have hd : g.denom.degree≠0 := by
      rw [degree_eq_natDegree g.denom_ne_zero]
      exact_mod_cast hn
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root g.denom hd
    change g.denom.eval z=0 at hz
    have hn0 : g.num.eval z≠0 := by
      intro hn
      obtain ⟨u,v,he⟩ := RatFunc.isCoprime_num_denom g
      have he' := congrArg (fun p : K[X]=>p.eval z) he
      simp [hn,hz] at he'
    have hdenpos := (rootMultiplicity_pos g.denom_ne_zero).mpr hz
    have ho := ratLocalSeries_order z g hg
    rw [←localRatAlg_eq] at ho
    change (localRatAlg z g).order=(rootMultiplicity z g.num:ℤ)-rootMultiplicity z g.denom at ho
    rw [rootMultiplicity_eq_zero (show ¬g.num.IsRoot z from hn0),Int.natCast_zero,zero_sub] at ho
    have hh := order_of_jetOrder (hreg z) ((map_ne_zero_iff _ (localRatAlg_injective z)).mpr hg)
    omega
  have hi := infRatAlg_order g hg
  unfold infinityOrder RatFunc.intDegree at hi
  have hh := order_of_jetOrder hginf ((map_ne_zero_iff _ infRatAlg_injective).mpr hg)
  omega

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_simpleTerm_local
#print axioms Conjectures.Erdos.P931.strictDisk_simpleSum_local
#print axioms Conjectures.Erdos.P931.strictDisk_simpleTerm_inf_regular
#print axioms Conjectures.Erdos.P931.strictDisk_simpleTerm_inf_coeff
#print axioms Conjectures.Erdos.P931.strictDisk_simpleSum_inf_coeff
#print axioms Conjectures.Erdos.P931.strictDisk_actual_partialFractions
