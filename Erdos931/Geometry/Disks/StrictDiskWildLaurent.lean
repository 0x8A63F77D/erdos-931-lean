module
public import Erdos931.Geometry.Disks.StrictDiskBoundaryCounts
public import Erdos931.Geometry.Projective.SeriesPoleLeading
public import Erdos931.Foundations.SeriesMarkedResidue

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped LaurentSeries BigOperators
noncomputable section
variable {K : Type*} [Field K]

private theorem strictDisk_jetOrder_mono {m n : ℤ} {f : LS K} (h : m≤n) (hf : jetOrder n f) :
    jetOrder m f := fun j hj=>hf j (hj.trans_le h)

private theorem strictDisk_jetOrder_add {n : ℤ} {f g : LS K} (hf : jetOrder n f)
    (hg : jetOrder n g) : jetOrder n (f+g) := by
  intro j hj
  simp [HahnSeries.coeff_add',hf j hj,hg j hj]

/-- Division coefficient at a certified order, including a vanishing
numerator coefficient. Essential when multiplicities are wild. -/
theorem strictDisk_coeff_div {f g : LS K} {m n : ℤ}
    (hf : jetOrder m f) (hg : jetOrder n g) (hgc : g.coeff n≠0) :
    jetOrder (m-n) (f/g) ∧ (f/g).coeff (m-n)=f.coeff m / g.coeff n := by
  by_cases hfc : f.coeff m=0
  · by_cases h0 : f=0
    · rw [h0,zero_div]
      exact ⟨jetOrder_zero _,by simp⟩
    · have hg0 := HahnSeries.ne_zero_of_coeff_ne_zero hgc
      have hf' := order_of_jetOrder (jetOrder_succ hf hfc) h0
      have hg' := exactOrder_of_coeff hg hgc
      have horder := order_div_exact h0 hg0
      rw [hg'] at horder
      have hh : m-n<(f/g).order := by omega
      exact ⟨jetOrder_of_order hh.le,by rw [HahnSeries.coeff_eq_zero_of_lt_order hh,hfc,zero_div]⟩
  · exact coeff_div_at_bound hf hg hfc hgc

/-- Logarithmic derivative residue equals the integer order in the
field, including characteristic p where it can be zero. -/
theorem strictDisk_logDerivative_root {f : LS K} {n : ℤ}
    (hf : jetOrder n f) (hc : f.coeff n≠0) :
    jetOrder (-1) (LaurentSeries.derivative K f/f) ∧
      (LaurentSeries.derivative K f/f).coeff (-1)=(n:K) := by
  have h := strictDisk_coeff_div (jetOrder_derivative hf) hf hc
  rw [show n-1-n=(-1:ℤ) by omega,coeff_derivative_laurent,
    show n-1+1=n by omega,mul_div_cancel_right₀ _ hc] at h
  exact h

theorem strictDisk_markedLogForm_residue [DecidableEq K]
    (S : Finset K) (F : RatFunc K) (a c : K) (hc : c ∈ S)
    (hne : F - algebraMap K (RatFunc K) c ≠ 0)
    (hm : 0 < finiteOrder (F - algebraMap K (RatFunc K) c) a) :
    jetOrder (-1) (ratLocalSeries a (markedLogForm S F)) ∧
      (ratLocalSeries a (markedLogForm S F)).coeff (-1) =
        (finiteOrder (F - algebraMap K (RatFunc K) c) a : K) /
          ∏ d ∈ S.erase c, (c - d) := by
  let n := finiteOrder (F - algebraMap K (RatFunc K) c) a
  let U := localRatAlg a (F - algebraMap K (RatFunc K) c)
  let other (d : K) := localRatAlg a (F - algebraMap K (RatFunc K) d)
  let V := ∏ d ∈ S.erase c, other d
  have hn : 0 < n := hm
  have hU0 : U ≠ 0 := by
    intro h
    apply hne
    apply localRatAlg_injective a
    rw [map_zero]
    exact h
  have hUord : U.order = n := by
    change (localRatAlg a (F - algebraMap K (RatFunc K) c)).order = n
    rw [localRatAlg_eq]
    exact ratLocalSeries_order a _ hne
  have hU : jetOrder n U := jetOrder_of_order hUord.ge
  have hUn : U.coeff n ≠ 0 := by
    rw [← hUord]
    exact (HahnSeries.coeff_order_eq_zero.not).2 hU0
  have hUzero : U.coeff 0 = 0 := hU _ hn
  have hUregular : jetOrder 0 U := strictDisk_jetOrder_mono hn.le hU
  have hother (d : K) : other d = U + seriesConstant (c - d) := by
    have he : F - algebraMap K (RatFunc K) d =
        (F - algebraMap K (RatFunc K) c) + algebraMap K (RatFunc K) (c - d) := by
      rw [map_sub]
      ring
    change localRatAlg a (F - algebraMap K (RatFunc K) d) = U + seriesConstant (c - d)
    rw [he, map_add, localRatAlg_constant]
  have hotherRegular (d : K) : jetOrder 0 (other d) := by
    rw [hother]
    exact strictDisk_jetOrder_add hUregular (seriesConstant_order _)
  have hotherCoeff (d : K) : (other d).coeff 0 = c - d := by
    rw [hother]
    simp only [HahnSeries.coeff_add', Pi.add_apply, hUzero, seriesConstant_coeff, zero_add]
  have hprod := jetOrder_prod_zero (S.erase c) other (fun d _ => hotherRegular d)
  have hVregular : jetOrder 0 V := hprod.1
  have hVcoeff : V.coeff 0 = ∏ d ∈ S.erase c, (c - d) := by
    change (∏ d ∈ S.erase c, other d).coeff 0 = _
    rw [hprod.2]
    apply Finset.prod_congr rfl
    intro d _
    exact hotherCoeff d
  have hVnonzero : V.coeff 0 ≠ 0 := by
    rw [hVcoeff]
    apply Finset.prod_ne_zero_iff.mpr
    intro d hd
    exact sub_ne_zero.mpr (Finset.mem_erase.mp hd).1.symm
  have hlog := strictDisk_logDerivative_root hU hUn
  have hres := strictDisk_coeff_div hlog.1 hVregular hVnonzero
  rw [sub_zero, hlog.2, hVcoeff] at hres
  have hdU : LaurentSeries.derivative K U = LaurentSeries.derivative K (localRatAlg a F) := by
    change LaurentSeries.derivative K (localRatAlg a (F - algebraMap K (RatFunc K) c)) = _
    rw [map_sub, localRatAlg_constant, map_sub, laurent_derivative_constant, sub_zero]
  have hform : localRatAlg a (markedLogForm S F) =
      (LaurentSeries.derivative K U / U) / V := by
    rw [markedLogForm, map_div₀ (localRatAlg a), localRatDerivative_commutes, map_prod (localRatAlg a),
      ← Finset.mul_prod_erase S (fun d => localRatAlg a (F - algebraMap K (RatFunc K) d)) hc,
      ← hdU]
    change LaurentSeries.derivative K U / (U * V) = _
    rw [div_mul_eq_div_div]
  rw [← localRatAlg_eq, hform]
  exact hres

theorem strictDisk_markedLogForm_residue_of_fiber [DecidableEq K]
    (S : Finset K) (F : InfinityPoleMap K) (a c : K) (hc : c ∈ S)
    (ha : a ∈ F.fiberSet c) :
    jetOrder (-1) (ratLocalSeries a (markedLogForm S F.map)) ∧
      (ratLocalSeries a (markedLogForm S F.map)).coeff (-1) =
        (rootMultiplicity a (F.fiberPoly c) : K) / ∏ d ∈ S.erase c, (c - d) := by
  have hb := fiber_finiteOrder F a c ha
  have hm : 0 < rootMultiplicity a (F.fiberPoly c) :=
    (rootMultiplicity_pos (F.fiberPoly_ne_zero c)).mpr
      ((mem_roots (F.fiberPoly_ne_zero c)).mp (Multiset.mem_toFinset.mp ha))
  have hn : 0 < finiteOrder (F.map - algebraMap K (RatFunc K) c) a := by
    rw [hb.2]
    exact_mod_cast hm
  have h := strictDisk_markedLogForm_residue S F.map a c hc hb.1 hn
  rw [hb.2, Int.cast_natCast] at h
  exact h

/-- Wild leading derivative index in any characteristic (can be
negative in the x=1/u coordinate). -/
def strictDiskPoleLeadIndex (g : LS K) : ℤ :=
  -((LaurentSeries.derivative K g).order+1)

theorem strictDisk_wildLeading (g : LS K) (hg : g≠0)
    (hd : LaurentSeries.derivative K g≠0) (d : ℤ) (hord : g.order= -d) :
    strictDiskPoleLeadIndex g≤d ∧ (strictDiskPoleLeadIndex g:K)≠0 ∧
      ((d:K)≠0→strictDiskPoleLeadIndex g=d) := by
  have hder := order_of_jetOrder (jetOrder_derivative (jetOrder_of_order hord.ge)) hd
  have hcoeff := HahnSeries.coeff_order_eq_zero.not.mpr hd
  rw [coeff_derivative_laurent] at hcoeff
  have hn : (((LaurentSeries.derivative K g).order+1:ℤ):K)≠0 :=
    (mul_ne_zero_iff.mp hcoeff).1
  refine ⟨by unfold strictDiskPoleLeadIndex; omega,?_,?_⟩
  · unfold strictDiskPoleLeadIndex
    rw [Int.cast_neg,neg_ne_zero]
    exact hn
  · intro hdn
    have hc : (LaurentSeries.derivative K g).coeff (-d-1)≠0 := by
      rw [coeff_derivative_laurent,show -d-1+1= -d by omega,Int.cast_neg,←hord]
      exact mul_ne_zero (neg_ne_zero.mpr hdn) (HahnSeries.coeff_order_eq_zero.not.mpr hg)
    have he := exactOrder_of_coeff (jetOrder_derivative (jetOrder_of_order hord.ge)) hc
    unfold strictDiskPoleLeadIndex
    omega

theorem strictDisk_actual_wildLeading (F : InfinityPoleMap K) (hW : F.W≠0) :
    let e := strictDiskPoleLeadIndex (infRatAlg F.map)
    e≤(F.M:ℤ)-F.Q ∧ (e:K)≠0 ∧
      ((((F.M:ℤ)-F.Q):K)≠0→e=(F.M:ℤ)-F.Q) := by
  dsimp only
  have hF : F.map≠0 := by
    intro hz
    have hd := F.degree_lt
    rw [hz,RatFunc.num_zero,natDegree_zero] at hd
    omega
  have hder : rationalDerivative F.map≠0 :=
    div_ne_zero (RatFunc.algebraMap_ne_zero hW)
      (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 F.map.denom_ne_zero))
  have hd : LaurentSeries.derivative K (infRatAlg F.map)≠0 := by
    rw [infRatDerivative_commutes]
    exact mul_ne_zero inverseJacobian_ne_zero ((map_ne_zero_iff _ infRatAlg_injective).mpr hder)
  have ho := infRatAlg_order F.map hF
  change (infRatAlg F.map).order= -((F.M:ℤ)-F.Q) at ho
  simpa only [Int.cast_sub,Int.cast_natCast] using strictDisk_wildLeading _
    ((map_ne_zero_iff _ infRatAlg_injective).mpr hF) hd _ ho

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_coeff_div
#print axioms Conjectures.Erdos.P931.strictDisk_logDerivative_root
#print axioms Conjectures.Erdos.P931.strictDisk_markedLogForm_residue
#print axioms Conjectures.Erdos.P931.strictDisk_markedLogForm_residue_of_fiber
#print axioms Conjectures.Erdos.P931.strictDisk_wildLeading
#print axioms Conjectures.Erdos.P931.strictDisk_actual_wildLeading
