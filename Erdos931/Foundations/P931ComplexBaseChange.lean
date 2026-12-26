module
public import Erdos931.Foundations.P931InfinityWindow

public section
noncomputable section
namespace P931.UpstreamCurve
open OAI.NumberTheory.Vojta.Unbounded.Four
open Conjectures.Erdos.P931
open Conjectures.Erdos.P931.ProjectiveTransport
open Polynomial
open scoped nonZeroDivisors

@[expose] def complexRat : RatFunc K →+* RatFunc ℂ :=
  RatFunc.mapRingHom (Polynomial.mapRingHom poleEmbedding.toRingHom)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ poleEmbedding.injective))

theorem complexRat_fraction (f : RatFunc K) :
    complexRat f =
      algebraMap ℂ[X] (RatFunc ℂ) (f.num.map poleEmbedding.toRingHom) /
      algebraMap ℂ[X] (RatFunc ℂ) (f.denom.map poleEmbedding.toRingHom) := by
  unfold complexRat
  rw [RatFunc.coe_mapRingHom_eq_coe_map]
  exact RatFunc.map_apply _ _ _

theorem complexRat_reduced (f : RatFunc K) :
    (complexRat f).num = f.num.map poleEmbedding.toRingHom ∧
    (complexRat f).denom = f.denom.map poleEmbedding.toRingHom := by
  have h := complexRat_fraction f
  have hq : f.denom.map poleEmbedding.toRingHom ≠ 0 :=
    Polynomial.map_ne_zero f.denom_ne_zero
  have hmul := (RatFunc.num_mul_eq_mul_denom_iff hq).mpr h
  have hc : IsCoprime (f.num.map poleEmbedding.toRingHom) (f.denom.map poleEmbedding.toRingHom) :=
    (RatFunc.isCoprime_num_denom f).map (Polynomial.mapRingHom poleEmbedding.toRingHom)
  have hdiv : f.denom.map poleEmbedding.toRingHom ∣ (complexRat f).denom := by
    apply hc.symm.dvd_of_dvd_mul_left
    rw [← hmul]
    exact dvd_mul_left _ _
  have hdiv' : (complexRat f).denom ∣ f.denom.map poleEmbedding.toRingHom := by
    rw [h]
    exact RatFunc.denom_div_dvd _ _
  have hden := Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    ((RatFunc.monic_denom f).map _) (RatFunc.monic_denom _) hdiv
    (Polynomial.natDegree_le_of_dvd hdiv' hq)
  rw [← hden] at hmul
  exact ⟨mul_right_cancel₀ (RatFunc.denom_ne_zero (complexRat f)) hmul,hden⟩

theorem complexRat_C (c : K) : complexRat (RatFunc.C c) = RatFunc.C (poleEmbedding c) := by
  rw [complexRat_fraction,RatFunc.num_C,RatFunc.denom_C,Polynomial.map_C,Polynomial.map_one,
    RatFunc.algebraMap_C,map_one,div_one]
  rfl

theorem complexRat_nonconstant (f : RatFunc K) (hf : ∀ c : K, f ≠ RatFunc.C c) :
    ∀ c : ℂ, complexRat f ≠ RatFunc.C c := by
  intro c h
  obtain ⟨hn,hd⟩ := complexRat_reduced f
  rw [h,RatFunc.num_C] at hn
  rw [h,RatFunc.denom_C] at hd
  have hd' : f.denom = 1 := (Polynomial.map_injective _ poleEmbedding.injective) (by simpa using hd.symm)
  have hn' : f.num.natDegree = 0 := by
    rw [← Polynomial.natDegree_map (f:=poleEmbedding.toRingHom),← hn,natDegree_C]
  apply hf (f.num.coeff 0)
  calc
    f = algebraMap K[X] (RatFunc K) f.num / algebraMap K[X] (RatFunc K) f.denom :=
      (RatFunc.num_div_denom f).symm
    _ = RatFunc.C (f.num.coeff 0) := by
      conv_lhs => rw [hd',map_one,div_one,Polynomial.eq_C_of_natDegree_eq_zero hn',RatFunc.algebraMap_C]

@[expose] def complexPoint : Option K ↪ Option ℂ :=
  ⟨Option.map poleEmbedding,by
    intro a b h
    cases a <;> cases b <;> simp_all
    exact poleEmbedding.injective h⟩

theorem complexRat_order (f : RatFunc K) (P : Option K) :
    pOrder (complexPoint P) (complexRat f) = pOrder P f := by
  obtain ⟨hn,hd⟩ := complexRat_reduced f
  cases P with
  | none =>
    change -((complexRat f).num.natDegree-(complexRat f).denom.natDegree : ℤ) =
      -(f.num.natDegree-f.denom.natDegree : ℤ)
    rw [hn,hd,natDegree_map,natDegree_map]
  | some a =>
    change ((complexRat f).num.rootMultiplicity (poleEmbedding a):ℤ) -
      (complexRat f).denom.rootMultiplicity (poleEmbedding a) =
      (f.num.rootMultiplicity a:ℤ) - f.denom.rootMultiplicity a
    rw [hn,hd,eq_rootMultiplicity_map poleEmbedding.injective,eq_rootMultiplicity_map poleEmbedding.injective]
    rfl

theorem complexRat_degree (f : RatFunc K) :
    pDegree (complexRat f) = pDegree f := by
  obtain ⟨hn,hd⟩ := complexRat_reduced f
  rw [pDegree,pDegree,hn,hd,natDegree_map,natDegree_map]

theorem complexRat_polePart (f : RatFunc K) (a : Option K) :
    polePart (complexPoint a) (complexRat f) = polePart a f := by
  simp only [polePart,complexRat_order]

theorem complexRat_outside (f : RatFunc K) (a : ℂ) (ha : a ∉ Set.range poleEmbedding) :
    pOrder (some a) (complexRat f) = 0 := by
  obtain ⟨hn,hd⟩ := complexRat_reduced f
  have hroots (p : K[X]) :
      rootMultiplicity a (p.map poleEmbedding.toRingHom) = 0 := by
    rw [← count_roots, (IsAlgClosed.splits p).roots_map]
    apply Multiset.count_eq_zero_of_notMem
    intro hm
    obtain ⟨b,_,hb⟩ := Multiset.mem_map.mp hm
    exact ha ⟨b,hb⟩
  change ((complexRat f).num.rootMultiplicity a:ℤ) -
    (complexRat f).denom.rootMultiplicity a = 0
  rw [hn,hd,hroots,hroots]
  rfl

theorem complexRat_poles [DecidableEq K] (f : RatFunc K) (hf : f ≠ 0) :
    pPoles (complexRat f) = (pPoles f).map complexPoint := by
  classical
  have hf' := (_root_.map_ne_zero complexRat).mpr hf
  ext a
  constructor
  · intro ha
    have h := (mem_pPoles _ hf' _).mp ha
    cases a with
    | none =>
      apply Finset.mem_map.mpr
      exact ⟨none,(mem_pPoles _ hf _).mpr (by rw [← complexRat_order]; exact h),rfl⟩
    | some a =>
      by_cases hr : a ∈ Set.range poleEmbedding
      · obtain ⟨b,rfl⟩ := hr
        apply Finset.mem_map.mpr
        exact ⟨some b,(mem_pPoles _ hf _).mpr (by rw [← complexRat_order]; exact h),rfl⟩
      · rw [complexRat_outside f a hr] at h
        omega
  · intro ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
    rw [mem_pPoles _ hf',complexRat_order]
    exact (mem_pPoles _ hf _).mp hb

theorem complexRat_zeros [DecidableEq K] (f : RatFunc K) (hf : f ≠ 0) :
    pZeros (complexRat f) = (pZeros f).map complexPoint := by
  classical
  have hf' := (_root_.map_ne_zero complexRat).mpr hf
  ext a
  constructor
  · intro ha
    have h := (mem_pZeros _ hf' _).mp ha
    cases a with
    | none =>
      exact Finset.mem_map.mpr ⟨none,(mem_pZeros _ hf _).mpr (by rw [← complexRat_order]; exact h),rfl⟩
    | some a =>
      by_cases hr : a ∈ Set.range poleEmbedding
      · obtain ⟨b,rfl⟩ := hr
        exact Finset.mem_map.mpr ⟨some b,(mem_pZeros _ hf _).mpr (by rw [← complexRat_order]; exact h),rfl⟩
      · rw [complexRat_outside f a hr] at h
        omega
  · intro ha
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
    rw [mem_pZeros _ hf',complexRat_order]
    exact (mem_pZeros _ hf _).mp hb

theorem complexRat_marks [DecidableEq K] (f : RatFunc K)
    (hf : ∀ c : K, f ≠ RatFunc.C c) (S : Finset K) :
    pMarks (complexRat f) (S.map ⟨poleEmbedding,poleEmbedding.injective⟩) =
      (pMarks f S).map complexPoint := by
  classical
  ext a
  simp only [pMarks,Finset.mem_biUnion,Finset.mem_map]
  constructor
  · rintro ⟨c,⟨b,hb,rfl⟩,ha⟩
    change a ∈ pZeros (complexRat f-RatFunc.C (poleEmbedding b)) at ha
    rw [← complexRat_C,← map_sub,complexRat_zeros _ (sub_ne_zero.mpr (hf b))] at ha
    obtain ⟨P,hP,rfl⟩ := Finset.mem_map.mp ha
    exact ⟨P,⟨b,hb,hP⟩,rfl⟩
  · rintro ⟨P,⟨b,hb,hP⟩,rfl⟩
    refine ⟨poleEmbedding b,⟨b,hb,rfl⟩,?_⟩
    change complexPoint P ∈ pZeros (complexRat f-RatFunc.C (poleEmbedding b))
    rw [← complexRat_C,← map_sub,complexRat_zeros _ (sub_ne_zero.mpr (hf b))]
    exact Finset.mem_map.mpr ⟨P,hP,rfl⟩

theorem complexRat_rational_coefficients (f : RatFunc K) (p q : ℚ[X])
    (hp : p.map (algebraMap ℚ K) = f.num) (hq : q.map (algebraMap ℚ K) = f.denom) :
    (complexRat f).num = p.map (algebraMap ℚ ℂ) ∧
      (complexRat f).denom = q.map (algebraMap ℚ ℂ) := by
  obtain ⟨hn,hd⟩ := complexRat_reduced f
  have h : poleEmbedding.toRingHom.comp (algebraMap ℚ K) = algebraMap ℚ ℂ := by
    ext x
    exact poleEmbedding.commutes x
  rw [hn,hd,← hp,← hq,Polynomial.map_map,Polynomial.map_map,h]
  exact ⟨rfl,rfl⟩

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.complexRat_reduced
#print axioms P931.UpstreamCurve.complexRat_nonconstant
#print axioms P931.UpstreamCurve.complexRat_order
#print axioms P931.UpstreamCurve.complexRat_degree
#print axioms P931.UpstreamCurve.complexRat_polePart
#print axioms P931.UpstreamCurve.complexRat_poles
#print axioms P931.UpstreamCurve.complexRat_marks
#print axioms P931.UpstreamCurve.complexRat_rational_coefficients
