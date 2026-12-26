module
public import Conjectures.Erdos.P931.SeriesExclusiveOrders

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
open Polynomial
variable {K : Type*} [Field K]

theorem polyLead (a : K) (p : K[X]) (hp : p ≠ 0) :
    jetOrder (rootMultiplicity a p) (localPolyAlg a p) ∧
    (localPolyAlg a p).coeff (rootMultiplicity a p) ≠ 0 := by
  have nz : localPolyAlg a p ≠ 0 :=
    (map_ne_zero_iff _ (localPolyAlg_injective a)).mpr hp
  have e : (localPolyAlg a p).order = rootMultiplicity a p := by
    rw [localPolyAlg_apply,polyAsLaurent_order ((comp_X_add_C_ne_zero_iff (t := a)).mpr hp),
      ← rootMultiplicity_eq_natTrailingDegree]
  rw [← e]
  exact ⟨jetOrder_of_order le_rfl,fun h => nz (HahnSeries.coeff_order_eq_zero.mp h)⟩

variable (F : InfinityPoleMap K) [DecidableEq K]

def mult (S : Finset K) (a : K) : ℕ :=
  ∑ i ∈ S, rootMultiplicity a (F.fiberPoly i)

def pole (a : K) := rootMultiplicity a F.map.denom

theorem polePos (a : K) : 0 < pole F a ↔ a ∈ F.poles := by
  rw [pole,rootMultiplicity_pos F.map.denom_ne_zero,InfinityPoleMap.poles,
    Multiset.mem_toFinset,mem_roots F.map.denom_ne_zero]
theorem poleOrder (a : K) (ha : a ∈ F.poles) :
    finiteOrder F.map a = -(pole F a : ℤ) := by
  have e := (rootMultiplicity_pos F.map.denom_ne_zero).mp ((polePos F a).mpr ha)
  have h : rootMultiplicity a F.map.num = 0 := by
    by_contra! hn
    have nz : F.map.num ≠ 0 := by
      intro z
      have t := F.degree_lt
      rw [z,natDegree_zero] at t
      omega
    exact F.not_both_eval_zero a ((rootMultiplicity_pos nz).mp (Nat.pos_of_ne_zero hn)) e
  simp [finiteOrder,h,pole]

theorem fiberLead (a i : K) (ha : a ∉ F.poles) :
    let X := localRatAlg a F.map - seriesConstant i
    jetOrder (rootMultiplicity a (F.fiberPoly i)) X ∧
      X.coeff (rootMultiplicity a (F.fiberPoly i)) ≠ 0 := by
  have e : rootMultiplicity a F.map.denom = 0 :=
    Nat.eq_zero_of_not_pos (fun h => ha ((polePos F a).mp h))
  obtain ⟨x,y⟩ := polyLead a _ (F.fiberPoly_ne_zero i)
  have h := polyLead a _ F.map.denom_ne_zero
  rw [e,Nat.cast_zero] at h
  have t := coeff_div_at_bound x h.1 y h.2
  rw [sub_zero] at t
  have q : localPolyAlg a (C i) = seriesConstant i := by
    rw [← Polynomial.algebraMap_eq,AlgHom.commutes,LaurentSeries.algebraMap_apply]
    rfl
  have r : localRatAlg a F.map - seriesConstant i =
      localPolyAlg a (F.fiberPoly i) / localPolyAlg a F.map.denom := by
    rw [localRatAlg_apply,InfinityPoleMap.fiberPoly,map_sub,map_mul,q,sub_div,
      mul_div_cancel_right₀ _ (HahnSeries.ne_zero_of_coeff_ne_zero h.2)]
  dsimp only
  rw [r]
  exact ⟨t.1,t.2.trans_ne (div_ne_zero y h.2)⟩

theorem multAt (S : Finset K) (a i : K) (hi : i ∈ S) (ha : a ∈ F.fiberSet i) :
    mult F S a = rootMultiplicity a (F.fiberPoly i) := by
  apply Finset.sum_eq_single_of_mem i hi
  intro j _ hji
  by_contra! e
  have hj : a ∈ F.fiberSet j := Multiset.mem_toFinset.mpr
    ((mem_roots (F.fiberPoly_ne_zero j)).mpr
      ((rootMultiplicity_pos (F.fiberPoly_ne_zero j)).mp (Nat.pos_of_ne_zero e)))
  exact Finset.disjoint_left.mp (F.fiberSet_disjoint hji) hj ha

theorem multOff (S : Finset K) (a : K) (ha : a ∉ F.marks S) :
    mult F S a = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  by_contra! e
  exact ha (Finset.mem_biUnion.mpr ⟨i,hi,Multiset.mem_toFinset.mpr
    ((mem_roots (F.fiberPoly_ne_zero i)).mpr
      ((rootMultiplicity_pos (F.fiberPoly_ne_zero i)).mp (Nat.pos_of_ne_zero e)))⟩)

theorem multTotal [IsAlgClosed K] (S T : Finset K) (h : F.marks S ⊆ T) :
    ∑ a ∈ T, mult F S a = S.card * F.M := by
  unfold mult
  rw [Finset.sum_comm]
  calc
    _ = ∑ _i ∈ S, F.M := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [rootMultiplicity_sum _ T (fun a ha => h (Finset.mem_biUnion.mpr
        ⟨i,hi,Multiset.mem_toFinset.mpr ha⟩)),F.fiberPoly_degree]
    _ = _ := by simp

theorem poleTotal [IsAlgClosed K] (T : Finset K) (h : F.poles ⊆ T) :
    ∑ a ∈ T, pole F a = F.Q :=
  rootMultiplicity_sum _ _ (fun _ ha => h (Multiset.mem_toFinset.mpr ha))

omit [DecidableEq K] in
theorem mapNe : F.map ≠ 0 := by
  intro h
  have e := F.degree_lt
  simp [h] at e

omit [DecidableEq K] in
theorem mapInfinity : infinityOrder F.map = -((F.M:ℤ)-F.Q) := rfl

omit [DecidableEq K] in
theorem mapPositive : 0 < (F.M:ℤ)-F.Q := by
  have h := F.degree_lt
  unfold InfinityPoleMap.M InfinityPoleMap.Q
  omega

theorem regularMap (a : K) (ha : a ∉ F.poles) : jetOrder 0 (localRatAlg a F.map) := by
  have h := (fiberLead F a 0 ha).1
  simp only [seriesConstant,map_zero,sub_zero] at h
  exact Exclusive.lower h (by positivity)

theorem markValue (S : Finset K) (a : K) (ha : a ∉ F.poles) :
    a ∈ F.marks S ↔ (localRatAlg a F.map).coeff 0 ∈ S := by
  constructor
  · intro h
    obtain ⟨i,hi,hf⟩ := Finset.mem_biUnion.mp h
    have p := (rootMultiplicity_pos (F.fiberPoly_ne_zero i)).mpr
      ((mem_roots (F.fiberPoly_ne_zero i)).mp (Multiset.mem_toFinset.mp hf))
    have e := (fiberLead F a i ha).1 0 (by exact_mod_cast p)
    rw [HahnSeries.coeff_sub,seriesConstant_coeff,sub_eq_zero] at e
    rwa [e]
  intro h
  let i := (localRatAlg a F.map).coeff 0
  have p : 0 < rootMultiplicity a (F.fiberPoly i) := by
    by_contra! e
    have v := (fiberLead F a i ha).2
    rw [show rootMultiplicity a (F.fiberPoly i) = 0 by omega,Nat.cast_zero,
      HahnSeries.coeff_sub,seriesConstant_coeff,sub_self] at v
    exact v rfl
  exact Finset.mem_biUnion.mpr ⟨i,h,Multiset.mem_toFinset.mpr
    ((mem_roots (F.fiberPoly_ne_zero i)).mpr ((rootMultiplicity_pos
      (F.fiberPoly_ne_zero i)).mp p))⟩

#print axioms markValue
#print axioms regularMap
#print axioms multTotal
#print axioms poleTotal
#print axioms multAt
#print axioms multOff
#print axioms poleOrder
#print axioms fiberLead
end Conjectures.Erdos.P931.FourThree
