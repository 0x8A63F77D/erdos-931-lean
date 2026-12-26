module
public import Conjectures.Erdos.P931.StrictLateThreeTrace

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial GeneralFirstOrder
open scoped BigOperators

abbrev StrictLateThreeIndex := StrictShiftIndex 6 1

def strictLateThreeNumerator (k M D : ℕ) (i : StrictLateThreeIndex) : ℤ :=
  (5*(k:ℤ)-6)*M-6*D-(i.1.val:ℤ)*(((k:ℤ)-1)*M-2*D)

def strictLateThreeCap (k M D : ℕ) (i : StrictLateThreeIndex) : ℕ :=
  Int.toNat ((strictLateThreeNumerator k M D i-1)/(M:ℤ)+1)

theorem strictLateThreeCap_iff (k M D : ℕ) (hM : 0<M) (i : StrictLateThreeIndex) (u : ℕ) :
    u<strictLateThreeCap k M D i ↔ (u:ℤ)*M<strictLateThreeNumerator k M D i := by
  unfold strictLateThreeCap
  rw [Int.lt_toNat,Int.lt_add_one_iff,Int.le_ediv_iff_mul_le (by exact_mod_cast hM)]
  constructor <;> omega

theorem strictLateThreeNumerator_sum (k M D : ℕ) :
    (∑ i : StrictLateThreeIndex,strictLateThreeNumerator k M D i)= (14*(k:ℤ)-21)*M := by
  rw [Fintype.sum_prod_type]
  simp [strictLateThreeNumerator,Fin.sum_univ_succ]
  ring

theorem strictLateThreeCap_sum (k M D : ℕ) (hM : 0<M) (hk : 22≤k) :
    13*k<∑ i : StrictLateThreeIndex,strictLateThreeCap k M D i := by
  have hc (i : StrictLateThreeIndex) : strictLateThreeNumerator k M D i≤
      (strictLateThreeCap k M D i:ℤ)*M := by
    apply le_of_not_gt
    intro hh
    exact (lt_irrefl _) ((strictLateThreeCap_iff k M D hM i _).mpr hh)
  have hs := Finset.sum_le_sum (fun i (_ : i∈Finset.univ)=>hc i)
  rw [strictLateThreeNumerator_sum,← Finset.sum_mul] at hs
  have hm : 0<(M:ℤ) := by exact_mod_cast hM
  have hh : (13*(k:ℤ)+1)*M≤(∑ i : StrictLateThreeIndex,(strictLateThreeCap k M D i:ℤ))*M := by
    have he : 13*(k:ℤ)+1≤14*(k:ℤ)-21 := by omega
    exact (mul_le_mul_of_nonneg_right he hm.le).trans hs
  have ht := le_of_mul_le_mul_right hh hm
  exact_mod_cast ht

variable {K : Type*} [Field K]

def strictLateThreeJet (x z : K) (r t : ℕ) : (StrictLateThreeIndex→K[X])→ₗ[K] K where
  toFun p := ∑ i,(Polynomial.taylor x (p i)).coeff r * bin i.1.val t z
  map_add' p q := by
    simp only [Pi.add_apply,map_add,coeff_add,add_mul,Finset.sum_add_distrib]
  map_smul' a p := by
    simp only [Pi.smul_apply,map_smul,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum,mul_assoc]

def strictLateThreeCenter (k : ℕ) (x : K) (b : Fin 2) : K :=
  (strictAPRootPoly k : K[X]).derivative.eval x / (if b=0 then 8 else -4)

abbrev StrictLateThreeGridIndex := Fin 7 ⊕ ((Fin 2×Fin 2) ⊕ Fin 2)

def strictLateThreeGridRow (k : ℕ) (x : K) : StrictLateThreeGridIndex→
    ((StrictLateThreeIndex→K[X])→ₗ[K] K)
  | Sum.inl s => (Polynomial.leval x).comp (LinearMap.proj (s,0))
  | Sum.inr (Sum.inl (b,t)) => strictLateThreeJet x (strictLateThreeCenter k x b) 1 t.val
  | Sum.inr (Sum.inr b) => strictLateThreeJet x (strictLateThreeCenter k x b) 2 0

variable [CharZero K] [DecidableEq K]

def strictLateThreeGridMap (k : ℕ) : (StrictLateThreeIndex→K[X])→ₗ[K]
    ((strictAPLabels (K:=K) k)×StrictLateThreeGridIndex→K) :=
  LinearMap.pi fun a=>strictLateThreeGridRow k a.1.val a.2

def strictLateThreeSpace (k : ℕ) (d : StrictLateThreeIndex→ℕ) :
    Submodule K (StrictLateThreeIndex→K[X]) :=
  strictRows_cap d ⊓ LinearMap.ker (strictLateThreeGridMap k)

theorem strictLateThreeSpace_dimension (k : ℕ) (d : StrictLateThreeIndex→ℕ) :
    (∑ i,d i)≤Module.finrank K (strictLateThreeSpace (K:=K) k d)+13*k := by
  classical
  let U := strictRows_cap (K:=K) d
  let N := strictLateThreeSpace (K:=K) k d
  have hnU : N≤U := inf_le_left
  let L := (strictLateThreeGridMap (K:=K) k).comp U.subtype
  have he : LinearMap.ker L=N.comap U.subtype := by
    ext p
    change strictLateThreeGridMap k p.val=0 ↔ p.val∈N
    exact ⟨fun h=>⟨p.property,h⟩,fun h=>h.2⟩
  let : FiniteDimensional K U := strictRows_cap_finite d
  have hdim := LinearMap.finrank_range_add_finrank_ker L
  rw [he] at hdim
  have hk := (Submodule.comapSubtypeEquivOfLe hnU).finrank_eq
  have hr := Submodule.finrank_le (LinearMap.range L)
  have hT : Module.finrank K ((strictAPLabels (K:=K) k)×StrictLateThreeGridIndex→K)=13*k := by
    simp [Module.finrank_fintype_fun_eq_card,Fintype.card_prod,Fintype.card_sum,strictAPLabels_card]
    omega
  rw [hT] at hr
  have hu := strictRows_cap_dim_ge (K:=K) d
  change (∑ i,d i)≤Module.finrank K N+13*k
  change (∑ i,d i)≤Module.finrank K U at hu
  omega

theorem strictLateThreeSpace_nontrivial (k M D : ℕ) (hM : 0<M) (hk : 22≤k) :
    Nontrivial (strictLateThreeSpace (K:=K) k (strictLateThreeCap k M D)) := by
  by_contra! h
  have hdim := strictLateThreeSpace_dimension (K:=K) k (strictLateThreeCap k M D)
  rw [Module.finrank_zero_of_subsingleton,zero_add] at hdim
  exact (not_le_of_gt (strictLateThreeCap_sum k M D hM hk)) hdim

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictLateThreeCap_sum
#print axioms Conjectures.Erdos.P931.strictLateThreeSpace_dimension
#print axioms Conjectures.Erdos.P931.strictLateThreeSpace_nontrivial
