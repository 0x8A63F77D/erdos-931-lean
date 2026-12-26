module
public import Conjectures.Erdos.P931.UpperEndpointEqualSmallScalar

/-! The signed small-equal charge is supported on actual disjoint
fibres, not arbitrary multiplicity tables. Both exceptional values
W=+1 and W=-1 are counted using the actual Euler rational map. -/
@[expose] public section
namespace Conjectures.Erdos.P931.UpperEndpoint
open Polynomial FiberNewtonTrace LowerEndpoint
open scoped BigOperators
noncomputable section

def smallLate (G : RatFunc ℂ) (n j : ℕ) (a : ℂ) : ℝ :=
  if a∈markedFibre G j then
    (markedMultiplicity G j a:ℝ)*(endpointGroup n j+1)
  else 0

def smallOne (F : RatFunc ℂ) (n : ℕ) (c a : ℂ) : ℝ :=
  if ((endpointNormalizedW n (n+1) c F a)^2).re=1 then 1 else 0

def smallCharge (F G : RatFunc ℂ) (n : ℕ) (c a : ℂ) : ℝ :=
  (∑ j∈Finset.range (n+1),smallLate G n j a)+2*smallOne F n c a

theorem smallLate_nonneg (G : RatFunc ℂ) (n j : ℕ) (a : ℂ) :
    0≤smallLate G n j a := by
  unfold smallLate
  split_ifs <;> positivity

theorem smallLate_capacity
    (G : RatFunc ℂ) (n j : ℕ) (hj : j≤n) (U : Finset ℂ)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hG : G.denom.natDegree<G.num.natDegree) :
    (∑ a∈U,smallLate G n j a)≤
      (G.num.natDegree:ℝ)*(endpointGroup n j+1) := by
  let z : ℝ := (endpointGroup n j+1)/(Nat.choose n j:ℝ)
  have hC : 0<(Nat.choose n j:ℝ) := by exact_mod_cast Nat.choose_pos hj
  have hz : 0≤z := by unfold z; positivity
  have hx : ∀ a, smallLate G n j a=z*lateCharge G n j a := by
    intro a
    unfold smallLate lateCharge z
    split_ifs <;> field_simp [hC.ne']; ring
  simp only [hx,← Finset.mul_sum]
  calc
    _≤z*((G.num.natDegree:ℝ)*(Nat.choose n j:ℝ)) :=
      mul_le_mul_of_nonneg_left (lateCharge_capacity G n j U hGroots hG) hz
    _=_ := by unfold z; field_simp [hC.ne']

theorem signed_real_square_one (n i j e : ℕ) (w : ℂ)
    (h : w=(-1:ℂ)^(n-j+n-i)*(Nat.choose n i:ℂ)/((e:ℂ)*(Nat.choose n j:ℂ)))
    (hs : (w^2).re=1) : w=1 ∨ w=-1 := by
  let v : ℝ := (-1:ℝ)^(n-j+n-i)*(Nat.choose n i:ℝ)/((e:ℝ)*(Nat.choose n j:ℝ))
  have hv : w=(v:ℂ) := by
    simpa only [v,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,
      Complex.ofReal_natCast,Complex.ofReal_neg,Complex.ofReal_one] using h
  rw [hv,← Complex.ofReal_pow,Complex.ofReal_re] at hs
  have hf : (v-1)*(v+1)=0 := by nlinarith only [hs]
  rcases mul_eq_zero.mp hf with h1|h2
  · left
    have v1 : v=1 := by linarith only [h1]
    simp [hv,v1]
  · right
    have v2 : v=-1 := by linarith only [h2]
    simp [hv,v2]

theorem smallCharge_capacity
    (F G : RatFunc ℂ) (n : ℕ) (hn : n=3 ∨ n=5) (c : ℂ) (hc : c≠0)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hEarly : ∀ i≤n,∀ a∈markedFibre F i,a≠0 ∧ markedMultiplicity F i a=1 ∧
      ∃ j≤n,a∈markedFibre G j)
    (hW : ∀ i≤n,∀ j≤n,∀ a∈markedFibre F i,a∈markedFibre G j →
      0<markedMultiplicity G j a ∧
      endpointNormalizedW n (n+1) c F a =
        (-1:ℂ)^(n-j+n-i)*(Nat.choose n i:ℂ)/
          ((markedMultiplicity G j a:ℂ)*(Nat.choose n j:ℂ)) ∧
      ((endpointNormalizedW n (n+1) c F a)^2).re =
        (Nat.choose n i:ℝ)^2/
          ((markedMultiplicity G j a:ℝ)^2*(Nat.choose n j:ℝ)^2)) :
    (∑ i∈Finset.range (n+1),∑ a∈markedFibre F i,smallCharge F G n c a)≤
      (if n=3 then 6 else 12)*(G.num.natDegree:ℝ)+4*(F.num.natDegree:ℝ) := by
  classical
  let U := (Finset.range (n+1)).biUnion (markedFibre F)
  let w (a : ℂ) := endpointNormalizedW n (n+1) c F a
  have hdisj := markedFibre_disjoint F n hFroots hF (fun i hi a ha=>(hEarly i hi a ha).1)
  have hlate : (∑ a∈U,∑ j∈Finset.range (n+1),smallLate G n j a)≤
      (if n=3 then 6 else 12)*(G.num.natDegree:ℝ) := by
    calc
      _=∑ j∈Finset.range (n+1),∑ a∈U,smallLate G n j a := Finset.sum_comm
      _≤∑ j∈Finset.range (n+1),(G.num.natDegree:ℝ)*(endpointGroup n j+1) :=
        Finset.sum_le_sum (fun j hj=>smallLate_capacity G n j
          (by have := Finset.mem_range.mp hj; omega) U hGroots hG)
      _=_ := by
        rw [← Finset.mul_sum]
        rcases hn with rfl|rfl <;>
          norm_num [Finset.sum_range_succ,endpointGroup] <;> ring
  have hne : ∀ a∈U,a≠0 := by
    intro a ha
    obtain ⟨i,hi,hia⟩ := Finset.mem_biUnion.mp ha
    exact (hEarly i (by have := Finset.mem_range.mp hi; omega) a hia).1
  let E := U.filter (fun a=>(w a^2).re=1)
  let Ep := U.filter (fun a=>w a=1)
  let En := U.filter (fun a=>w a=-1)
  have hcount (v : ℂ) : (U.filter (fun a=>w a=v)).card≤F.num.natDegree := by
    apply upperW_value_count F n n c v hc hF
    · intro a ha
      exact pow_ne_zero _ (hne a (Finset.mem_filter.mp ha).1)
    · intro a ha
      exact (Finset.mem_filter.mp ha).2
  have hsubset : E⊆Ep∪En := by
    intro a ha
    obtain ⟨hu,hs⟩ := Finset.mem_filter.mp ha
    obtain ⟨i,hi,hia⟩ := Finset.mem_biUnion.mp hu
    have hi' : i≤n := by have := Finset.mem_range.mp hi; omega
    obtain ⟨_,_,j,hj,hja⟩ := hEarly i hi' a hia
    obtain ⟨_,hw,_⟩ := hW i hi' j hj a hia hja
    have hs' : (w a^2).re=1 := hs
    have hw' := signed_real_square_one n i j (markedMultiplicity G j a) (w a) hw hs'
    exact Finset.mem_union.mpr (hw'.elim
      (fun hv=>Or.inl (Finset.mem_filter.mpr ⟨hu,hv⟩))
      (fun hv=>Or.inr (Finset.mem_filter.mpr ⟨hu,hv⟩)))
  have hE : E.card≤2*F.num.natDegree := by
    have h₁ := Finset.card_le_card hsubset
    have h₂ := Finset.card_union_le Ep En
    have hp : Ep.card≤F.num.natDegree := hcount 1
    have hm : En.card≤F.num.natDegree := hcount (-1)
    omega
  have hone : (∑ a∈U,smallOne F n c a)≤2*(F.num.natDegree:ℝ) := by
    unfold smallOne
    rw [← Finset.sum_filter]
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one,E,w] using
      (by exact_mod_cast hE : (E.card:ℝ)≤2*(F.num.natDegree:ℝ))
  calc
    _=∑ a∈U,smallCharge F G n c a := (Finset.sum_biUnion hdisj).symm
    _=(∑ a∈U,∑ j∈Finset.range (n+1),smallLate G n j a)+
        2*(∑ a∈U,smallOne F n c a) := by
      simp only [smallCharge,Finset.sum_add_distrib,Finset.mul_sum]
    _≤_ := by linarith only [hlate,hone]

/-- One actual point obeys the finite exact row bound, with the
correction coefficient determined by its early group. -/
theorem smallPoint_actual
    (F G : RatFunc ℂ) (n : ℕ) (hn : n=3 ∨ n=5) (c a : ℂ)
    (i j : ℕ) (hi : i≤n) (hj : j≤n) (hja : a∈markedFibre G j)
    (he : 0<markedMultiplicity G j a)
    (hsq : ((endpointNormalizedW n (n+1) c F a)^2).re=
      (Nat.choose n i:ℝ)^2/
        ((markedMultiplicity G j a:ℝ)^2*(Nat.choose n j:ℝ)^2)) :
    smallRow n (endpointGroup n i)≤smallCharge F G n c a+
      smallCorrection n (endpointGroup n i)*((endpointNormalizedW n (n+1) c F a)^2).re := by
  let u := endpointGroup n i
  let v := endpointGroup n j
  let e := markedMultiplicity G j a
  have hw : ((endpointNormalizedW n (n+1) c F a)^2).re=smallSq n u v e := by
    rw [hsq]
    simp only [smallSq,u,v,e,smallGroup_choose n i hn hi,smallGroup_choose n j hn hj]
  have hpoint := smallLocal_bound n u v e hn (endpointGroup_le n i hi) (endpointGroup_le n j hj) he
  have hlate : smallLate G n j a≤∑ j∈Finset.range (n+1),smallLate G n j a :=
    Finset.single_le_sum (fun k _=>smallLate_nonneg G n k a) (Finset.mem_range.mpr (by omega))
  simp only [smallLate,ite_eq_left hja] at hlate
  unfold smallJ at hpoint
  rw [← hw] at hpoint
  simp only [u,v,e] at hpoint
  unfold smallCharge smallOne smallLate
  linarith only [hpoint,hlate]

end
end Conjectures.Erdos.P931.UpperEndpoint
#print axioms Conjectures.Erdos.P931.UpperEndpoint.smallLate_capacity
#print axioms Conjectures.Erdos.P931.UpperEndpoint.smallCharge_capacity
#print axioms Conjectures.Erdos.P931.UpperEndpoint.smallPoint_actual
