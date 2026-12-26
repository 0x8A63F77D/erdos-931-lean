module
public import Conjectures.Erdos.P931.UpperEndpointEqualReverseOuter

/-! At an early extreme label the squared residue is ≤1/n² unless
the point belongs to a late extreme. The latter points are paid for
by the actual shared reverse mass, with nonnegative multiplicity. -/
@[expose] public section
namespace Conjectures.Erdos.P931.UpperEndpoint
open Polynomial FiberNewtonTrace LowerEndpoint
open scoped BigOperators
noncomputable section

theorem choose_internal_ge (n j : ℕ) (hj : 0<j) (hjn : j<n) :
    n≤Nat.choose n j := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    by_cases h1 : j=1
    · simp [h1]
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
      rw [Nat.choose_succ_succ]
      have hk : 0<k := by omega
      have hkn : k<n := by omega
      have h₁ := ih k hk hkn
      have h₂ : 0<Nat.choose n k.succ := Nat.choose_pos (by omega)
      omega

def extremeCharge (F G : RatFunc ℂ) (n j : ℕ) (a : ℂ) : ℝ :=
  if a∈markedFibre G j then (markedMultiplicity G j a:ℝ)*lateRho F n a else 0

theorem extremeCharge_nonneg (F G : RatFunc ℂ) (n j : ℕ) (a : ℂ) :
    0≤extremeCharge F G n j a := by
  unfold extremeCharge
  split_ifs
  · exact mul_nonneg (by positivity) (reverseRho_nonneg _ _)
  · exact le_rfl

theorem extremePoint_reverse
    (F G : RatFunc ℂ) (n : ℕ) (hn : 0<n) (c a : ℂ)
    (i j : ℕ) (hi : i=0 ∨ i=n) (hj : j≤n) (ha : a∈markedFibre F i)
    (hb : a∈markedFibre G j) (he : 0<markedMultiplicity G j a)
    (hFroots : ∀ b∈F.denom.roots,b=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hsq : ((endpointNormalizedW n (n+1) c F a)^2).re=
      (Nat.choose n i:ℝ)^2/
        ((markedMultiplicity G j a:ℝ)^2*(Nat.choose n j:ℝ)^2)) :
    ((endpointNormalizedW n (n+1) c F a)^2).re≤
      extremeCharge F G n 0 a+extremeCharge F G n n a+1/(n:ℝ)^2 := by
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have heR : (1:ℝ)≤(markedMultiplicity G j a:ℝ) := by exact_mod_cast he
  have hiC : Nat.choose n i=1 := by rcases hi with h|h <;> simp [h]
  have hRho : lateRho F n a=1 := by
    unfold lateRho reverseRho
    rw [markedFibre_normalizedValue F i a ha hFroots hF,Complex.natCast_re]
    rcases hi with hi0|hin
    · rw [hi0]
      simp only [Nat.cast_zero,mul_zero,sub_zero]
      exact div_self (sq_pos_of_ne_zero hnR.ne').ne'
    · rw [hin,show (n:ℝ)-2*(n:ℝ)=-(n:ℝ) by ring,neg_sq,
          div_self (sq_pos_of_ne_zero hnR.ne').ne']
  have hp0 := extremeCharge_nonneg F G n 0 a
  have hpn := extremeCharge_nonneg F G n n a
  have herr : 0≤(1/(n:ℝ)^2) := by positivity
  have hs := hsq
  rw [hiC,Nat.cast_one,one_pow] at hs
  by_cases houter : j=0 ∨ j=n
  · have hjC : Nat.choose n j=1 := by rcases houter with h|h <;> simp [h]
    rw [hjC,Nat.cast_one,one_pow,mul_one] at hs
    have hden : 1≤(markedMultiplicity G j a:ℝ)^2 := by
      nlinarith only [heR,sq_nonneg ((markedMultiplicity G j a:ℝ)-1)]
    have hw : ((endpointNormalizedW n (n+1) c F a)^2).re≤1 := by
      rw [hs]
      exact (div_le_iff₀ (by linarith)).2 (by linarith)
    have hcharge : extremeCharge F G n j a=(markedMultiplicity G j a:ℝ) := by
      simp only [extremeCharge,ite_eq_left hb,hRho,mul_one]
    rcases houter with rfl|rfl <;> linarith only [hw,hcharge,heR,hp0,hpn,herr]
  have hjI : j<n := by omega
  have hjP : 0<j := by omega
  have hC := choose_internal_ge n j hjP hjI
  have hprod : n≤markedMultiplicity G j a*Nat.choose n j := by
    have hh := Nat.mul_le_mul_right (Nat.choose n j) (show 1≤markedMultiplicity G j a by omega)
    rw [Nat.one_mul] at hh
    omega
  have hpR : (n:ℝ)≤(markedMultiplicity G j a:ℝ)*(Nat.choose n j:ℝ) := by exact_mod_cast hprod
  have hden : (n:ℝ)^2≤(markedMultiplicity G j a:ℝ)^2*(Nat.choose n j:ℝ)^2 := by
    have hh := mul_nonneg (sub_nonneg.mpr hpR)
      (by positivity : 0≤(markedMultiplicity G j a:ℝ)*(Nat.choose n j:ℝ)+(n:ℝ))
    nlinarith only [hh]
  have hdenpos : 0<(markedMultiplicity G j a:ℝ)^2*(Nat.choose n j:ℝ)^2 :=
    (sq_pos_of_ne_zero hnR.ne').trans_le hden
  have hw : ((endpointNormalizedW n (n+1) c F a)^2).re≤1/(n:ℝ)^2 := by
    rw [hs]
    apply (div_le_iff₀ hdenpos).2
    rw [div_mul_eq_mul_div,one_mul]
    exact (le_div_iff₀ (sq_pos_of_ne_zero hnR.ne')).2 (by linarith only [hden])
  linarith only [hw,hp0,hpn]

theorem outerMoment_reverse
    (F G : RatFunc ℂ) (n : ℕ) (hn : 0<n) (c : ℂ)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hEarly : ∀ i≤n,∀ a∈markedFibre F i,a≠0 ∧ markedMultiplicity F i a=1 ∧
      ∃ j≤n,a∈markedFibre G j)
    (hW : ∀ i≤n,∀ j≤n,∀ a∈markedFibre F i,a∈markedFibre G j →
      0<markedMultiplicity G j a ∧
      ((endpointNormalizedW n (n+1) c F a)^2).re =
        (Nat.choose n i:ℝ)^2/
          ((markedMultiplicity G j a:ℝ)^2*(Nat.choose n j:ℝ)^2)) :
    markedMoment F n n c 0+markedMoment F n n c n≤
      sharedReverse F G n 0+sharedReverse F G n n+2*(F.num.natDegree:ℝ)/(n:ℝ)^2 := by
  classical
  let U := markedFibre F 0∪markedFibre F n
  let M := (F.num.natDegree:ℝ)
  have hp := markedFibre_disjoint F n hFroots hF (fun i hi a ha=>(hEarly i hi a ha).1)
  have hd : Disjoint (markedFibre F 0) (markedFibre F n) :=
    hp (show 0∈(↑(Finset.range (n+1)):Set ℕ) from Finset.mem_range.mpr (by omega))
      (show n∈(↑(Finset.range (n+1)):Set ℕ) from Finset.mem_range.mpr (by omega))
      (by omega)
  have hc₀ := markedFibre_cardReal F 0 hFroots hF (fun a ha=>(hEarly 0 (by omega) a ha).2.1)
  have hcₙ := markedFibre_cardReal F n hFroots hF (fun a ha=>(hEarly n le_rfl a ha).2.1)
  have hcard : (U.card:ℝ)=2*M := by
    change (((markedFibre F 0∪markedFibre F n).card:ℕ):ℝ)=2*M
    rw [Finset.card_union_of_disjoint hd,Nat.cast_add,hc₀,hcₙ]
    ring
  have hout : ∀ a∈U, ∃ i : ℕ,(i=0 ∨ i=n)∧a∈markedFibre F i := by
    intro a ha
    rcases Finset.mem_union.mp ha with h|h
    · exact ⟨0,Or.inl rfl,h⟩
    · exact ⟨n,Or.inr rfl,h⟩
  have hpoint : ∀ a∈U,((endpointNormalizedW n (n+1) c F a)^2).re≤
      extremeCharge F G n 0 a+extremeCharge F G n n a+1/(n:ℝ)^2 := by
    intro a ha
    obtain ⟨i,hi,hia⟩ := hout a ha
    have hi' : i≤n := by omega
    obtain ⟨_,_,j,hj,hja⟩ := hEarly i hi' a hia
    obtain ⟨he,hsq⟩ := hW i hi' j hj a hia hja
    exact extremePoint_reverse F G n hn c a i j hi hj hia hja he hFroots hF hsq
  have hsum (j : ℕ) : (∑ a∈U,extremeCharge F G n j a)≤sharedReverse F G n j := by
    unfold extremeCharge sharedReverse
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro a ha
      obtain ⟨hua,hja⟩ := Finset.mem_filter.mp ha
      obtain ⟨i,hi,hia⟩ := hout a hua
      apply Finset.mem_filter.mpr
      exact ⟨hja,Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (by omega),hia⟩⟩
    · intro a _ _
      exact mul_nonneg (by positivity) (reverseRho_nonneg _ _)
  calc
    _=∑ a∈U,((endpointNormalizedW n (n+1) c F a)^2).re := by
      unfold markedMoment
      change _=∑ a∈(markedFibre F 0∪markedFibre F n),_
      exact (Finset.sum_union hd).symm
    _≤∑ a∈U,(extremeCharge F G n 0 a+extremeCharge F G n n a+1/(n:ℝ)^2) :=
      Finset.sum_le_sum hpoint
    _= (∑ a∈U,extremeCharge F G n 0 a)+(∑ a∈U,extremeCharge F G n n a)+2*M/(n:ℝ)^2 := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,hcard]
      ring
    _≤_ := by linarith only [hsum 0,hsum n]

end
end Conjectures.Erdos.P931.UpperEndpoint
#print axioms Conjectures.Erdos.P931.UpperEndpoint.choose_internal_ge
#print axioms Conjectures.Erdos.P931.UpperEndpoint.outerMoment_reverse
