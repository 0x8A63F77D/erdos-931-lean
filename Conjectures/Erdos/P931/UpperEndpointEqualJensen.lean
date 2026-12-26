module
public import Conjectures.Erdos.P931.UpperEndpointEqualGeometry

/-! A scaled tangent proof of the strict endpoint-mean inequality,
without real square roots or an analytic Jensen interface.
Choose t=n/(n+1), so tD=M. Actual local square residues then
give a binomial weighted mean at least Mt², while the positive
quadratic trace forces its endpoint average strictly above it. -/
@[expose] public section
namespace Conjectures.Erdos.P931.UpperEndpoint
open Polynomial FiberNewtonTrace LowerEndpoint
open scoped BigOperators
noncomputable section

theorem scaledPoint_bound (A B e w t : ℝ)
    (hA : 0<A) (hB : 0<B) (he : 0<e) (ht : 0<t)
    (hw : w=A^2/(e^2*B^2)) :
    A*(3-w/t^2)/(2*t)≤e*B := by
  have hs : w/t^2=A^2/(e^2*(B*t)^2) := by
    rw [hw,div_div,mul_pow,mul_assoc]
  have hh := upperPoint_bound A (B*t) e (w/t^2)
    hA (mul_pos hB ht) he hs
  rw [show A*(3-w/t^2)/(2*t)=(A*(3-w/t^2)/2)/t by rw [div_div]] 
  apply (div_le_iff₀ ht).2
  simpa only [mul_assoc] using hh

/-- The scaled true point-capacity inequality for all positive t. -/
theorem actualScaledMomentCapacity
    (F G : RatFunc ℂ) (n : ℕ) (c : ℂ) (t : ℝ) (ht : 0<t)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hEarly : ∀ i≤n,∀ a∈markedFibre F i,a≠0 ∧ markedMultiplicity F i a=1 ∧
      ∃ j≤n,a∈markedFibre G j)
    (hW : ∀ i≤n,∀ j≤n,∀ a∈markedFibre F i,a∈markedFibre G j →
      0<markedMultiplicity G j a ∧
      ((endpointNormalizedW n (n+1) c F a)^2).re =
        (Nat.choose n i:ℝ)^2/
          ((markedMultiplicity G j a:ℝ)^2*(Nat.choose n j:ℝ)^2)) :
    (∑ i∈Finset.range (n+1),
      (Nat.choose n i:ℝ)*(3*(F.num.natDegree:ℝ)-markedMoment F n n c i/t^2)/(2*t))≤
      (G.num.natDegree:ℝ)*2^n := by
  let H (i : ℕ) (a : ℂ) :=
    (Nat.choose n i:ℝ)*(3-((endpointNormalizedW n (n+1) c F a)^2).re/t^2)/(2*t)
  have hcap := upperPointCapacity F G n n H hFroots hGroots hF hG
    (fun i hi a ha=>⟨(hEarly i hi a ha).1,(hEarly i hi a ha).2.2⟩)
    (fun i hi j hj a ha hb => scaledPoint_bound _ _ _ _ t
      (by exact_mod_cast Nat.choose_pos hi) (by exact_mod_cast Nat.choose_pos hj)
      (by exact_mod_cast (hW i hi j hj a ha hb).1) ht (hW i hi j hj a ha hb).2)
  have hrow (i : ℕ) (hi : i≤n) :
      (Nat.choose n i:ℝ)*(3*(F.num.natDegree:ℝ)-markedMoment F n n c i/t^2)/(2*t)=
        ∑ a∈markedFibre F i,H i a := by
    have hcard := markedFibre_cardReal F i hFroots hF
      (fun a ha=>(hEarly i hi a ha).2.1)
    calc
      _ = ((Nat.choose n i:ℝ)/(2*t))*
        (∑ a∈markedFibre F i,(3-((endpointNormalizedW n (n+1) c F a)^2).re/t^2)) := by
        rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hcard,← Finset.sum_div]
        unfold markedMoment
        ring
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        unfold H
        ring
  calc
    _ = ∑ i∈Finset.range (n+1),∑ a∈markedFibre F i,H i a := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hrow i (by have := Finset.mem_range.mp hi; omega)
    _≤_ := hcap

/-- Real first moment of the binomial weights in a symmetric form. -/
theorem realMulChooseSum (n : ℕ) (hn : 0<n) :
    (∑ i∈Finset.range (n+1),(i:ℝ)*(Nat.choose n i:ℝ))=(n:ℝ)*2^n/2 := by
  have h : (∑ i∈Finset.range (n+1),(i:ℝ)*(Nat.choose n i:ℝ))=(n:ℝ)*2^(n-1) :=
    by exact_mod_cast Nat.sum_range_mul_choose n
  rw [h]
  have hp : (2:ℝ)^n=2^(n-1)*2 := by rw [← pow_succ,show n-1+1=n by omega]
  rw [hp]
  ring

/-- Strict binomial chord bound for a genuine positive quadratic:
the weighted endpoint chord has exactly the endpoint average. -/
theorem weightedQuadraticOuter
    (S : ℕ→ℝ) (A B C₀ : ℝ) (n : ℕ) (hn : 2≤n) (hA : 0<A)
    (hR : ∀ i≤n,S i=A*(i:ℝ)^2+B*(i:ℝ)+C₀) :
    (∑ i∈Finset.range (n+1),(Nat.choose n i:ℝ)*S i)<
      2^n*(S 0+S n)/2 := by
  have hchord (i : ℕ) (hi : i≤n) :
      S i≤(A*(n:ℝ)+B)*(i:ℝ)+C₀ := by
    rw [hR i hi]
    have hdiff : 0≤(n:ℝ)-(i:ℝ) := sub_nonneg.mpr (by exact_mod_cast hi)
    have hnon := mul_nonneg (mul_nonneg hA.le (by positivity : 0≤(i:ℝ))) hdiff
    nlinarith only [hnon]
  have hstrict : S 1<(A*(n:ℝ)+B)*(1:ℝ)+C₀ := by
    rw [hR 1 (by omega)]
    have hdiff : 0<(n:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (by omega : 1<n))
    have hpos := mul_pos hA hdiff
    norm_num only [Nat.cast_one, one_pow, mul_one]
    nlinarith only [hpos]
  have hs : (∑ i∈Finset.range (n+1),(Nat.choose n i:ℝ)*S i)<
      ∑ i∈Finset.range (n+1),(Nat.choose n i:ℝ)*((A*(n:ℝ)+B)*(i:ℝ)+C₀) := by
    apply Finset.sum_lt_sum
    · intro i hi
      exact mul_le_mul_of_nonneg_left (hchord i (by have := Finset.mem_range.mp hi; omega))
        (by positivity)
    · refine ⟨1,Finset.mem_range.mpr (by omega),?_⟩
      have hc : 0<(Nat.choose n 1:ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega : 1≤n)
      simpa only [Nat.cast_one] using mul_lt_mul_of_pos_left hstrict hc
  calc
    _ < ∑ i∈Finset.range (n+1),(Nat.choose n i:ℝ)*((A*(n:ℝ)+B)*(i:ℝ)+C₀) := hs
    _ = (A*(n:ℝ)+B)*(∑ i∈Finset.range (n+1),(i:ℝ)*(Nat.choose n i:ℝ))+
        C₀*(∑ i∈Finset.range (n+1),(Nat.choose n i:ℝ)) := by
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [realMulChooseSum n (by omega),realChooseSum,hR 0 (by omega),hR n le_rfl]; ring

/-- Explicit equal-length strict endpoint bound, deduced from the
actual normalized fibre data and the scaled tangent. -/
theorem equalOuterMean_fromGeometry
    (F G : RatFunc ℂ) (n : ℕ) (c : ℂ) (hn : 2≤n)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hEarly : ∀ i≤n,∀ a∈markedFibre F i,a≠0 ∧ markedMultiplicity F i a=1 ∧
      ∃ j≤n,a∈markedFibre G j)
    (hW : ∀ i≤n,∀ j≤n,∀ a∈markedFibre F i,a∈markedFibre G j →
      0<markedMultiplicity G j a ∧
      ((endpointNormalizedW n (n+1) c F a)^2).re =
        (Nat.choose n i:ℝ)^2/
          ((markedMultiplicity G j a:ℝ)^2*(Nat.choose n j:ℝ)^2))
    (A B C₀ : ℝ) (hA : 0<A)
    (hR : ∀ i≤n,markedMoment F n n c i=A*(i:ℝ)^2+B*(i:ℝ)+C₀)
    (hend : (n+1)*G.num.natDegree=(n+1)*F.num.natDegree+G.num.natDegree) :
    (F.num.natDegree:ℝ)*((n:ℝ)/((n:ℝ)+1))^2 <
      (markedMoment F n n c 0+markedMoment F n n c n)/2 := by
  let M := (F.num.natDegree:ℝ)
  let D := (G.num.natDegree:ℝ)
  let t := (n:ℝ)/((n:ℝ)+1)
  let S := markedMoment F n n c
  let Q := ∑ i∈Finset.range (n+1),(Nat.choose n i:ℝ)*S i
  have hnpos : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have ht : 0<t := div_pos hnpos (by positivity)
  have hd : n*G.num.natDegree=(n+1)*F.num.natDegree := by
    rw [Nat.add_mul,Nat.one_mul] at hend
    omega
  have hdR : (n:ℝ)*D=((n:ℝ)+1)*M := by
    change (n:ℝ)*(G.num.natDegree:ℝ)=((n:ℝ)+1)*(F.num.natDegree:ℝ)
    exact_mod_cast hd
  have htD : t*D=M := by
    unfold t
    rw [div_mul_eq_mul_div]
    apply (div_eq_iff (by positivity : (n:ℝ)+1≠0)).2
    rw [hdR]
    ring
  have hcap := actualScaledMomentCapacity F G n c t ht hFroots hGroots hF hG hEarly hW
  change (∑ i∈Finset.range (n+1),(Nat.choose n i:ℝ)*(3*M-S i/t^2)/(2*t))≤D*2^n at hcap
  have hsum : (∑ i∈Finset.range (n+1),(Nat.choose n i:ℝ)*(3*M-S i/t^2))≤2*M*2^n := by
    have hh := mul_le_mul_of_nonneg_left hcap (show 0≤2*t by positivity)
    have hc : (2*t)*(∑ i∈Finset.range (n+1),(Nat.choose n i:ℝ)*(3*M-S i/t^2)/(2*t))=
        ∑ i∈Finset.range (n+1),(Nat.choose n i:ℝ)*(3*M-S i/t^2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      field_simp [ht.ne']
    rw [hc] at hh
    calc
      _≤(2*t)*(D*2^n) := hh
      _=2*(t*D)*2^n := by ring
      _=_ := by rw [htD]
  have hsum' : (∑ i∈Finset.range (n+1),(Nat.choose n i:ℝ)*(3*M-S i/t^2))=
      3*M*2^n-Q/t^2 := by
    calc
      _ = ∑ i∈Finset.range (n+1),
          (3*M*(Nat.choose n i:ℝ)-(Nat.choose n i:ℝ)*S i/t^2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [Finset.sum_sub_distrib,← Finset.mul_sum,realChooseSum,← Finset.sum_div]
  rw [hsum'] at hsum
  have hlow : M*2^n≤Q/t^2 := by linarith only [hsum]
  have hq : M*t^2*2^n≤Q := by
    have h := (le_div_iff₀ (sq_pos_of_ne_zero ht.ne')).mp hlow
    linarith only [h]
  have hhigh := weightedQuadraticOuter S A B C₀ n hn hA hR
  change Q<2^n*(S 0+S n)/2 at hhigh
  have hpow : 0<(2:ℝ)^n := by positivity
  have hh : (2:ℝ)^n*(M*t^2)<(2:ℝ)^n*((S 0+S n)/2) := by
    linarith only [hq,hhigh]
  by_contra! hnot
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hnot hpow.le)) hh

end
end Conjectures.Erdos.P931.UpperEndpoint
#print axioms Conjectures.Erdos.P931.UpperEndpoint.actualScaledMomentCapacity
#print axioms Conjectures.Erdos.P931.UpperEndpoint.weightedQuadraticOuter
#print axioms Conjectures.Erdos.P931.UpperEndpoint.equalOuterMean_fromGeometry
