module
public import Conjectures.Erdos.P931.UpperEndpointEqualJensen

/-! Equal blocks with even n≥4. At the two extreme early fibres,
the only possible normalized values with square exceeding 1/4
are W=1 (not W=−1). At most M of all 2M distinct extreme points
can realize W=1. This yields endpoint average ≤5M/8, contradicting
the strict scaled binomial trace lower bound. -/
@[expose] public section
namespace Conjectures.Erdos.P931.UpperEndpoint
open Polynomial FiberNewtonTrace LowerEndpoint
open scoped BigOperators
noncomputable section

theorem evenOuterPoint_bound
    (n i j e : ℕ) (hn : Even n) (hi : i=0 ∨ i=n) (hj : j≤n) (he : 0<e)
    (w : ℂ)
    (hs : w=(-1:ℂ)^(n-j+n-i)*(Nat.choose n i:ℂ)/((e:ℂ)*(Nat.choose n j:ℂ)))
    (hsq : (w^2).re=(Nat.choose n i:ℝ)^2/((e:ℝ)^2*(Nat.choose n j:ℝ)^2)) :
    (w^2).re≤(if w=1 then 1 else 1/4) := by
  have hiC : Nat.choose n i=1 := by
    rcases hi with h|h <;> simp [h]
  by_cases hw : w=1
  · simp [hw]
  have hc : 0<Nat.choose n j := Nat.choose_pos hj
  have hprod : 2≤e*Nat.choose n j := by
    by_contra! h
    have he' := Nat.mul_le_mul_left e (show 1≤Nat.choose n j by omega)
    have hc' := Nat.mul_le_mul_right (Nat.choose n j) (show 1≤e by omega)
    rw [Nat.mul_one] at he'
    rw [Nat.one_mul] at hc'
    have he1 : e=1 := by omega
    have hc1 : Nat.choose n j=1 := by omega
    have hj' : j=0 ∨ j=n := (Nat.choose_eq_one_iff.mp hc1).imp id Eq.symm
    have hsign : (-1:ℂ)^n=1 := by
      obtain ⟨m,hm⟩ := hn
      rw [hm,← two_mul,pow_mul]
      norm_num
    have hi' : n-i=n ∨ n-i=0 := hi.elim (fun h=>Or.inl (by omega)) (fun h=>Or.inr (by omega))
    have hj'' : n-j=n ∨ n-j=0 := hj'.elim (fun h=>Or.inl (by omega)) (fun h=>Or.inr (by omega))
    have hsExp : (-1:ℂ)^(n-j+n-i)=1 := by
      rw [show n-j+n-i=n-j+(n-i) by omega,pow_add]
      rcases hi' with h|h <;> rcases hj'' with k|k <;> simp only [h,k,hsign,pow_zero,mul_one]
    apply hw
    rw [hs,hsExp,hiC,hc1,he1,Nat.cast_one,mul_one,div_one]
  have hprodR : 2≤(e:ℝ)*(Nat.choose n j:ℝ) := by exact_mod_cast hprod
  have hden : 4≤(e:ℝ)^2*(Nat.choose n j:ℝ)^2 := by
    nlinarith only [hprodR,sq_nonneg ((e:ℝ)*(Nat.choose n j:ℝ)-2)]
  rw [ite_eq_right hw,hsq,hiC,Nat.cast_one,one_pow]
  exact (div_le_iff₀ (by linarith : 0<(e:ℝ)^2*(Nat.choose n j:ℝ)^2)).2
    (by linarith)

/-- Count W=1 in the two *disjoint actual extreme fibres*; all
other points cost at most a quarter in the quadratic moment. -/
theorem evenExtremeMomentBound
    (F G : RatFunc ℂ) (n : ℕ) (c : ℂ) (hc : c≠0) (hn : 0<n) (heven : Even n)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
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
    markedMoment F n n c 0+markedMoment F n n c n≤(5/4:ℝ)*(F.num.natDegree:ℝ) := by
  classical
  let U := markedFibre F 0 ∪ markedFibre F n
  let w (a : ℂ) := endpointNormalizedW n (n+1) c F a
  let Uone := U.filter (fun a=>w a=1)
  let M := (F.num.natDegree:ℝ)
  have hp := markedFibre_disjoint F n hFroots hF (fun i hi a ha=>(hEarly i hi a ha).1)
  have hdisj : Disjoint (markedFibre F 0) (markedFibre F n) :=
    hp (show 0∈(↑(Finset.range (n+1)):Set ℕ) from Finset.mem_range.mpr (by omega))
      (show n∈(↑(Finset.range (n+1)):Set ℕ) from Finset.mem_range.mpr (by omega))
      (by omega)
  have hcard₀ := markedFibre_cardReal F 0 hFroots hF (fun a ha=>(hEarly 0 (by omega) a ha).2.1)
  have hcardₙ := markedFibre_cardReal F n hFroots hF (fun a ha=>(hEarly n le_rfl a ha).2.1)
  have hcard : (U.card:ℝ)=2*M := by
    change (((markedFibre F 0 ∪ markedFibre F n).card:ℕ):ℝ)=2*M
    rw [Finset.card_union_of_disjoint hdisj,Nat.cast_add,hcard₀,hcardₙ]
    ring
  have hne (a : ℂ) (ha : a∈U) : a≠0 := by
    rcases Finset.mem_union.mp ha with h|h
    · exact (hEarly 0 (by omega) a h).1
    · exact (hEarly n le_rfl a h).1
  have hOne : Uone.card≤F.num.natDegree := by
    apply upperW_value_count F n n c 1 hc hF
    · intro a ha
      exact pow_ne_zero _ (hne a (Finset.mem_filter.mp ha).1)
    · intro a ha
      exact (Finset.mem_filter.mp ha).2
  have hOneR : (Uone.card:ℝ)≤M := by
    change (Uone.card:ℝ)≤(F.num.natDegree:ℝ)
    exact_mod_cast hOne
  have hpoint (a : ℂ) (ha : a∈U) : ((w a)^2).re≤(if w a=1 then 1 else 1/4) := by
    have hh : ∃ i : ℕ, (i=0 ∨ i=n) ∧ a∈markedFibre F i := by
      rcases Finset.mem_union.mp ha with h|h
      · exact ⟨0,Or.inl rfl,h⟩
      · exact ⟨n,Or.inr rfl,h⟩
    obtain ⟨i,hi,hia⟩ := hh
    have hi' : i≤n := by omega
    obtain ⟨_,_,j,hj,hja⟩ := hEarly i hi' a hia
    obtain ⟨he,hs,hsq⟩ := hW i hi' j hj a hia hja
    exact evenOuterPoint_bound n i j (markedMultiplicity G j a) heven hi hj he
      (w a) hs hsq
  have hIndicator : (∑ a∈U,(if w a=1 then (1:ℝ) else 0))=(Uone.card:ℝ) := by
    rw [← Finset.sum_filter]
    simp [Uone]
  have hsum :
      (∑ a∈U,(if w a=1 then (1:ℝ) else 1/4))=M/2+(3/4:ℝ)*(Uone.card:ℝ) := by
    calc
      _ = ∑ a∈U,(1/4+(3/4:ℝ)*(if w a=1 then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro a _
        split_ifs <;> norm_num
      _ = _ := by
        rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,hcard,
          ← Finset.mul_sum,hIndicator]
        ring
  calc
    _ = ∑ a∈U,((w a)^2).re := by
      unfold markedMoment
      change (∑ a∈markedFibre F 0,((w a)^2).re)+∑ a∈markedFibre F n,((w a)^2).re =
        ∑ a∈(markedFibre F 0 ∪ markedFibre F n),((w a)^2).re
      exact (Finset.sum_union hdisj).symm
    _≤∑ a∈U,(if w a=1 then (1:ℝ) else 1/4) := Finset.sum_le_sum hpoint
    _≤_ := by rw [hsum]; linarith only [hOneR]

/-- Equal block lengths n+1, with even n≥4, are impossible at
the true real normalized upper endpoint. -/
theorem noUpperEqualEvenNormalized
    (F G : RatFunc ℂ) (n : ℕ) (hn : 4≤n) (heven : Even n)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hFreal : F.num.leadingCoeff.im=0) (hGreal : G.num.leadingCoeff.im=0)
    (hshare : ∀ a, a≠0 →
      (∃ j∈consecutiveLabels (K:=ℂ) (n+1), a∈(G.num-C j*G.denom).roots) →
      ∃ i∈consecutiveLabels (K:=ℂ) (n+1), a∈(F.num-C i*F.denom).roots)
    (hend : (n+1)*G.num.natDegree=(n+1)*F.num.natDegree+G.num.natDegree) :
    False := by
  obtain ⟨c,hc,_,hEarly,_,hW,A,B,C₀,hA,hR⟩ :=
    actualEqualUpperGeometry F G n hFroots hGroots hF hG hmode hFreal hGreal hshare hend
  have hlo := equalOuterMean_fromGeometry F G n c (by omega) hFroots hGroots hF hG hEarly
    (fun i hi j hj a ha hb =>⟨(hW i hi j hj a ha hb).1,(hW i hi j hj a ha hb).2.2⟩)
    A B C₀ hA hR hend
  have hup := evenExtremeMomentBound F G n c hc (by omega) heven hFroots hF hEarly hW
  have hnR : 4≤(n:ℝ) := by exact_mod_cast hn
  have hratio : (4/5:ℝ)≤(n:ℝ)/((n:ℝ)+1) :=
    (le_div_iff₀ (by positivity)).2 (by linarith)
  have hsq : (16/25:ℝ)≤((n:ℝ)/((n:ℝ)+1))^2 :=
    by nlinarith only [hratio,sq_nonneg ((n:ℝ)/((n:ℝ)+1)-4/5)]
  have hM : 0<(F.num.natDegree:ℝ) := by exact_mod_cast (by omega : 0<F.num.natDegree)
  have hh := mul_le_mul_of_nonneg_left hsq hM.le
  linarith only [hlo,hup,hh,hM]

end
end Conjectures.Erdos.P931.UpperEndpoint
#print axioms Conjectures.Erdos.P931.UpperEndpoint.evenOuterPoint_bound
#print axioms Conjectures.Erdos.P931.UpperEndpoint.evenExtremeMomentBound
#print axioms Conjectures.Erdos.P931.UpperEndpoint.noUpperEqualEvenNormalized
