module
public import Conjectures.Erdos.P931.LowerEndpointSevenL7

/-! Complete actual early fibres give the pointwise signed
L8 bound and the centered quadratic moment constraints. -/
@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial UpperEndpoint
open scoped BigOperators
noncomputable section

def sevenRowComplete (F G : RatFunc ℂ) (j : ℕ) : Prop :=
  ∀ a∈markedFibre F j,∃ i : ℕ,i<3 ∧ a∈markedFibre G i

theorem sevenRow_L8 {F G : RatFunc ℂ} (D : SevenTraceData F G)
    (hFroots : ∀ a∈F.denom.roots,a=0) (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree) (hG : G.denom.natDegree<G.num.natDegree)
    (j : ℕ) (hj : j=1 ∨ j=5) (hcomplete : sevenRowComplete F G j) :
    |(D.P.eval (j:ℂ)).re-1| ≤ 1-3*(D.H.eval (j:ℂ)).re := by
  let M : ℝ := F.num.natDegree
  have hM : 0<M := by
    change 0<(F.num.natDegree:ℝ)
    exact_mod_cast (show 0<F.num.natDegree by omega)
  let E := fun a=>(markedMultiplicity F j a:ℝ)
  let A := fun a=>((markedMultiplicity F j a:ℂ)*(G.num.eval a/G.denom.eval a)).re
  let B := fun a=>((markedMultiplicity F j a:ℂ)*(D.c/360*endpointEulerAt G a)).re
  have hp : ∀ a∈markedFibre F j, (A a-E a≤E a-3*B a) ∧ (E a-A a≤E a-3*B a) := by
    intro a ha
    obtain ⟨i,hi,hia⟩ := hcomplete a ha
    have hm := markedMultiplicity_pos_of_mem F j a ha hFroots hF
    have he : 1≤E a := by
      change 1≤(markedMultiplicity F j a:ℝ)
      exact_mod_cast hm
    have hv := markedFibre_normalizedValue G i a hia hGroots hG
    have hs := D.signed j (by omega) i hi a (Multiset.mem_toFinset.mp ha)
      (Multiset.mem_toFinset.mp hia)
    have hvA : A a = E a*(i:ℝ) := by
      unfold A E
      change ((markedMultiplicity F j a:ℂ)*normalizedMapAt G a).re=_
      rw [hv]
      simp
    have hvB : B a=(sevenResidueWeight j i).re := by
      unfold B markedMultiplicity
      rw [hs]
    rw [hvA,hvB]
    rcases hj with rfl|rfl <;> interval_cases i <;>
      norm_num [sevenResidueWeight,Nat.choose] <;> repeat' first | linarith | apply And.intro
  have hE : ∑ a∈markedFibre F j,E a=M :=
    markedMultiplicity_sumReal F j hFroots hF
  have hP : (D.P.eval (j:ℂ)).re=M⁻¹*(∑ a∈markedFibre F j,A a) := by
    rw [D.Peval,sevenAverage_re]
  have hH : (D.H.eval (j:ℂ)).re=M⁻¹*(∑ a∈markedFibre F j,B a) := by
    rw [D.Heval,sevenAverage_re]
  have h1 := Finset.sum_le_sum (fun a ha=>(hp a ha).1)
  have h2 := Finset.sum_le_sum (fun a ha=>(hp a ha).2)
  simp only [Finset.sum_sub_distrib,← Finset.mul_sum,hE] at h1 h2
  have h1' := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hM.le)
  have h2' := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hM.le)
  rw [mul_sub,mul_sub,inv_mul_cancel₀ hM.ne',← mul_left_comm,← hP,← hH] at h1' h2'
  apply abs_le.mpr
  constructor <;> linarith

/-- Complete rows also constrain the centered first and second moment.
The second-moment expression is the true average of (G-1)^2. -/
theorem sevenRow_moments {F G : RatFunc ℂ} (D : SevenTraceData F G)
    (hFroots : ∀ a∈F.denom.roots,a=0) (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree) (hG : G.denom.natDegree<G.num.natDegree)
    (j : ℕ) (hcomplete : sevenRowComplete F G j) :
    |(D.P.eval (j:ℂ)).re-1|≤1 ∧
      0≤(D.Q.eval (j:ℂ)).re-2*(D.P.eval (j:ℂ)).re+1 ∧
      (D.Q.eval (j:ℂ)).re-2*(D.P.eval (j:ℂ)).re+1≤1 := by
  let M : ℝ := F.num.natDegree
  have hM : 0<M := by
    change 0<(F.num.natDegree:ℝ)
    exact_mod_cast (show 0<F.num.natDegree by omega)
  let E := fun a=>(markedMultiplicity F j a:ℝ)
  let A := fun a=>((markedMultiplicity F j a:ℂ)*(G.num.eval a/G.denom.eval a)).re
  let B := fun a=>((markedMultiplicity F j a:ℂ)*(G.num.eval a/G.denom.eval a)^2).re
  have hp : ∀ a∈markedFibre F j,
      0≤A a ∧ A a≤2*E a ∧ 0≤B a-2*A a+E a ∧ B a-2*A a+E a≤E a := by
    intro a ha
    obtain ⟨i,hi,hia⟩ := hcomplete a ha
    have he : 0≤E a := by dsimp [E]; positivity
    have hv := markedFibre_normalizedValue G i a hia hGroots hG
    have hvA : A a=E a*(i:ℝ) := by
      unfold A E
      change ((markedMultiplicity F j a:ℂ)*normalizedMapAt G a).re=_
      rw [hv]
      simp
    have hvB : B a=E a*(i:ℝ)^2 := by
      unfold B E
      change ((markedMultiplicity F j a:ℂ)*(normalizedMapAt G a)^2).re=_
      rw [hv]
      interval_cases i <;> norm_num
    rw [hvA,hvB]
    interval_cases i <;> norm_num <;> repeat' first | linarith | apply And.intro
  have hE : ∑ a∈markedFibre F j,E a=M :=
    markedMultiplicity_sumReal F j hFroots hF
  have hP : (D.P.eval (j:ℂ)).re=M⁻¹*(∑ a∈markedFibre F j,A a) := by
    rw [D.Peval,sevenAverage_re]
  have hQ : (D.Q.eval (j:ℂ)).re=M⁻¹*(∑ a∈markedFibre F j,B a) := by
    rw [D.Qeval,sevenAverage_re]
  have h0 := Finset.sum_nonneg (fun a ha=>(hp a ha).1)
  have h1 := Finset.sum_le_sum (fun a ha=>(hp a ha).2.1)
  have h2 := Finset.sum_nonneg (fun a ha=>(hp a ha).2.2.1)
  have h3 := Finset.sum_le_sum (fun a ha=>(hp a ha).2.2.2)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hE] at h1 h2 h3
  have h0' := mul_nonneg (inv_nonneg.mpr hM.le) h0
  have h1' := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hM.le)
  have h2' := mul_nonneg (inv_nonneg.mpr hM.le) h2
  have h3' := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hM.le)
  rw [← hP] at h0'
  rw [← mul_left_comm,inv_mul_cancel₀ hM.ne',mul_one,← hP] at h1'
  rw [mul_add,mul_sub,inv_mul_cancel₀ hM.ne',← mul_left_comm,← hQ,← hP] at h2' h3'
  refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,h2',?_⟩
  simpa only [inv_mul_cancel₀ hM.ne'] using h3'

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.sevenRow_L8
#print axioms Conjectures.Erdos.P931.LowerEndpoint.sevenRow_moments
