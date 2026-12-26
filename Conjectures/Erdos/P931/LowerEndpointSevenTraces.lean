module
public import Conjectures.Erdos.P931.LowerEndpointSevenLeading

/-! The actual normalized H, S and Q fibre traces at the seven-three
lower endpoint, before applying the signed local inequalities. -/
@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
open Polynomial
open scoped BigOperators
noncomputable section

theorem sevenTraceHead_scalar {K : Type*} [Field K] [CharZero K]
    (m d : ℕ) (hm : 0<m) (a b c : K)
    (hA : c*(m:K)*a^3=1)
    (hmode : d=0 ∨ (d=m ∧ b= -a)) :
    (((m+d:ℕ):K)⁻¹ *
      ((c/360)*(2*(m:K))*(m:K)*a-(c/360)*(2*(d:K))*(d:K)*b)
      = 1/(180*a^2)) ∧
    (((m+d:ℕ):K)⁻¹ *((m:K)*a^2+(d:K)*b^2)=a^2) ∧
    (d=0 → ((m+d:ℕ):K)⁻¹ *((m:K)*a+(d:K)*b)=a) := by
  have hm0 : (m:K)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have ha : a≠0 := by intro h; rw [h] at hA; simp at hA
  have hhead : c*(m:K)*a/180 = 1/(180*a^2) := by
    field_simp [ha]
    linear_combination hA
  rcases hmode with hd|⟨hd,hb⟩
  · subst d
    simp only [Nat.cast_zero,mul_zero,zero_mul,sub_zero,add_zero]
    refine ⟨?_ ,?_ ,?_⟩
    · calc
        _ = c*(m:K)*a/180 := by field_simp [hm0]; ring
        _ = _ := hhead
    · field_simp [hm0]
    · intro _
      field_simp [hm0]
  · subst d
    subst b
    simp only [Nat.cast_add]
    have hs : (m:K)+(m:K)≠0 := by rw [← two_mul]; exact mul_ne_zero two_ne_zero hm0
    refine ⟨?_ ,?_ ,?_⟩
    · calc
        _ = c*(m:K)*a/180 := by field_simp [hs]; ring
        _ = _ := hhead
    · field_simp [hs]
    · omega

/-- Actual multiplicity-weighted average, divided by the full degree. -/
def sevenAverage (F : RatFunc ℂ) (w : ℂ → ℂ) (v : ℂ) : ℂ :=
  (F.num.natDegree:ℂ)⁻¹ *
    ∑ a∈(F.num-C v*F.denom).roots.toFinset,
      (rootMultiplicity a (F.num-C v*F.denom):ℂ)*w a

/-- All three averaged traces, with true coefficients fixed by the
actual pole identity. G is uncentered here; the actual centered
traces can be obtained by polynomial subtraction and affine composition. -/
theorem actualSevenTraces (F G : RatFunc ℂ) (S T : Finset ℂ) (c : ℂ)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree)
    (hmode : (F.denom.natDegree=0 ∧ G.denom.natDegree=0) ∨
      (F.num.natDegree=2*F.denom.natDegree ∧ G.num.natDegree=2*G.denom.natDegree))
    (hdeg : G.num.natDegree=2*F.num.natDegree) (hS : S.card=7) (hT : T.card=3)
    (hID : endpointRFProduct F S=(algebraMap ℂ[X] (RatFunc ℂ)) (C c)*
      endpointRFProduct G T*endpointRFEuler F)
    (ha : (G.num.leadingCoeff/F.num.leadingCoeff^2).im=0)
    (hb : ((G.num.coeff 0)/(F.num.coeff 0)^2).im=0) :
    ∃ H P Q : ℂ[X],
      H.natDegree≤2 ∧ H.coeff 2=1/(180*(G.num.leadingCoeff/F.num.leadingCoeff^2)^2) ∧
      P.natDegree≤2 ∧
      (F.denom.natDegree=0 → P.coeff 2=G.num.leadingCoeff/F.num.leadingCoeff^2) ∧
      Q.natDegree≤4 ∧ Q.coeff 4=(G.num.leadingCoeff/F.num.leadingCoeff^2)^2 ∧
      (∀ v, H.eval v=sevenAverage F (fun t=>(c/360)*endpointEulerAt G t) v) ∧
      (∀ v, P.eval v=sevenAverage F (fun t=>G.num.eval t/G.denom.eval t) v) ∧
      (∀ v, Q.eval v=sevenAverage F (fun t=>(G.num.eval t/G.denom.eval t)^2) v) := by
  classical
  let M := F.num.natDegree
  let d := F.denom.natDegree
  let m := M-d
  let a := G.num.leadingCoeff/F.num.leadingCoeff^2
  let b := G.num.coeff 0/(F.num.coeff 0)^2
  have hm : 0<m := Nat.sub_pos_of_lt hF
  have hM : m+d=M := Nat.sub_add_cancel hF.le
  obtain ⟨hA,hB⟩ := actualSevenPoleConstants F G S T c hFroots hGroots hF hG hmode hdeg hS hT hID
  change c*(m:ℂ)*a^3=1 at hA
  change 0<d → c*(d:ℂ)*b^3= -1 at hB
  have hmodes : d=0 ∨ (d=m ∧ b= -a) := by
    rcases hmode with h|h
    · exact Or.inl h.1
    · have he : d=m := by
        have h1 : M=2*d := h.1
        omega
      have hpos : 0<d := by omega
      exact Or.inr ⟨he,sevenPoleRatio_opposite a b c m ha hb hA (by simpa only [he] using hB hpos)⟩
  obtain ⟨hHs,hQs,hPs⟩ := sevenTraceHead_scalar m d hm a b c hA hmodes
  rw [hM] at hHs hQs hPs
  obtain ⟨Ht,hHd,hHc,hHe⟩ := actualEulerLinearTrace_coeff F G (c/360) 2 hFroots hF hG hmode
    (by omega) (by decide)
  obtain ⟨Pt,hPd,hPc,hPe⟩ := actualMapPowerTrace_coeff F G 1 2 hFroots hGroots hF hG hmode
    (by omega) (by decide)
  obtain ⟨Qt,hQd,hQc,hQe⟩ := actualMapPowerTrace_coeff F G 2 4 hFroots hGroots hF hG hmode
    (by omega) (by decide)
  have hgden : G.denom.natDegree=2*d := by
    rcases hmode with h|h
    · have h1 : d=0 := h.1
      have h2 := h.2
      omega
    · have h1 : M=2*d := h.1
      have h2 := h.2
      omega
  have hgsub : G.num.natDegree-G.denom.natDegree=2*m := by omega
  have hi2 : F.num.leadingCoeff⁻¹^2 = (F.num.leadingCoeff^2)⁻¹ := by rw [inv_pow]
  have hj2 : (F.num.coeff 0)⁻¹^2 = ((F.num.coeff 0)^2)⁻¹ := by rw [inv_pow]
  let scale : ℂ[X] := C ((M:ℂ)⁻¹)
  refine ⟨scale*Ht,scale*Pt,scale*Qt,(natDegree_C_mul_le _ _).trans hHd,?_ ,
    (natDegree_C_mul_le _ _).trans hPd,?_ ,(natDegree_C_mul_le _ _).trans hQd,?_ ,?_ ,?_ ,?_⟩
  · rw [show scale=C ((M:ℂ)⁻¹) by rfl,coeff_C_mul,hHc,hgsub,hgden]
    change _ = 1/(180*a^2)
    rw [← hHs]
    simp only [Nat.cast_mul,Nat.cast_ofNat,a,b,div_eq_mul_inv,hi2,hj2]
    ring
  · intro hd
    rw [show scale=C ((M:ℂ)⁻¹) by rfl,coeff_C_mul,hPc,pow_one]
    change _=a
    rw [← hPs hd]
    simp only [a,b,div_eq_mul_inv,hi2,hj2]
    ring
  · rw [show scale=C ((M:ℂ)⁻¹) by rfl,coeff_C_mul,hQc]
    change _=a^2
    rw [← hQs]
    simp only [a,b,div_eq_mul_inv,mul_pow,← inv_pow,← pow_mul]
    ring
  · intro v
    rw [show scale=C ((M:ℂ)⁻¹) by rfl,eval_mul,eval_C,hHe]
    rfl
  · intro v
    rw [show scale=C ((M:ℂ)⁻¹) by rfl,eval_mul,eval_C,hPe]
    simp only [pow_one,sevenAverage]
    rfl
  · intro v
    rw [show scale=C ((M:ℂ)⁻¹) by rfl,eval_mul,eval_C,hQe]
    rfl

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.sevenTraceHead_scalar
#print axioms Conjectures.Erdos.P931.LowerEndpoint.actualSevenTraces
