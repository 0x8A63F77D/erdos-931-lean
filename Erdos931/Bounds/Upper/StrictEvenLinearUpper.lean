module
public import Erdos931.Geometry.Strict.StrictEvenLinearScalar
public import Erdos931.Geometry.Strict.StrictEvenLinearBoxRank
public import Erdos931.Geometry.Strict.StrictEvenLinearShift

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem strictEven_three_divides (k l M D : ℕ) (A : StrictFactorRing K)
    (hA : Irreducible A)
    (hn : ∀ h : K,h≠0→¬Associated (strictFactorShift h A) A)
    (hcommon : ∀ p : strictEvenSpace (K:=K) k l M D 0,
      A∣strictRectTwistedRow k p.val)
    (p : strictEvenSpace (K:=K) k l M D 3) :
    strictThreeShifts (strictReflectedFactor A)∣strictRectTwistedRow k p.val := by
  let B := strictReflectedFactor A
  have hdiv (p : strictEvenSpace (K:=K) k l M D 0) : B∣strictRectTwistedRow k p.val :=
    strictReflectedFactor_dvd hA (hcommon p) (strictEvenTwistedRow_reflect k l M D 0 p)
  have hp0 : B∣strictRectTwistedRow k p.val := hdiv
    ⟨p.val,strictAPKernel_cap_mono k l _ _ (fun i=>Nat.sub_le_sub_left (by decide : 0≤3) _) p.property⟩
  have hS (h : K) (hh : h=2∨h= -2) :
      strictFactorShift (-h) B∣strictRectTwistedRow k p.val := by
    obtain ⟨q,b,hb,hq⟩ := strictEvenShift_mem k l M D p h hh
    have hd := hdiv q
    rw [hq] at hd
    exact strictFactor_divides_translate _ _ h b hb hp0 hd
  have h1 := hS 2 (Or.inl rfl)
  have h2 : strictFactorShift (2:K) B∣strictRectTwistedRow k p.val := by
    simpa only [neg_neg] using hS (-2) (Or.inr rfl)
  have ha : IsRelPrime (strictFactorShift (-2:K) B) B := by
    have hh := strictReflectedFactor_shift_relPrime hA hn (a:=(-2:K)) (b:=0) (by norm_num)
    simpa only [strictFactorShift_zero] using hh
  have hb : IsRelPrime (strictFactorShift (-2:K) B) (strictFactorShift (2:K) B) :=
    strictReflectedFactor_shift_relPrime hA hn (by norm_num)
  have hc : IsRelPrime B (strictFactorShift (2:K) B) := by
    have hh := strictReflectedFactor_shift_relPrime hA hn (a:=(0:K)) (b:=2) (by norm_num)
    simpa only [strictFactorShift_zero] using hh
  exact (hb.mul_left hc).mul_dvd (ha.mul_dvd h1 hp0) h2

omit [CharZero K] in
theorem strictEven_loss_of_rank (k l M D j r : ℕ)
    (hr : Module.finrank (RatFunc K) (strictRows_ratSpan
      (strictEvenSpace (K:=K) k l M D j))≤r) :
    Module.finrank K (strictEvenSpace (K:=K) k l M D j)≤
      Module.finrank K (strictEvenSpace (K:=K) k l M D (j+1))+r := by
  let d := fun i=>strictEvenCap k l M D i-j
  let N := strictEvenSpace (K:=K) k l M D j
  let T := strictEvenSpace (K:=K) k l M D (j+1)
  have hNT : T≤N := strictAPKernel_cap_mono k l _ _ (fun i=>Nat.sub_le_sub_left (by omega) _)
  have hcap : N≤strictRows_cap d := fun _ hp=>hp.1
  let : FiniteDimensional K (strictRows_cap (K:=K) d) := strictRows_cap_finite d
  let : FiniteDimensional K N := Submodule.finiteDimensional_of_le hcap
  have hL := strictRows_filtration_loss d N hcap
  have hker : LinearMap.ker ((strictRows_top d).comp N.subtype)=T.comap N.subtype := by
    ext p
    change strictRows_top d p.val=0 ↔ p.val∈T
    rw [strictRows_cap_next d p.val p.property.1]
    constructor
    · intro he
      exact ⟨fun i u hu=>he i u (by dsimp [d] at *; omega),p.property.2⟩
    · intro he i u hu
      exact he.1 i u (by dsimp [d] at *; omega)
  rw [hker, (Submodule.comapSubtypeEquivOfLe hNT).finrank_eq] at hL
  exact hL.trans (Nat.add_le_add_left hr _)

/-- Actual three-shift degree obstruction and reflected quotient
rank force the even cubic kernel dimension below its true surplus. -/
theorem strictEven_factor_upper (k l M D : ℕ) (hk : 25≤k) (hl : l=6∨l=8) (hM : 0<M)
    (A : StrictFactorRing K) (hA : Irreducible A)
    (hn : ∀ h : K,h≠0→¬Associated (strictFactorShift h A) A)
    (hcommon : ∀ p : strictEvenSpace (K:=K) k l M D 0,
      A∣strictRectTwistedRow k p.val)
    (hY : 1≤strictFactorYDegree (strictReflectedFactor A))
    (hT : 1≤(strictReflectedFactor A).natDegree)
    (h11 : strictFactorYDegree (strictReflectedFactor A)≠1∨(strictReflectedFactor A).natDegree≠1) :
    False := by
  let B := strictReflectedFactor A
  let N := fun j=>strictEvenSpace (K:=K) k l M D j
  have hB : B≠0 := strictReflectedFactor_nonzero hA.ne_zero
  have hl6 : 6≤l := by omega
  have hl8 : l≤8 := by omega
  let r := if l=6 then 3 else 6
  have hlo : 3*r<Module.finrank K (N 0) := by
    rcases hl with rfl|rfl
    · exact strictEvenSpace_lower_six k M D hk hM
    · exact strictEvenSpace_lower_eight k M D hk hM
  have hpB (j : ℕ) (p : N j) : B∣strictRectTwistedRow k p.val := by
    let p0 : N 0 := ⟨p.val,strictAPKernel_cap_mono k l _ _
      (fun i=>Nat.sub_le_sub_left (show 0≤j by omega) _) p.property⟩
    exact strictReflectedFactor_dvd hA (hcommon p0) (strictEvenTwistedRow_reflect k l M D j p)
  have hNb : N 3=⊥ := by
    apply le_antisymm _ bot_le
    intro p hp
    change p=0
    by_contra hn'
    let p3 : N 3 := ⟨p,hp⟩
    let P := strictRectTwistedRow k p
    have hP : P≠0 := strictRectTwistedRow_nonzero k p hn'
    have hd := strictEven_three_divides k l M D A hA hn hcommon p3
    change strictThreeShifts B∣P at hd
    obtain ⟨U,hU⟩ := hd
    have hUn : U≠0 := by intro hz; exact hP (by rw [hU,hz,mul_zero])
    have hb := strictThreeShifts_degree B hB
    have hpdeg := strictRectTwistedRow_degree k p
    change P.natDegree≤3 ∧ strictFactorYDegree P≤l-2-1 at hpdeg
    rw [hU,natDegree_mul (strictThreeShifts_nonzero B hB) hUn,hb.2,
      strictFactorYDegree_mul _ U (strictThreeShifts_nonzero B hB) hUn,hb.1] at hpdeg
    change 1≤strictFactorYDegree B at hY
    change 1≤B.natDegree at hT
    change strictFactorYDegree B≠1∨B.natDegree≠1 at h11
    omega
  have hNdim : 0<Module.finrank K (N 0) := by omega
  have hex : ∃ p : N 0,p.val≠0 := by
    by_contra! hz
    have hbot : N 0=⊥ := by
      apply le_antisymm _ bot_le
      intro p hp
      change p=0
      exact hz ⟨p,hp⟩
    rw [hbot,finrank_bot] at hNdim
    omega
  obtain ⟨p,hp⟩ := hex
  have hBdeg : strictFactorYDegree B≤l-2-1 ∧ B.natDegree≤3 := by
    have h := hpB 0 p
    obtain ⟨U,hU⟩ := h
    have hp0 := strictRectTwistedRow_nonzero k p.val hp
    have hUn : U≠0 := by intro hz; exact hp0 (by rw [hU,hz,mul_zero])
    have hd := strictRectTwistedRow_degree k p.val
    rw [hU,natDegree_mul hB hUn,strictFactorYDegree_mul _ _ hB hUn] at hd
    omega
  obtain ⟨ε,hε,hpar⟩ := strictReflectedFactor_parity A hA.ne_zero
  have hrank (j : ℕ) : Module.finrank (RatFunc K) (strictRows_ratSpan (N j))≤r := by
    have he : ∃ e : ℕ,e≤1 ∧ ε=(-1:RatFunc K)^e := by
      rcases hε with h|h
      · exact ⟨0,by decide,by simp [h]⟩
      · exact ⟨1,by decide,by simp [h]⟩
    obtain ⟨e,he,hee⟩ := he
    rw [hee] at hpar
    have hu := strictEven_reflected_rank k (l-2) (by omega) (by omega) (N j)
      B hB (hpB j) (strictEvenTwistedRow_reflect k l M D j)
      e he hpar hBdeg.1 hBdeg.2
    apply hu.trans
    change ((l-2-1-strictFactorYDegree B+1)*(3-B.natDegree+1)+1)/2≤r
    change 1≤strictFactorYDegree B at hY
    change 1≤B.natDegree at hT
    change strictFactorYDegree B≠1∨B.natDegree≠1 at h11
    rcases hl with rfl|rfl
    · have ha : strictFactorYDegree B≤3 := by exact hBdeg.1
      have hd : B.natDegree≤3 := hBdeg.2
      interval_cases strictFactorYDegree B <;> interval_cases B.natDegree <;> simp_all [r]
    · have ha : strictFactorYDegree B≤5 := by exact hBdeg.1
      have hd : B.natDegree≤3 := hBdeg.2
      interval_cases strictFactorYDegree B <;> interval_cases B.natDegree <;> simp_all [r]
  have h1 := strictEven_loss_of_rank k l M D 0 r (hrank 0)
  have h2 := strictEven_loss_of_rank k l M D 1 r (hrank 1)
  have h3 := strictEven_loss_of_rank k l M D 2 r (hrank 2)
  have hz : Module.finrank K (N 3)=0 := by rw [hNb,finrank_bot]
  change Module.finrank K (N 0)≤Module.finrank K (N 1)+r at h1
  change Module.finrank K (N 1)≤Module.finrank K (N 2)+r at h2
  change Module.finrank K (N 2)≤Module.finrank K (N 3)+r at h3
  omega

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictEven_three_divides
#print axioms Conjectures.Erdos.P931.strictEven_loss_of_rank
#print axioms Conjectures.Erdos.P931.strictEven_factor_upper
