module
public import Conjectures.Erdos.P931.StrictLateFourFactorUpper

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem strictFactorDegreeBox_rank_nonfill (a d : ℕ) (ha : 1≤a) (hA : a≤3)
    (hd : 1≤d) (hD : d≤6) (h : 2≤a∨3≤d) :
    (((3-a)+1)*((6-d)+1)+1)/2≤6 := by
  interval_cases a <;> interval_cases d <;> simp_all

omit [CharZero K] [DecidableEq K] in
/-- If a nonzero row is divisible by the three shifted products, the
product must fit inside its exact (3,6) bidegree rectangle. -/
theorem strictLateFour_three_fit (k : ℕ) (B : StrictFactorRing K) (hB : B≠0)
    (p : Fin 14→K[X]) (hp : p≠0)
    (hd : strictThreeShifts B∣strictLateFourTwistedFactorRow k p) :
    3*strictFactorYDegree B≤3 ∧ 3*B.natDegree≤6 := by
  have hq := strictLateFourTwistedFactorRow_nonzero k p hp
  have hdeg := strictThreeShifts_degree B hB
  have hb := strictLateFourTwistedFactorRow_bidegree k p
  have hy := natDegree_le_of_dvd (map_dvd Bivariate.swap.toRingHom hd)
    ((map_ne_zero_iff _ Bivariate.swap.injective).mpr hq)
  change strictFactorYDegree (strictThreeShifts B)≤strictFactorYDegree (strictLateFourTwistedFactorRow k p) at hy
  have ht := natDegree_le_of_dvd hd hq
  omega

/-- Four distinct shift factors imply U13 vanishes when B has
bidegree exactly (1,2). -/
theorem strictLateFour_U13_zero (k M D : ℕ) (A : StrictFactorRing K)
    (hc : Irreducible A)
    (hn : ∀ h : K,h≠0→¬Associated (strictFactorShift h A) A)
    (ha : strictFactorYDegree (strictReflectedFactor A)=1)
    (hd : (strictReflectedFactor A).natDegree=2)
    (hN7 : ∀ p : strictLateFourN (K:=K) k M D 7,
      strictThreeShifts (strictReflectedFactor A)∣strictLateFourTwistedFactorRow k p.val)
    (htransport : strictLateFourShiftTransport (K:=K) k M D) :
    strictLateFourU (K:=K) k M D 13=⊥ := by
  let B := strictReflectedFactor A
  let P3 := strictThreeShifts B
  have hBn : B≠0 := strictReflectedFactor_nonzero hc.ne_zero
  change strictFactorYDegree B=1 at ha
  change B.natDegree=2 at hd
  apply le_antisymm _ bot_le
  intro q hq
  by_contra hne
  have hqne : q≠0 := fun hh=>hne (by rw [hh]; exact Submodule.zero_mem _)
  let P := strictLateFourTwistedFactorRow k q
  have hPn : P≠0 := strictLateFourTwistedFactorRow_nonzero k q hqne
  have hN13 : q∈strictLateFourN (K:=K) k M D 13 := ⟨hq.1,hq.2.1⟩
  have hp3 : P3∣P := hN7 ⟨q,strictLateFourN_mono k M D 7 13 (by decide) hN13⟩
  obtain ⟨r,b,hbn,hr⟩ := htransport.2 7 ⟨q,hq⟩ 2 (Or.inl rfl)
  have hrd := hN7 r
  rw [hr] at hrd
  have hshift : strictFactorShift (-2:K) P3∣P :=
    strictFactor_divides_translate P3 P 2 b hbn hp3 hrd
  have h4 : strictFactorShift (-4:K) B∣P := by
    change strictFactorShift (-2:K) (strictThreeShifts B)∣P at hshift
    unfold strictThreeShifts at hshift
    rw [map_mul,map_mul,strictFactorShift_add,strictFactorShift_add,show (-2:K)+(-2)= -4 by ring,
      neg_add_cancel,strictFactorShift_zero] at hshift
    exact (dvd_mul_right (strictFactorShift (-4:K) B) (strictFactorShift (-2:K) B)).trans
      ((dvd_mul_right _ B).trans hshift)
  have h2 : strictFactorShift (2:K) B∣P := (dvd_mul_left (strictFactorShift (2:K) B) (strictFactorShift (-2:K) B*B)).trans hp3
  have hm2 : strictFactorShift (-2:K) B∣P := (dvd_mul_right (strictFactorShift (-2:K) B) B).trans ((dvd_mul_right _ (strictFactorShift (2:K) B)).trans hp3)
  have h0 : B∣P := (dvd_mul_left B (strictFactorShift (-2:K) B)).trans ((dvd_mul_right _ (strictFactorShift (2:K) B)).trans hp3)
  let S : Finset K := {-4,-2,0,2}
  have hcard : S.card=4 := by
    unfold S
    rw [Finset.card_insert_of_notMem (by norm_num),Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num),Finset.card_singleton]
  have hS : ∀ h∈S,strictFactorShift h B∣P := by
    intro h hh
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with rfl|rfl|rfl|rfl
    · exact h4
    · exact hm2
    · rwa [strictFactorShift_zero]
    · exact h2
  have hprod := strictReflectedFactor_shift_prod_dvd A P hc hn S hS
  have hf := strictFactorShift_product_degree B P hBn hPn S hprod
  have hb := strictLateFourTwistedFactorRow_bidegree k q
  change strictFactorYDegree P≤3 ∧ P.natDegree≤6 at hb
  rw [hcard,ha,hd] at hf
  omega

/-- All of the scalar upper proof, with only one actual irreducible
factor, its exact mixed bidegree exclusion, and the real shift
transport as inputs. No rank/zero-space assumptions remain. -/
theorem strictLateFour_factor_upper (k M D : ℕ) (A : StrictFactorRing K)
    (hc : Irreducible A)
    (hn : ∀ h : K,h≠0→¬Associated (strictFactorShift h A) A)
    (hcommon : ∀ p : strictLateFourN (K:=K) k M D 0,
      A∣strictLateFourTwistedFactorRow k p.val)
    (hY : 1≤strictFactorYDegree (strictReflectedFactor A))
    (hT : 1≤(strictReflectedFactor A).natDegree)
    (h11 : strictFactorYDegree (strictReflectedFactor A)≠1∨(strictReflectedFactor A).natDegree≠1)
    (htransport : strictLateFourShiftTransport (K:=K) k M D)
    (hM : 0<M) (hk : 25≤k) (hhi : 3*D<k*M) : False := by
  let B := strictReflectedFactor A
  have hBn : B≠0 := strictReflectedFactor_nonzero hc.ne_zero
  have hdiv (p : strictLateFourN (K:=K) k M D 0) : B∣strictLateFourTwistedFactorRow k p.val :=
    strictReflectedFactor_dvd hc (hcommon p) (strictLateFourTwistedFactorRow_reflect k p.val)
  have hlo : 60≤Module.finrank K (strictLateFourN (K:=K) k M D 0) := by
    simpa only [strictLateFourN,Nat.sub_zero] using strictLateFourDoubleSpace_lower (K:=K) k M D hM hk hhi
  have hnN : Nontrivial (strictLateFourN (K:=K) k M D 0) := by
    by_contra! h
    have hh : Module.finrank K (strictLateFourN (K:=K) k M D 0)=0 :=
      Module.finrank_zero_of_subsingleton
    omega
  let _ : Nontrivial (strictLateFourN (K:=K) k M D 0) := hnN
  obtain ⟨p,hp0⟩ := exists_ne (0:strictLateFourN (K:=K) k M D 0)
  have hp0' : p.val≠0 := by intro h; exact hp0 (Subtype.ext h)
  have hpne := strictLateFourTwistedFactorRow_nonzero k p.val hp0'
  have hb := strictLateFourTwistedFactorRow_bidegree k p.val
  have hA : strictFactorYDegree B≤3 := by
    have hh := natDegree_le_of_dvd (map_dvd Bivariate.swap.toRingHom (hdiv p))
      ((map_ne_zero_iff _ Bivariate.swap.injective).mpr hpne)
    exact hh.trans hb.1
  have hD : B.natDegree≤6 := (natDegree_le_of_dvd (hdiv p) hpne).trans hb.2
  obtain ⟨ε,hε,hpar⟩ := strictReflectedFactor_parity A hc.ne_zero
  have hpar' : ∃ e : ℕ,e≤1 ∧ strictFactorReflect B=C (C ((-1:RatFunc K)^e))*B := by
    rcases hε with h|h
    · exact ⟨0,by decide,by simpa [h] using hpar⟩
    · exact ⟨1,by decide,by simpa [h] using hpar⟩
  obtain ⟨e,he,hBpar⟩ := hpar'
  have hrank := strictLateFour_reflected_rank k (strictLateFourN (K:=K) k M D 0) B hBn hdiv
    e he hBpar hA hD
  obtain ⟨hN7,hU6⟩ := strictLateFour_three_dvd k M D A hc hn hcommon htransport
  by_cases hcase : 2≤strictFactorYDegree B∨3≤B.natDegree
  · have hRank6 := hrank.trans (strictFactorDegreeBox_rank_nonfill _ _ hY hA hT hD hcase)
    have hzero : strictLateFourN (K:=K) k M D 7=⊥ := by
      apply le_antisymm _ bot_le
      intro q hq
      by_contra hne
      have hqne : q≠0 := fun hh=>hne (by rw [hh]; exact Submodule.zero_mem _)
      have hfit := strictLateFour_three_fit k B hBn q hqne (hN7 ⟨q,hq⟩)
      omega
    have hupper := strictLateFour_upper_nonfilling (K:=K) k M D hRank6 hzero
    omega
  · change 1≤strictFactorYDegree B at hY
    change 1≤B.natDegree at hT
    change strictFactorYDegree B≠1∨B.natDegree≠1 at h11
    have ha : strictFactorYDegree B=1 := by omega
    have hd : B.natDegree=2 := by omega
    have hRank8 : Module.finrank (RatFunc K) (strictRows_ratSpan (strictLateFourN (K:=K) k M D 0))≤8 := by
      rw [ha,hd] at hrank
      exact hrank
    let P3 := strictThreeShifts B
    have hP3n : P3≠0 := strictThreeShifts_nonzero B hBn
    have hP3d := strictThreeShifts_degree B hBn
    rw [ha,hd] at hP3d
    have hP3Y : strictFactorYDegree P3=3 := hP3d.1
    have hP3T : P3.natDegree=6 := hP3d.2
    have hP3par := strictThreeShifts_parity B ((-1:RatFunc K)^e)
      (by interval_cases e <;> simp) hBpar
    have hRank1 := strictLateFour_reflected_rank k (strictLateFourU (K:=K) k M D 6) P3 hP3n
      hU6 e he hP3par hP3Y.le hP3T.le
    rw [hP3Y,hP3T] at hRank1
    have hzero := strictLateFour_U13_zero k M D A hc hn ha hd hN7 htransport
    have hupper := strictLateFour_upper_filling (K:=K) k M D hRank8 hRank1 hzero
    omega

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictFactorDegreeBox_rank_nonfill
#print axioms Conjectures.Erdos.P931.strictLateFour_three_fit
#print axioms Conjectures.Erdos.P931.strictLateFour_factor_upper

#print axioms Conjectures.Erdos.P931.strictLateFour_U13_zero
