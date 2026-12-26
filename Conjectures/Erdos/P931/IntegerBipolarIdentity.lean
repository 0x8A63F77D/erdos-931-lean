module
public import Conjectures.Erdos.P931.IntegerBipolarSaturation

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial LowerEndpoint
open scoped BigOperators

@[expose] def integerHomogenized (P U : ℂ[X]) (m q : ℕ) : ℂ[X] :=
  ∑ i∈Finset.range (q+1), C (P.coeff i)*U^i*X^(m*(q-i))

theorem integerHomogenized_term_degree
    (P U : ℂ[X]) (m q i : ℕ) (hU : U.natDegree=2*m) (hi : i≤q) :
    (C (P.coeff i)*U^i*X^(m*(q-i))).natDegree ≤ m*(q+i) := by
  calc
    _ ≤ (C (P.coeff i)*U^i).natDegree+(X^(m*(q-i)):ℂ[X]).natDegree :=
      natDegree_mul_le
    _ ≤ (2*m)*i+m*(q-i) := by
      rw [natDegree_X_pow]
      apply Nat.add_le_add_right
      have hpow : (U^i).natDegree ≤ i * U.natDegree := natDegree_pow_le
      rw [hU] at hpow
      exact (natDegree_C_mul_le _ _).trans (hpow.trans (by ring_nf; exact le_rfl))
    _ = m*(q+i) := by
      rw [show 2*m*i=m*i+m*i by ring,← Nat.mul_add,← Nat.mul_add]
      congr 1
      omega

theorem integerHomogenized_degree
    (P U : ℂ[X]) (m q : ℕ) (hU : U.natDegree=2*m) :
    (integerHomogenized P U m q).natDegree≤2*m*q := by
  unfold integerHomogenized
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have hie : i≤q := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  apply (integerHomogenized_term_degree P U m q i hU hie).trans
  rw [show 2*m*q=m*(2*q) by ring]
  exact Nat.mul_le_mul_left m (by omega)

theorem integerHomogenized_top
    (P U : ℂ[X]) (m q : ℕ) (hm : 0<m) (hU : U.natDegree=2*m) :
    (integerHomogenized P U m q).coeff (2*m*q)=P.coeff q*U.leadingCoeff^q := by
  unfold integerHomogenized
  rw [finsetSum_coeff,Finset.sum_eq_single_of_mem q (Finset.mem_range.mpr (by omega))]
  · rw [Nat.sub_self,mul_zero,pow_zero,mul_one,coeff_C_mul,
        show 2*m*q=q*U.natDegree by rw [hU]; ring,coeff_pow_mul_natDegree]
  · intro i hi hne
    have hie : i≤q := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hlt : m*(q+i)<2*m*q := by
      rw [show 2*m*q=m*(2*q) by ring]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hm
    exact coeff_eq_zero_of_natDegree_lt ((integerHomogenized_term_degree P U m q i hU hie).trans_lt hlt)

theorem integerHomogenized_eval
    (P U : ℂ[X]) (m q : ℕ) (hP : P.natDegree≤q)
    (a : ℂ) (ha : a≠0) :
    (integerHomogenized P U m q).eval a=P.eval (U.eval a/a^m)*a^(m*q) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP)]
  unfold integerHomogenized
  simp only [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hie : i≤q := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have he : a^(m*q)=a^(m*i)*a^(m*(q-i)) := by
    rw [← pow_add,← Nat.mul_add,Nat.add_sub_cancel' hie]
  rw [div_pow,← pow_mul,he]
  have hne : a^(m*i)≠0 := pow_ne_zero _ ha
  field_simp [hne]

/-- After clearing the actual denominator, three saturated late
fibres force the entire polynomial numerator identity. -/
theorem integerBipolar_numerator_identity
    (F G : RatFunc ℂ) (P : ℂ[X]) (m d l : ℕ)
    (hm : 0<m) (hd : 0<d) (hl : 3≤l)
    (hFr : ∀ a∈F.denom.roots,a=0) (hGr : ∀ a∈G.denom.roots,a=0)
    (hFM : F.num.natDegree=2*m) (hGM : G.num.natDegree=2*m*d)
    (hFQ : F.denom.natDegree=m) (hGQ : G.denom.natDegree=m*d)
    (hP : P.natDegree≤2*d)
    (a : ℝ) (ha : G.num.leadingCoeff=(a:ℂ)*F.num.leadingCoeff^d)
    (hPc : P.coeff (2*d)=((a^2:ℝ):ℂ))
    (hpoint : ∀ v : ℝ,(v=comparableOuter l ∨ v= -comparableOuter l ∨ v=comparableInner l) →
        ∀ x∈(G.num-C (v:ℂ)*G.denom).roots,P.eval (normalizedMapAt F x)=(v:ℂ)^2) :
    integerHomogenized P F.num m (2*d)=G.num^2 := by
  classical
  let q := 2*d
  let s := comparableOuter l
  let t := comparableInner l
  let N := integerHomogenized P F.num m q-G.num^2
  have hFden : F.denom=X^m := by rw [ratFunc_denom_eq_X_pow F hFr,hFQ]
  have hGden : G.denom=X^(m*d) := by rw [ratFunc_denom_eq_X_pow G hGr,hGQ]
  have hG : G.denom.natDegree<G.num.natDegree := by rw [hGQ,hGM]; nlinarith
  have hNdeg : N.natDegree≤2*G.num.natDegree := by
    change (integerHomogenized P F.num m q-G.num^2).natDegree≤2*G.num.natDegree
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply (integerHomogenized_degree P F.num m q hFM).trans
      rw [hGM]; dsimp [q]; ring_nf; exact le_rfl
    · exact natDegree_pow_le
  have hNc : N.coeff (2*G.num.natDegree)=0 := by
    dsimp only [N]
    rw [coeff_sub,coeff_pow_mul_natDegree,show 2*G.num.natDegree=2*m*q by rw [hGM]; dsimp [q]; ring,
        integerHomogenized_top P F.num m q hm hFM]
    change P.coeff (2*d)*F.num.leadingCoeff^(2*d)-G.num.leadingCoeff^2=0
    rw [hPc,ha,mul_pow,← pow_mul,Complex.ofReal_pow,show d*2=2*d by omega]
    ring
  let H : InfinityPoleMap ℂ := ⟨G,hG⟩
  let V : Finset ℂ := {(s:ℂ),((-s:ℝ):ℂ),(t:ℂ)}
  have hs : 0<s := by dsimp [s]; linarith only [comparableOuter_ge_one l hl]
  have ht : 0≤t := (comparableInner_bound l).1
  have hst : t<s := by
    by_contra! hn
    have h := (sq_le_sq₀ hs.le ht).mpr hn
    have hgap : 0<s^2-t^2 := comparableCentered_gap_pos l hl
    linarith only [h,hgap]
  have hsr : (s:ℂ)≠((-s:ℝ):ℂ) := by exact_mod_cast (show s≠ -s by linarith)
  have hst' : (s:ℂ)≠(t:ℂ) := by exact_mod_cast hst.ne'
  have hnt' : ((-s:ℝ):ℂ)≠(t:ℂ) := by exact_mod_cast (show -s≠t by linarith)
  have hVc : V.card=3 := by
    dsimp only [V]
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; exact ⟨hsr,hst'⟩),
      Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using hnt'),Finset.card_singleton]
  have hcard : 4*(m*d)≤(H.marks V).card :=
    comparableDoublePole_three_fibres G (m*d) (Nat.mul_pos hm hd) hGr
      (by rw [hGM]; ring) hGQ V hVc
  have hvan (x : ℂ) (hx : x∈H.marks V) : N.eval x=0 := by
    obtain ⟨v,hv,hxr⟩ := Finset.mem_biUnion.mp hx
    have hxroot := Multiset.mem_toFinset.mp hxr
    have hz := (mem_roots (H.fiberPoly_ne_zero v)).mp hxroot
    have hdne := H.fiber_eval_denom_ne_zero v x hz
    change G.denom.eval x≠0 at hdne
    have hxne : x≠0 := by
      intro hx0
      apply hdne
      simp [hGden,hx0,(Nat.mul_pos hm hd).ne']
    have hGval : G.num.eval x=v*x^(m*d) := by
      simpa [InfinityPoleMap.fiberPoly,H,IsRoot,hGden,sub_eq_zero] using hz
    have hv' : v=(s:ℂ) ∨ v=((-s:ℝ):ℂ) ∨ v=(t:ℂ) := by simpa [V] using hv
    have hPval : P.eval (normalizedMapAt F x)=v^2 := by
      rcases hv' with rfl|rfl|rfl
      · exact hpoint s (Or.inl rfl) x hxroot
      · exact hpoint (-s) (Or.inr (Or.inl rfl)) x hxroot
      · exact hpoint t (Or.inr (Or.inr rfl)) x hxroot
    dsimp only [N]
    rw [eval_sub,integerHomogenized_eval P F.num m q hP x hxne,eval_pow,hGval]
    change P.eval (F.num.eval x/x^m)*x^(m*q)-(v*x^(m*d))^2=0
    rw [show F.num.eval x/x^m=normalizedMapAt F x by rw [normalizedMapAt,hFden,eval_pow,eval_X],hPval,mul_pow,← pow_mul]
    have he : m*q=m*d*2 := by dsimp [q]; ring
    rw [he,sub_self]
  have hzero : N=0 := by
    by_contra hn
    have hlt : N.natDegree<2*G.num.natDegree := by
      by_contra! hle
      have he := le_antisymm hNdeg hle
      rw [← he,coeff_natDegree] at hNc
      exact (leadingCoeff_ne_zero.mpr hn) hNc
    have hsub : H.marks V ⊆ N.roots.toFinset := fun x hx=>Multiset.mem_toFinset.mpr ((mem_roots hn).mpr (hvan x hx))
    have hc := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' N))
    rw [hGM,show 2*(2*m*d)=4*(m*d) by ring] at hlt
    omega
  exact sub_eq_zero.mp hzero

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.integerHomogenized_degree
#print axioms Conjectures.Erdos.P931.integerHomogenized_top
#print axioms Conjectures.Erdos.P931.integerHomogenized_eval
#print axioms Conjectures.Erdos.P931.integerBipolar_numerator_identity
