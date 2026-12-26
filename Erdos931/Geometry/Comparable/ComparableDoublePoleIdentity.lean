module
public import Erdos931.Geometry.Comparable.ComparableDoublePoleSaturation

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial LowerEndpoint
open scoped BigOperators

/-- Three distinct finite fibres of a double-pole map with equal pole
order m have at least 4m distinct points, via the actual Wronskian
ramification budget. -/
theorem comparableDoublePole_three_fibres
    (G : RatFunc ℂ) (m : ℕ) (hm : 0<m)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hGM : G.num.natDegree=2*m) (hGQ : G.denom.natDegree=m)
    (S : Finset ℂ) (hS : S.card=3) :
    4*m≤((InfinityPoleMap.mk G (by omega : G.denom.natDegree<G.num.natDegree)).marks S).card := by
  let H : InfinityPoleMap ℂ := ⟨G,by omega⟩
  let P := H.poles
  have hpc : H.poles.card≤1 := by
    have hs : P ⊆ ({0}:Finset ℂ) := by
      intro x hx
      exact Finset.mem_singleton.mpr (hGroots x (Multiset.mem_toFinset.mp hx))
    simpa only [Finset.card_singleton] using Finset.card_le_card hs
  have hb := (H.actual_budget S).2
  change (S.card:ℤ)*(G.num.natDegree:ℤ)-(H.marks S).card ≤
    (G.num.natDegree:ℤ)+((H.poles.card+1:ℕ):ℤ)-2 at hb
  rw [hS,hGM] at hb
  push_cast at hb
  change 4*m≤(H.marks S).card
  omega

/-- Polar-square saturation on the outer and inner fibres implies
the genuine rational-function identity after clearing the common
denominator and comparing degree with the actual three-fibre count. -/
theorem comparableDoublePole_square_identity_of_saturation
    (F G : RatFunc ℂ) (m : ℕ) (hm : 0<m)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hFM : F.num.natDegree=2*m) (hGM : G.num.natDegree=2*m)
    (hFQ : F.denom.natDegree=m) (hGQ : G.denom.natDegree=m)
    (a r d s t : ℝ) (ha : F.num.leadingCoeff=(a:ℂ)*G.num.leadingCoeff)
    (hs : 0<s) (ht : 0≤t) (hst : t<s)
    (hsat : a^2*(s^2-t^2)=r^2-d^2)
    (houter : ∀ v : ℝ, (v=s ∨ v= -s) → ∀ x∈(G.num-C (v:ℂ)*G.denom).roots,
      (normalizedMapAt F x)^2=((r^2:ℝ):ℂ))
    (hinner : ∀ v : ℝ, (v=t ∨ v= -t) → ∀ x∈(G.num-C (v:ℂ)*G.denom).roots,
      (normalizedMapAt F x)^2=((d^2:ℝ):ℂ)) :
    F^2=RatFunc.C ((a^2:ℝ):ℂ)*G^2+RatFunc.C ((d^2-a^2*t^2:ℝ):ℂ) := by
  classical
  let A : ℂ := ((a^2:ℝ):ℂ)
  let B : ℂ := ((d^2-a^2*t^2:ℝ):ℂ)
  let q := F.num^2-C A*G.num^2-C B*X^(2*m)
  have hFden : F.denom=X^m := by rw [ratFunc_denom_eq_X_pow F hFroots,hFQ]
  have hGden : G.denom=X^m := by rw [ratFunc_denom_eq_X_pow G hGroots,hGQ]
  have hF : F.denom.natDegree<F.num.natDegree := by omega
  have hG : G.denom.natDegree<G.num.natDegree := by omega
  have hFdeg : (F.num^2).natDegree=4*m := by rw [natDegree_pow,hFM]; omega
  have hGdeg : (G.num^2).natDegree=4*m := by rw [natDegree_pow,hGM]; omega
  have hqdeg : q.natDegree≤4*m := by
    dsimp only [q]
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact (natDegree_sub_le _ _).trans (max_le hFdeg.le ((natDegree_C_mul_le _ _).trans hGdeg.le))
    · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; omega)
  have hFc : (F.num^2).coeff (4*m)=F.num.leadingCoeff^2 := by
    rw [← hFdeg,coeff_natDegree,leadingCoeff_pow]
  have hGc : (G.num^2).coeff (4*m)=G.num.leadingCoeff^2 := by
    rw [← hGdeg,coeff_natDegree,leadingCoeff_pow]
  have hqc : q.coeff (4*m)=0 := by
    dsimp only [q]
    rw [coeff_sub,coeff_sub,coeff_C_mul,coeff_C_mul,hFc,hGc,
      coeff_X_pow,ite_eq_right (by omega),mul_zero,sub_zero,ha]
    simp [A,mul_pow]
  let H : InfinityPoleMap ℂ := ⟨G,hG⟩
  let S : Finset ℂ := {(s:ℂ),((-s:ℝ):ℂ),(t:ℂ)}
  have hsr : (s:ℂ)≠((-s:ℝ):ℂ) := by exact_mod_cast (show s≠ -s by linarith)
  have hst' : (s:ℂ)≠(t:ℂ) := by exact_mod_cast hst.ne'
  have hnt' : ((-s:ℝ):ℂ)≠(t:ℂ) := by exact_mod_cast (show -s≠t by linarith)
  have hS : S.card=3 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert,Finset.mem_singleton,not_or]; exact ⟨hsr,hst'⟩),
      Finset.card_insert_of_notMem (by simpa only [Finset.mem_singleton] using hnt'),Finset.card_singleton]
  have hcard : 4*m≤(H.marks S).card := comparableDoublePole_three_fibres G m hm hGroots hGM hGQ S hS
  have hEq (v : ℂ) (hv : v∈S) (x : ℂ) (hx : x∈(H.fiberPoly v).roots) :
      (normalizedMapAt F x)^2=A*v^2+B := by
    have hv' : v=(s:ℂ) ∨ v=((-s:ℝ):ℂ) ∨ v=(t:ℂ) := by simpa [S] using hv
    rcases hv' with rfl|rfl|rfl
    · rw [houter s (Or.inl rfl) x hx]
      dsimp [A,B]
      have h : r^2=a^2*s^2+(d^2-a^2*t^2) := by nlinarith only [hsat]
      exact_mod_cast h
    · rw [houter (-s) (Or.inr rfl) x hx]
      dsimp [A,B]
      have h : r^2=a^2*(-s)^2+(d^2-a^2*t^2) := by nlinarith only [hsat]
      exact_mod_cast h
    · rw [hinner t (Or.inl rfl) x hx]
      dsimp [A,B]
      push_cast
      ring
  have hvan (x : ℂ) (hx : x∈H.marks S) : q.eval x=0 := by
    obtain ⟨v,hv,hxr⟩ := Finset.mem_biUnion.mp hx
    have hxroot := Multiset.mem_toFinset.mp hxr
    have hzero := (mem_roots (H.fiberPoly_ne_zero v)).mp hxroot
    have hdne := H.fiber_eval_denom_ne_zero v x hzero
    change G.denom.eval x≠0 at hdne
    have hxne : x≠0 := by
      intro hz
      apply hdne
      simp [hGden,hz,hm.ne']
    have hGval : G.num.eval x=v*x^m := by simpa [InfinityPoleMap.fiberPoly,H,IsRoot,hGden,sub_eq_zero] using hzero
    have hFsq := hEq v hv x hxroot
    change (F.num.eval x/F.denom.eval x)^2=A*v^2+B at hFsq
    rw [hFden,eval_pow,eval_X,div_pow,div_eq_iff (pow_ne_zero _ (pow_ne_zero _ hxne))] at hFsq
    dsimp only [q]
    rw [eval_sub,eval_sub,eval_pow,eval_mul,eval_C,eval_pow,eval_mul,eval_C,eval_pow,eval_X,hFsq,hGval,
      show 2*m=m*2 by omega,pow_mul]
    ring
  have hq0 : q=0 := by
    by_contra hne
    have hqlt : q.natDegree<4*m := by
      by_contra! hn
      have e := le_antisymm hqdeg hn
      rw [← e,coeff_natDegree] at hqc
      exact (leadingCoeff_ne_zero.mpr hne) hqc
    have hsub : H.marks S ⊆ q.roots.toFinset := fun x hx=>
      Multiset.mem_toFinset.mpr ((mem_roots hne).mpr (hvan x hx))
    have hc := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' q))
    omega
  have hp : F.num^2=C A*G.num^2+C B*X^(2*m) := by dsimp only [q] at hq0; linear_combination hq0
  let i : ℂ[X]→+*RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ)
  have hFfrac : F=i F.num/(i X)^m := by rw [← map_pow,← hFden]; exact (RatFunc.num_div_denom F).symm
  have hGfrac : G=i G.num/(i X)^m := by rw [← map_pow,← hGden]; exact (RatFunc.num_div_denom G).symm
  have hX : i X≠0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr X_ne_zero
  have h := congrArg i hp
  simp only [map_add,map_mul,map_pow] at h
  change F^2=RatFunc.C A*G^2+RatFunc.C B
  rw [hFfrac,hGfrac,div_pow,div_pow,← pow_mul]
  change i F.num^2 / i X^(m*2)=i (C A)*(i G.num^2 / i X^(m*2))+i (C B)
  rw [show m*2=2*m by omega]
  field_simp [hX]
  rw [mul_comm (i X ^ (2*m)) (i (C B))]
  exact h

/-- The actual square relation under the marked windows and the two
real polar-ratio identities, combining trace and degree closure. -/
theorem comparableDoublePole_square_identity
    (F G : RatFunc ℂ) (m : ℕ) (hm : 0<m)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hFM : F.num.natDegree=2*m) (hGM : G.num.natDegree=2*m)
    (hFQ : F.denom.natDegree=m) (hGQ : G.denom.natDegree=m)
    (a b r d s t : ℝ) (hapos : a≠0) (hbpos : b≠0)
    (ha : F.num.leadingCoeff=(a:ℂ)*G.num.leadingCoeff)
    (hb : F.num.coeff 0=(b:ℂ)*G.num.coeff 0)
    (hrd : d^2<r^2) (hs : 0<s) (ht : 0≤t) (hst : t<s)
    (hwF : comparableExtremeWindows F G r d s t)
    (hwG : comparableExtremeWindows G F s t r d) :
    F^2=RatFunc.C ((a^2:ℝ):ℂ)*G^2+RatFunc.C ((d^2-a^2*t^2:ℝ):ℂ) := by
  have hsqt : t^2<s^2 := by nlinarith only [mul_pos (sub_pos.mpr hst) (show 0<s+t by linarith)]
  obtain ⟨_,hsat,houter,hinner⟩ := comparableDoublePole_actual_saturation F G m hm hFroots hGroots hFM hGM hFQ hGQ
    a b r d s t hapos hbpos ha hb hrd hsqt hwF hwG
  exact comparableDoublePole_square_identity_of_saturation F G m hm hFroots hGroots hFM hGM hFQ hGQ
    a r d s t ha hs ht hst hsat houter hinner

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.comparableDoublePole_three_fibres
#print axioms Conjectures.Erdos.P931.comparableDoublePole_square_identity_of_saturation
#print axioms Conjectures.Erdos.P931.comparableDoublePole_square_identity
