module
public import Erdos931.Geometry.Comparable.ComparableDoublePoleIdentity

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial LowerEndpoint UpperEndpoint
open scoped BigOperators

/-- The complete sharing between normalized real target sets, stated
on the actual finite root fibres. -/
@[expose] def comparableFibreShare (F G : RatFunc ℂ) (S T : Finset ℝ) : Prop :=
  ∀ v∈T,∀ x∈(G.num-C (v:ℂ)*G.denom).roots,
    ∃ u∈S,x∈(F.num-C (u:ℂ)*F.denom).roots

theorem comparableSquareWindow_of_sharing
    (F G : RatFunc ℂ) (hF : F.denom.natDegree<F.num.natDegree)
    (S T : Finset ℝ) (lo hi v : ℝ) (hv : v∈T)
    (hS : ∀ u∈S,lo≤u^2 ∧ u^2≤hi)
    (hshare : comparableFibreShare F G S T) :
    comparableSquareWindow F G v lo hi := by
  intro x hx
  obtain ⟨u,hu,hxu⟩ := hshare v hv x hx
  let H : InfinityPoleMap ℂ := ⟨F,hF⟩
  have hp : (H.fiberPoly (u:ℂ)).IsRoot x := (mem_roots (H.fiberPoly_ne_zero _)).mp hxu
  have hq := H.fiber_eval_denom_ne_zero (u:ℂ) x hp
  have hval : normalizedMapAt F x=(u:ℂ) := by
    apply (div_eq_iff hq).mpr
    simpa [H,InfinityPoleMap.fiberPoly,IsRoot,sub_eq_zero] using hp
  rw [hval,← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im]
  exact ⟨rfl,(hS u hu).1,(hS u hu).2⟩

/-- Replace the square windows and polar ratios by actual complete
sharing of real grids and conjugation-fixed normalized maps. -/
theorem comparableDoublePole_real_square_identity_and_coefficient
    (F G : RatFunc ℂ) (m : ℕ) (hm : 0<m)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hFM : F.num.natDegree=2*m) (hGM : G.num.natDegree=2*m)
    (hFQ : F.denom.natDegree=m) (hGQ : G.denom.natDegree=m)
    (hFre : conjRat F=F) (hGre : conjRat G=G)
    (S T : Finset ℝ) (r d s t : ℝ)
    (hrd : d^2<r^2) (hs : 0<s) (ht : 0≤t) (hst : t<s)
    (hS : ∀ u∈S,d^2≤u^2 ∧ u^2≤r^2)
    (hT : ∀ u∈T,t^2≤u^2 ∧ u^2≤s^2)
    (hSelS : r∈S ∧ -r∈S ∧ d∈S ∧ -d∈S)
    (hSelT : s∈T ∧ -s∈T ∧ t∈T ∧ -t∈T)
    (hshareFG : comparableFibreShare F G S T)
    (hshareGF : comparableFibreShare G F T S) :
    ∃ a : ℝ,a≠0 ∧ a^2*(s^2-t^2)=r^2-d^2 ∧ F^2=RatFunc.C ((a^2:ℝ):ℂ)*G^2+RatFunc.C ((d^2-a^2*t^2:ℝ):ℂ) := by
  have hF : F.denom.natDegree<F.num.natDegree := by omega
  have hG : G.denom.natDegree<G.num.natDegree := by omega
  have hF0 : F.num≠0 := by intro h; rw [h,natDegree_zero] at hFM; omega
  have hG0 : G.num≠0 := by intro h; rw [h,natDegree_zero] at hGM; omega
  have hFl : F.num.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr hF0
  have hGl : G.num.leadingCoeff≠0 := leadingCoeff_ne_zero.mpr hG0
  have hFc : F.num.coeff 0≠0 := ratFunc_num_constant_ne_zero F hFroots (by omega)
  have hGc : G.num.coeff 0≠0 := ratFunc_num_constant_ne_zero G hGroots (by omega)
  let a := (F.num.leadingCoeff/G.num.leadingCoeff).re
  let b := (F.num.coeff 0/G.num.coeff 0).re
  have hai : (F.num.leadingCoeff/G.num.leadingCoeff).im=0 := by
    simp [Complex.div_im,conjFixed_leading F hFre,conjFixed_leading G hGre]
  have hbi : (F.num.coeff 0/G.num.coeff 0).im=0 := by
    simp [Complex.div_im,(conjFixed_realCoeffs F hFre).1 0,(conjFixed_realCoeffs G hGre).1 0]
  have hac : (a:ℂ)=F.num.leadingCoeff/G.num.leadingCoeff := by
    apply Complex.ext
    · simp [a]
    · simpa only [Complex.ofReal_im] using hai.symm
  have hbc : (b:ℂ)=F.num.coeff 0/G.num.coeff 0 := by
    apply Complex.ext
    · simp [b]
    · simpa only [Complex.ofReal_im] using hbi.symm
  have ha : a≠0 := Complex.ofReal_ne_zero.mp (by rw [hac]; exact div_ne_zero hFl hGl)
  have hb : b≠0 := Complex.ofReal_ne_zero.mp (by rw [hbc]; exact div_ne_zero hFc hGc)
  have har : F.num.leadingCoeff=(a:ℂ)*G.num.leadingCoeff := by rw [hac,div_mul_cancel₀ _ hGl]
  have hbr : F.num.coeff 0=(b:ℂ)*G.num.coeff 0 := by rw [hbc,div_mul_cancel₀ _ hGc]
  have hwF : comparableExtremeWindows F G r d s t := by
    intro v hv
    apply comparableSquareWindow_of_sharing F G hF S T (d^2) (r^2) v _ hS hshareFG
    rcases hv with rfl|rfl|rfl|rfl
    · exact hSelT.1
    · exact hSelT.2.1
    · exact hSelT.2.2.1
    · exact hSelT.2.2.2
  have hwG : comparableExtremeWindows G F s t r d := by
    intro v hv
    apply comparableSquareWindow_of_sharing G F hG T S (t^2) (s^2) v _ hT hshareGF
    rcases hv with rfl|rfl|rfl|rfl
    · exact hSelS.1
    · exact hSelS.2.1
    · exact hSelS.2.2.1
    · exact hSelS.2.2.2
  have hsqt : t^2<s^2 := by nlinarith only [mul_pos (sub_pos.mpr hst) (show 0<s+t by linarith)]
  obtain ⟨_,hsat,houter,hinner⟩ := comparableDoublePole_actual_saturation F G m hm hFroots hGroots hFM hGM hFQ hGQ
    a b r d s t ha hb har hbr hrd hsqt hwF hwG
  exact ⟨a,ha,hsat,comparableDoublePole_square_identity_of_saturation F G m hm hFroots hGroots hFM hGM hFQ hGQ
    a r d s t har hs ht hst hsat houter hinner⟩

theorem comparableDoublePole_real_square_identity
    (F G : RatFunc ℂ) (m : ℕ) (hm : 0<m)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hFM : F.num.natDegree=2*m) (hGM : G.num.natDegree=2*m)
    (hFQ : F.denom.natDegree=m) (hGQ : G.denom.natDegree=m)
    (hFre : conjRat F=F) (hGre : conjRat G=G)
    (S T : Finset ℝ) (r d s t : ℝ)
    (hrd : d^2<r^2) (hs : 0<s) (ht : 0≤t) (hst : t<s)
    (hS : ∀ u∈S,d^2≤u^2 ∧ u^2≤r^2)
    (hT : ∀ u∈T,t^2≤u^2 ∧ u^2≤s^2)
    (hSelS : r∈S ∧ -r∈S ∧ d∈S ∧ -d∈S)
    (hSelT : s∈T ∧ -s∈T ∧ t∈T ∧ -t∈T)
    (hshareFG : comparableFibreShare F G S T)
    (hshareGF : comparableFibreShare G F T S) :
    ∃ a : ℝ,a≠0 ∧ F^2=RatFunc.C ((a^2:ℝ):ℂ)*G^2+RatFunc.C ((d^2-a^2*t^2:ℝ):ℂ) := by
  obtain ⟨a,ha,_,heq⟩ := comparableDoublePole_real_square_identity_and_coefficient F G m hm hFroots hGroots
    hFM hGM hFQ hGQ hFre hGre S T r d s t hrd hs ht hst hS hT hSelS hSelT hshareFG hshareGF
  exact ⟨a,ha,heq⟩

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.comparableSquareWindow_of_sharing
#print axioms Conjectures.Erdos.P931.comparableDoublePole_real_square_identity
#print axioms Conjectures.Erdos.P931.comparableDoublePole_real_square_identity_and_coefficient
