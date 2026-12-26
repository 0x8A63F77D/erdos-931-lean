module
public import Erdos931.Geometry.Comparable.ComparableDoublePoleCentered
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial LowerEndpoint UpperEndpoint
open scoped BigOperators

/-- After centering, the earlier value is nonnegative and strictly
less than the later value on a genuine nonpolar unbounded set.
This is the only ordered-escape input used below. -/
@[expose] def comparableOrderedEscape (F G : RatFunc ℂ) : Prop :=
  ∀ K : ℝ, ∃ z : ℂ,∃ u v : ℝ,
    0≤u ∧ u<v ∧ K<v ∧ F.denom.eval z≠0 ∧ G.denom.eval z≠0 ∧
    normalizedMapAt F z=(u:ℂ) ∧ normalizedMapAt G z=(v:ℂ)

theorem comparable_eval_mul_denom_ne (z : ℂ) (F G : RatFunc ℂ)
    (hF : F.denom.eval z≠0) (hG : G.denom.eval z≠0) :
    (F*G).denom.eval z≠0 := by
  intro hz
  have he := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (RingHom.id ℂ) z (RatFunc.denom_mul_dvd F G) hz
  rw [eval₂_id,eval_mul] at he
  exact mul_ne_zero hF hG he

/-- A genuine RatFunc square relation gives the ordinary pointwise
relation at any point where both reduced denominators are nonzero. -/
theorem comparableSquare_identity_eval
    (F G : RatFunc ℂ) (A B z : ℂ)
    (he : F^2=RatFunc.C A*G^2+RatFunc.C B)
    (hF : F.denom.eval z≠0) (hG : G.denom.eval z≠0) :
    (normalizedMapAt F z)^2=A*(normalizedMapAt G z)^2+B := by
  let ev := RatFunc.eval (RingHom.id ℂ) z
  have hG2 : (G^2).denom.eval z≠0 := by rw [pow_two]; exact comparable_eval_mul_denom_ne z G G hG hG
  have hA : (RatFunc.C A).denom.eval z≠0 := by simp
  have hB : (RatFunc.C B).denom.eval z≠0 := by simp
  have hAG := comparable_eval_mul_denom_ne z (RatFunc.C A) (G^2) hA hG2
  have evF : ev (F^2)=(ev F)^2 := by
    simp only [ev,pow_two]
    exact RatFunc.eval_mul _ _ hF hF
  have evG : ev (G^2)=(ev G)^2 := by
    simp only [ev,pow_two]
    exact RatFunc.eval_mul _ _ hG hG
  have hh := congrArg ev he
  rw [evF] at hh
  change (ev F)^2=RatFunc.eval (RingHom.id ℂ) z (RatFunc.C A*G^2+RatFunc.C B) at hh
  rw [RatFunc.eval_add _ _ hAG hB,RatFunc.eval_mul _ _ hA hG2,← show ev (G^2)=RatFunc.eval (RingHom.id ℂ) z (G^2) from rfl,evG] at hh
  simp only [RatFunc.eval_C,RingHom.id_apply] at hh
  exact hh

/-- Ordered positive escape forbids a coefficient above one in an
actual affine-square relation. No claim about values outside the
ordered branch is made. -/
theorem comparableSquare_ordered_coefficient (F G : RatFunc ℂ) (A B : ℝ)
    (h : F^2=RatFunc.C (A:ℂ)*G^2+RatFunc.C (B:ℂ))
    (hgo : comparableOrderedEscape F G) : A≤1 := by
  by_contra! hA
  have hAp : 0<A-1 := sub_pos.mpr hA
  obtain ⟨z,u,v,hu,huv,hv,hF,hG,hU,hV⟩ := hgo (max 1 (-B/(A-1)))
  have hv1 : 1<v := (le_max_left _ _).trans_lt hv
  have hv2 : -B<(A-1)*v := by
    have h := (le_max_right (1:ℝ) (-B/(A-1))).trans_lt hv
    simpa only [mul_comm] using (div_lt_iff₀ hAp).mp h
  have hsq : u^2≤v^2 := (sq_le_sq₀ hu (by linarith)).mpr huv.le
  have hvv : v≤v^2 := by nlinarith only [mul_pos (show 0<v by linarith) (sub_pos.mpr hv1)]
  have he := comparableSquare_identity_eval F G (A:ℂ) (B:ℂ) z h hF hG
  rw [hU,hV] at he
  have he' : u^2=A*v^2+B := by exact_mod_cast he
  have hh := mul_le_mul_of_nonneg_left hvv hAp.le
  nlinarith only [he',hsq,hv2,hh]

/-- Equal-degree double-pole comparable-growth exclusion for actual
normalized maps and shared centered unit-step arithmetic grids.
The only branch condition is the explicit ordered nonpolar escape. -/
theorem noComparableDoublePole_centered
    (F G : RatFunc ℂ) (m : ℕ) (hm : 0<m) (k l : ℕ) (hl : 3≤l) (hkl : l≤k)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hFM : F.num.natDegree=2*m) (hGM : G.num.natDegree=2*m)
    (hFQ : F.denom.natDegree=m) (hGQ : G.denom.natDegree=m)
    (hFre : conjRat F=F) (hGre : conjRat G=G)
    (hshareFG : comparableFibreShare F G (comparableCentered k) (comparableCentered l))
    (hshareGF : comparableFibreShare G F (comparableCentered l) (comparableCentered k))
    (hgo : comparableOrderedEscape F G) : False := by
  have hk : 3≤k := hl.trans hkl
  let r := comparableOuter k
  let d := comparableInner k
  let s := comparableOuter l
  let t := comparableInner l
  have hrd : d^2<r^2 := sub_pos.mp (comparableCentered_gap_pos k hk)
  have hst2 : t^2<s^2 := sub_pos.mp (comparableCentered_gap_pos l hl)
  have hs : 0<s := by have := comparableOuter_ge_one l hl; change 1≤s at this; linarith
  have ht : 0≤t := (comparableInner_bound l).1
  have hst : t<s := (sq_lt_sq₀ ht hs.le).mp hst2
  obtain ⟨a,_,hcoef,hID⟩ := comparableDoublePole_real_square_identity_and_coefficient
    F G m hm hFroots hGroots hFM hGM hFQ hGQ hFre hGre
      (comparableCentered k) (comparableCentered l) r d s t hrd hs ht hst
      (comparableCentered_square_bounds k hk) (comparableCentered_square_bounds l hl)
      (comparableCentered_extrema k hk) (comparableCentered_extrema l hl) hshareFG hshareGF
  have hA := comparableSquare_ordered_coefficient F G (a^2) (d^2-a^2*t^2) hID hgo
  have hkl' : k=l := by
    by_contra hn
    have hg := comparableCentered_gap_strict k l hl (by omega)
    change s^2-t^2<r^2-d^2 at hg
    have hle := mul_le_mul_of_nonneg_right hA (sub_pos.mpr hst2).le
    rw [one_mul,hcoef] at hle
    exact (not_le.mpr hg) hle
  have hrs : r=s := by simp [r,s,hkl']
  have hdt : d=t := by simp [d,t,hkl']
  have hAe : a^2=1 := by
    rw [hrs,hdt] at hcoef
    apply mul_right_cancel₀ (sub_pos.mpr hst2).ne'
    rwa [one_mul]
  have hBe : d^2-a^2*t^2=0 := by rw [hdt,hAe,one_mul,sub_self]
  obtain ⟨z,u,v,hu,huv,hv,hF,hG,hU,hV⟩ := hgo 1
  have he := comparableSquare_identity_eval F G ((a^2:ℝ):ℂ) ((d^2-a^2*t^2:ℝ):ℂ) z hID hF hG
  rw [hU,hV,hBe,hAe,Complex.ofReal_one,Complex.ofReal_zero,one_mul,add_zero] at he
  have he' : u^2=v^2 := by exact_mod_cast he
  exact (ne_of_lt ((sq_lt_sq₀ hu (by linarith)).mpr huv)) he'

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.comparableSquare_identity_eval
#print axioms Conjectures.Erdos.P931.comparableSquare_ordered_coefficient
#print axioms Conjectures.Erdos.P931.noComparableDoublePole_centered
