module
public import Erdos931.Geometry.Comparable.ComparableDoublePoleTrace

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial LowerEndpoint
open scoped BigOperators

/-- The reciprocal square-trace coefficients have product at least one;
two reciprocal upper bounds force product one and equal polar squares. -/
theorem comparableSquare_coefficients_saturated
    (a b x y : ℝ) (ha : a≠0) (hb : b≠0) (_hx : 0<x) (hy : 0<y)
    (hA : ((a^2+b^2)/2)*y≤x)
    (hB : ((a⁻¹^2+b⁻¹^2)/2)*x≤y) :
    a^2=b^2 ∧ ((a^2+b^2)/2)*y=x := by
  let A := (a^2+b^2)/2
  let B := (a⁻¹^2+b⁻¹^2)/2
  have hAp : 0<A := by dsimp [A]; positivity
  have hBp : 0<B := by dsimp [B]; positivity
  have hP : 0<a^2*b^2 := mul_pos (sq_pos_of_ne_zero ha) (sq_pos_of_ne_zero hb)
  have hABle : A*B≤1 := by
    apply le_of_mul_le_mul_right _ hy
    calc
      A*B*y = B*(A*y) := by ring
      _≤B*x := mul_le_mul_of_nonneg_left hA hBp.le
      _≤y := hB
      _=1*y := by ring
  have hrel : B*(a^2*b^2)=A := by
    dsimp only [A,B]
    field_simp [ha,hb]; ring
  have hABrel : (A*B)*(a^2*b^2)=A^2 := by rw [mul_assoc,hrel,pow_two]
  have hABge : 1≤A*B := by
    apply le_of_mul_le_mul_right _ hP
    rw [hABrel,one_mul]
    dsimp only [A]
    nlinarith only [sq_nonneg (a^2-b^2)]
  have hAB : A*B=1 := le_antisymm hABle hABge
  rw [hAB,one_mul] at hABrel
  have hz : (a^2-b^2)^2=0 := by dsimp only [A] at hABrel; nlinarith only [hABrel]
  have hsq : a^2=b^2 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
  constructor
  · exact hsq
  · apply le_antisymm hA
    calc
      x = (A*B)*x := by rw [hAB,one_mul]
      _ = A*(B*x) := by ring
      _≤A*y := mul_le_mul_of_nonneg_left hB hAp.le

/-- The four symmetric marked-level windows in one direction. -/
@[expose] def comparableExtremeWindows (F G : RatFunc ℂ) (r d s t : ℝ) : Prop :=
  ∀ v : ℝ, (v=s ∨ v= -s ∨ v=t ∨ v= -t) →
    comparableSquareWindow F G v (d^2) (r^2)

/-- Apply the reciprocal saturation argument to actual double-pole
trace polynomials, then to each individual positive-weight root. -/
theorem comparableDoublePole_actual_saturation
    (F G : RatFunc ℂ) (m : ℕ) (hm : 0<m)
    (hFroots : ∀ a∈F.denom.roots,a=0)
    (hGroots : ∀ a∈G.denom.roots,a=0)
    (hFM : F.num.natDegree=2*m) (hGM : G.num.natDegree=2*m)
    (hFQ : F.denom.natDegree=m) (hGQ : G.denom.natDegree=m)
    (a b r d s t : ℝ) (hapos : a≠0) (hbpos : b≠0)
    (ha : F.num.leadingCoeff=(a:ℂ)*G.num.leadingCoeff)
    (hb : F.num.coeff 0=(b:ℂ)*G.num.coeff 0)
    (hrd : d^2<r^2) (hst : t^2<s^2)
    (hwF : comparableExtremeWindows F G r d s t)
    (hwG : comparableExtremeWindows G F s t r d) :
    a^2=b^2 ∧ a^2*(s^2-t^2)=r^2-d^2 ∧
    (∀ v : ℝ, (v=s ∨ v= -s) → ∀ x∈(G.num-C (v:ℂ)*G.denom).roots,
      (normalizedMapAt F x)^2=((r^2:ℝ):ℂ)) ∧
    (∀ v : ℝ, (v=t ∨ v= -t) → ∀ x∈(G.num-C (v:ℂ)*G.denom).roots,
      (normalizedMapAt F x)^2=((d^2:ℝ):ℂ)) := by
  have hF : F.denom.natDegree<F.num.natDegree := by omega
  have hG : G.denom.natDegree<G.num.natDegree := by omega
  have ha' : G.num.leadingCoeff=((a⁻¹:ℝ):ℂ)*F.num.leadingCoeff := by
    rw [ha,Complex.ofReal_inv,← mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hapos),one_mul]
  have hb' : G.num.coeff 0=((b⁻¹:ℝ):ℂ)*F.num.coeff 0 := by
    rw [hb,Complex.ofReal_inv,← mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hbpos),one_mul]
  obtain ⟨B,C₀,hT⟩ := comparableDoublePole_squareTrace F G m hm hFroots hGroots hFM hGM hFQ hGQ a b ha hb
  obtain ⟨B',C₀',hT'⟩ := comparableDoublePole_squareTrace G F m hm hGroots hFroots hGM hFM hGQ hFQ a⁻¹ b⁻¹ ha' hb'
  have hW (v : ℝ) (hv : v=s ∨ v= -s ∨ v=t ∨ v= -t) :=
    comparableSquareTrace_window F G v (d^2) (r^2) hGroots hG (hwF v hv)
  have hW' (v : ℝ) (hv : v=r ∨ v= -r ∨ v=d ∨ v= -d) :=
    comparableSquareTrace_window G F v (t^2) (s^2) hFroots hF (hwG v hv)
  have hu1 := (hW s (by simp)).2
  have hu2 := (hW (-s) (by simp)).2
  have hl1 := (hW t (by simp)).1
  have hl2 := (hW (-t) (by simp)).1
  have hu1' := (hW' r (by simp)).2
  have hu2' := (hW' (-r) (by simp)).2
  have hl1' := (hW' d (by simp)).1
  have hl2' := (hW' (-d) (by simp)).1
  have hdif : comparableSquareTrace F G s+comparableSquareTrace F G (-s)-
      comparableSquareTrace F G t-comparableSquareTrace F G (-t)=((a^2+b^2)/2)* (s^2-t^2)*2 := by
    simp only [hT]
    ring
  have hdif' : comparableSquareTrace G F r+comparableSquareTrace G F (-r)-
      comparableSquareTrace G F d-comparableSquareTrace G F (-d)=((a⁻¹^2+b⁻¹^2)/2)*(r^2-d^2)*2 := by
    simp only [hT']
    ring
  have hA : ((a^2+b^2)/2)*(s^2-t^2)≤r^2-d^2 := by linarith only [hdif,hu1,hu2,hl1,hl2]
  have hB : ((a⁻¹^2+b⁻¹^2)/2)*(r^2-d^2)≤s^2-t^2 := by linarith only [hdif',hu1',hu2',hl1',hl2']
  obtain ⟨heq,hsat⟩ := comparableSquare_coefficients_saturated a b (r^2-d^2) (s^2-t^2)
    hapos hbpos (sub_pos.mpr hrd) (sub_pos.mpr hst) hA hB
  have hsat' : a^2*(s^2-t^2)=r^2-d^2 := by rw [← heq] at hsat; nlinarith only [hsat]
  have hs1 : comparableSquareTrace F G s=r^2 := by rw [hsat] at hdif; linarith only [hu1,hu2,hl1,hl2,hdif]
  have hs2 : comparableSquareTrace F G (-s)=r^2 := by rw [hsat] at hdif; linarith only [hu1,hu2,hl1,hl2,hdif]
  have ht1 : comparableSquareTrace F G t=d^2 := by rw [hsat] at hdif; linarith only [hu1,hu2,hl1,hl2,hdif]
  have ht2 : comparableSquareTrace F G (-t)=d^2 := by rw [hsat] at hdif; linarith only [hu1,hu2,hl1,hl2,hdif]
  refine ⟨heq,hsat',?_ ,?_⟩
  · intro v hv
    exact comparableSquareTrace_saturated F G v (d^2) (r^2) hGroots hG
      (hwF v (hv.elim Or.inl (fun h=>Or.inr (Or.inl h)))) (r^2) (Or.inr rfl)
      (hv.elim (fun h=>h.symm ▸ hs1) (fun h=>h.symm ▸ hs2))
  · intro v hv
    exact comparableSquareTrace_saturated F G v (d^2) (r^2) hGroots hG
      (hwF v (Or.inr (Or.inr hv))) (d^2) (Or.inl rfl)
      (hv.elim (fun h=>h.symm ▸ ht1) (fun h=>h.symm ▸ ht2))

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.comparableSquare_coefficients_saturated
#print axioms Conjectures.Erdos.P931.comparableDoublePole_actual_saturation
