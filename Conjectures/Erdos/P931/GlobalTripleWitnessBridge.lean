module
public import Conjectures.Erdos.P931.GlobalTripleCertificate
public import Conjectures.Erdos.P931.JetThirdCoverage
public import Conjectures.Erdos.P931.JetThirdCellCore

@[expose] public section

/-!
# Arithmetic witness to actual geometry interface
The same source coefficients are interpreted by the Taylor row,
principal pole grouping and global auxiliary expression. All remaining
hypotheses in this file are rational arithmetic certificates.
-/
namespace Conjectures.Erdos.P931
open JetThirdCore SeriesTaylorSemanticBridge
noncomputable section

theorem tripleP_type (i j m n : ℕ) (hi : i ≤ 1) (hm : 0 < m) :
    tripleP i m = (TaylorType.mk i j m n).p := by
  have hiQ : 3*(i:ℚ)-1 ≠ 0 := by interval_cases i <;> norm_num
  have hmQ : (m:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  unfold tripleP tripleResidueQ TaylorType.p
  dsimp only
  field_simp [hiQ,hmQ]

theorem tripleRatio_type (i j m n : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) (hm : 0 < m) :
    tripleRatio i j m n = (TaylorType.mk i j m n).r := by
  have hiQ : 3*(i:ℚ)-1 ≠ 0 := by interval_cases i <;> norm_num
  have hjQ : 3*(j:ℚ)-1 ≠ 0 := by interval_cases j <;> norm_num
  have hmQ : (m:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  unfold tripleRatio tripleResidueQ TaylorType.r TaylorType.p
  dsimp only
  field_simp [hiQ,hjQ,hmQ]

theorem tripleThreshold_type (i j m n : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) (hm : 0 < m) :
    tripleTaylorThreshold i j (m:ℤ) (n:ℤ) (tripleRatio i j m n) =
      (TaylorType.mk i j m n).threshold := by
  unfold tripleTaylorThreshold TaylorType.threshold
  have hr := tripleRatio_type i j m n hi hj hm
  by_cases h : tripleRatio i j m n = 1 <;> simp [h, ← hr]

theorem tripleFiniteRows_from_covered
    (gs : List ZJetGroup)
    (hrows : ∀ (t : TaylorType) (u v : ℕ) (c : Coord),
      t.i ≤ 1 → t.j ≤ 1 → 0 < t.x → 0 < t.y → 0 < t.threshold →
      c.a+2*c.b+3*c.c < t.blockHeight u v →
      coeff3 (coeff2 (fullExpansion (gs.map ZJetGroup.toQ) t.i t.j t.p t.r) u v)
        c.a c.b c.c = 0) :
    tripleFiniteRowsOK (gs.map ZJetGroup.toQ) := by
  intro i j m n hi hj hm hn u v a b c hh
  let t : TaylorType := ⟨i,j,m,n⟩
  let ξ : Coord := ⟨a,b,c⟩
  have ht : tripleTaylorThreshold i j (m:ℤ) (n:ℤ) (tripleRatio i j m n) = t.threshold :=
    tripleThreshold_type i j m n hi hj hm
  rw [ht] at hh
  have hu : 0 ≤ (2-(i:ℤ))*(m:ℤ)*(u:ℤ) :=
    mul_nonneg (mul_nonneg (by omega) (by positivity)) (by positivity)
  have hv : 0 ≤ (2-(j:ℤ))*(n:ℤ)*(v:ℤ) :=
    mul_nonneg (mul_nonneg (by omega) (by positivity)) (by positivity)
  have hpos : 0 < t.threshold := by omega
  have hcoord : ξ.a+2*ξ.b+3*ξ.c < t.blockHeight u v :=
    (blockHeight_iff t u v ξ).mpr hh
  have hc := hrows t u v ξ hi hj hm hn hpos hcoord
  rw [tripleP_type i j m n hi hm,tripleRatio_type i j m n hi hj hm, ← fullTaylor_factor]
  exact hc

/-- Convert a strict comparison of pole slopes to the actual integer
order comparison of the corresponding term. -/
theorem poleOrder_strict_of_slope {m n E F : ℤ} {z : ℚ} (hm : 0 < m)
    (hr : (n:ℚ)/(m:ℚ)=z) (h : (E:ℚ)+z*F < 26-10*z) :
    -26*m+10*n < -m*E-n*F := by
  have hmQ : 0 < (m:ℚ) := by exact_mod_cast hm
  have hmn := (div_eq_iff (ne_of_gt hmQ)).mp hr
  have hmul := mul_lt_mul_of_pos_left h hmQ
  have he : (m:ℚ)*((E:ℚ)+z*F) = m*E+n*F := by rw [hmn]; ring
  have hf : (m:ℚ)*(26-10*z) = 26*m-10*n := by rw [hmn]; ring
  rw [he,hf] at hmul
  exact_mod_cast (show -26*(m:ℚ)+10*n < -m*E-n*F by linarith)

/-- Open interval support and positive main-head test imply the
actual pole certificate uniformly in all pole multiplicities of
the same slope. -/
theorem triplePole_open (gs : List ZJetGroup) (a b d : ℤ)
    (hd : 0 < d) (hw : supportCellTest gs a b d = true)
    (z : ℚ) (ha : (a:ℚ)/d < z) (hb : z < (b:ℚ)/d)
    (hpos : 0 < evalCoeffs (headCoeffs gs 26 (-10)) z) :
    ∀ m n : ℤ, 0 < m → (n:ℚ)/(m:ℚ) = z → triplePoleOK gs m n := by
  intro m n hm hr
  let S : Finset (ℤ×ℤ) := {(26,-10)}
  let q := evalCoeffs (headCoeffs gs 26 (-10)) z
  have hq : 0 < q := hpos
  have hs (w : ZJetGroup) (hw' : w ∈ gs) (t : ZXYTerm) (ht : t ∈ w.terms) :
      poleOrderOf m n w.exponent t = -26*m+10*n ↔ termPair w.exponent t ∈ S := by
    unfold poleOrderOf termPair
    by_cases he : columnE w.exponent t = 26 ∧ columnF w.exponent t = -10
    · simp [S,he.1,he.2]; ring
    · have h := (supportCell_sound gs a b d hw w hw').2 t ht
      have hst := supportCell_strict _ _ a b d hd h.1 h.2 he z ha hb
      have hlt := poleOrder_strict_of_slope hm hr hst
      simp [S,he]
      simpa only [neg_mul] using ne_of_gt hlt
  refine ⟨S,q,hq,?_,hs,by simp [S],by rw [hr],?_⟩
  · intro w hw' t ht
    by_cases he : termPair w.exponent t ∈ S
    · exact ((hs w hw' t ht).mpr he).ge
    · have hmain : ¬(columnE w.exponent t = 26 ∧ columnF w.exponent t = -10) := by
        intro h
        apply he
        simp [S,termPair,h.1,h.2]
      have h := (supportCell_sound gs a b d hw w hw').2 t ht
      exact (poleOrder_strict_of_slope hm hr
        (supportCell_strict _ _ a b d hd h.1 h.2 hmain z ha hb)).le
  · intro p hp hne
    exact False.elim (hne (by simpa [S] using hp))


theorem poleOrder_eq_of_slope {m n E F : ℤ} {z : ℚ} (hm : 0 < m)
    (hr : (n:ℚ)/(m:ℚ)=z) (h : (E:ℚ)+z*F = 26-10*z) :
    -m*E-n*F = -26*m+10*n := by
  have hmQ : 0 < (m:ℚ) := by exact_mod_cast hm
  have hmn := (div_eq_iff (ne_of_gt hmQ)).mp hr
  have hmul := congrArg (fun v : ℚ => (m:ℚ)*v) h
  have he : (m:ℚ)*((E:ℚ)+z*F) = m*E+n*F := by rw [hmn]; ring
  have hf : (m:ℚ)*(26-10*z) = 26*m-10*n := by rw [hmn]; ring
  rw [he,hf] at hmul
  exact_mod_cast (show -(m:ℚ)*E-n*F = -26*m+10*n by linarith)

theorem endpointSlope_lt {E F b d : ℤ} (hd : 0 < d)
    (h : d*E+b*F < 26*d-10*b) :
    (E:ℚ)+((b:ℚ)/d)*F < 26-10*((b:ℚ)/d) := by
  have hdQ : 0 < (d:ℚ) := by exact_mod_cast hd
  apply (mul_lt_mul_iff_of_pos_left hdQ).mp
  have he : (d:ℚ)*((E:ℚ)+((b:ℚ)/d)*F) = d*E+b*F := by field_simp [ne_of_gt hdQ]
  have hf : (d:ℚ)*(26-10*((b:ℚ)/d)) = 26*d-10*b := by field_simp [ne_of_gt hdQ]
  rw [he,hf]
  exact_mod_cast h

theorem endpointSlope_eq {E F b d : ℤ} (hd : 0 < d)
    (h : d*E+b*F = 26*d-10*b) :
    (E:ℚ)+((b:ℚ)/d)*F = 26-10*((b:ℚ)/d) := by
  have hdQ : 0 < (d:ℚ) := by exact_mod_cast hd
  apply (mul_left_cancel₀ (ne_of_gt hdQ))
  have he : (d:ℚ)*((E:ℚ)+((b:ℚ)/d)*F) = d*E+b*F := by field_simp [ne_of_gt hdQ]
  have hf : (d:ℚ)*(26-10*((b:ℚ)/d)) = 26*d-10*b := by field_simp [ne_of_gt hdQ]
  rw [he,hf]
  exact_mod_cast h

/-- At an interior boundary point, all tied pairs are explicitly
identified, and all except the principal pair have zero weighted sum.
No unrelated leading-coefficient assumptions enter. -/
theorem triplePole_endpoint (gs : List ZJetGroup) (b d : ℤ) (hd : 0 < d)
    (allowed : List (ℤ×ℤ)) (htest : endpointGroupTest gs b d allowed = true)
    (hallowed : ∀ p ∈ allowed, d*p.1+b*p.2 = 26*d-10*b)
    (hmem : (26,-10) ∈ allowed)
    (hq : 0 < evalCoeffs (headCoeffs gs 26 (-10)) ((b:ℚ)/d))
    (hother : ∀ p ∈ allowed, p ≠ (26,-10) →
      evalCoeffs (headCoeffs gs p.1 p.2) ((b:ℚ)/d) = 0) :
    ∀ m n : ℤ, 0 < m → (n:ℚ)/(m:ℚ) = (b:ℚ)/d → triplePoleOK gs m n := by
  intro m n hm hr
  let S := allowed.toFinset
  have heq (w : ZJetGroup) (hw : w ∈ gs) (t : ZXYTerm) (ht : t ∈ w.terms) :
      poleOrderOf m n w.exponent t = -26*m+10*n ↔ termPair w.exponent t ∈ S := by
    constructor
    · intro h
      rcases endpointGroup_sound gs b d allowed htest w hw t ht with hs | hs
      · have hlt := poleOrder_strict_of_slope hm hr (endpointSlope_lt hd hs)
        exact False.elim ((ne_of_gt hlt) h)
      · exact List.mem_toFinset.mpr hs
    · intro h
      have he := hallowed (termPair w.exponent t) (List.mem_toFinset.mp h)
      exact poleOrder_eq_of_slope hm hr (endpointSlope_eq hd he)
  refine ⟨S,_,hq,?_,heq,List.mem_toFinset.mpr hmem,by rw [hr],?_⟩
  · intro w hw t ht
    rcases endpointGroup_sound gs b d allowed htest w hw t ht with hs | hs
    · exact (poleOrder_strict_of_slope hm hr (endpointSlope_lt hd hs)).le
    · exact ((heq w hw t ht).mpr (List.mem_toFinset.mpr hs)).ge
  · intro p hp hne
    rw [hr]
    exact hother p (List.mem_toFinset.mp hp) hne


theorem tripleZWeights_of_support (gs : List ZJetGroup) (a b d : ℤ)
    (h : supportCellTest gs a b d = true) : tripleZWeightsOK gs :=
  fun w hw => (supportCell_sound gs a b d h w hw).1.1

theorem supportOpen_to_cell (gs : List ZJetGroup) (h : supportOpenTest gs = true) :
    supportCellTest gs 6 7 6 = true := by
  unfold supportCellTest
  apply List.all_eq_true.mpr
  intro w hw
  have hs := supportOpen_sound gs h w hw
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by simp [hs.1],?_⟩
  apply List.all_eq_true.mpr
  intro t ht
  have hh := hs.2 t ht
  apply decide_eq_true_iff.mpr
  omega

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.tripleFiniteRows_from_covered
#print axioms Conjectures.Erdos.P931.triplePole_open

#print axioms Conjectures.Erdos.P931.triplePole_endpoint

#print axioms Conjectures.Erdos.P931.tripleZWeights_of_support
#print axioms Conjectures.Erdos.P931.supportOpen_to_cell
