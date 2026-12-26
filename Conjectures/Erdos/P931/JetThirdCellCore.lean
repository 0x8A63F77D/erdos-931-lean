module
public import Conjectures.Erdos.P931.JetThirdPositivity

/-! Uniform interval and endpoint witness interface for the seven
strictly internal triple cells. -/

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore

def supportCellTest (gs : List ZJetGroup) (a b d : ℤ) : Bool :=
  gs.all (fun g =>
    decide (g.exponent.k+3*g.exponent.ell+5*g.exponent.m+5*g.exponent.u ≤ 19 ∧
      g.exponent.ell ≤ 1) &&
    g.terms.all (fun t => decide
      (d*columnE g.exponent t+a*columnF g.exponent t ≤ 26*d-10*a ∧
       d*columnE g.exponent t+b*columnF g.exponent t ≤ 26*d-10*b)))

theorem supportCell_sound (gs : List ZJetGroup) (a b d : ℤ)
    (h : supportCellTest gs a b d = true) :
    ∀ g ∈ gs, (g.exponent.k+3*g.exponent.ell+5*g.exponent.m+5*g.exponent.u ≤ 19 ∧
      g.exponent.ell ≤ 1) ∧
      (∀ t ∈ g.terms, d*columnE g.exponent t+a*columnF g.exponent t ≤ 26*d-10*a ∧
        d*columnE g.exponent t+b*columnF g.exponent t ≤ 26*d-10*b) := by
  intro g hg
  unfold supportCellTest at h
  have hh := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h g hg)
  exact ⟨of_decide_eq_true hh.1,
    fun t ht => of_decide_eq_true (List.all_eq_true.mp hh.2 t ht)⟩

theorem supportCell_append (gs hs : List ZJetGroup) (a b d : ℤ) :
    supportCellTest (gs++hs) a b d =
    (supportCellTest gs a b d && supportCellTest hs a b d) := by
  simp only [supportCellTest, List.all_append]

/-- No non-main power-pair can attain equality in the interior. -/
theorem supportCell_strict (E F a b d : ℤ) (hd : 0 < d)
    (h₁ : d*E+a*F ≤ 26*d-10*a) (h₂ : d*E+b*F ≤ 26*d-10*b)
    (hmain : ¬(E = 26 ∧ F = -10)) (z : ℚ)
    (ha : (a : ℚ)/d < z) (hb : z < (b : ℚ)/d) :
    (E : ℚ)+z*F < 26-10*z := by
  have hdq : 0 < (d : ℚ) := by exact_mod_cast hd
  let A : ℚ := (a : ℚ)/d
  let B : ℚ := (b : ℚ)/d
  let f : ℚ := 26-E
  let g : ℚ := -10-F
  have hA : 0 ≤ f+g*A := by
    have h1 : (d : ℚ)*E+(a : ℚ)*F ≤ 26*d-10*a := by exact_mod_cast h₁
    have hp : 0 ≤ ((26*(d : ℚ)-10*a)-((d : ℚ)*E+(a : ℚ)*F))/d :=
      div_nonneg (by linarith) hdq.le
    have he : ((26*(d : ℚ)-10*a)-((d : ℚ)*E+(a : ℚ)*F))/d = f+g*A := by
      dsimp [f,g,A]
      field_simp [ne_of_gt hdq]; ring
    rwa [he] at hp
  have hB : 0 ≤ f+g*B := by
    have h2 : (d : ℚ)*E+(b : ℚ)*F ≤ 26*d-10*b := by exact_mod_cast h₂
    have hp : 0 ≤ ((26*(d : ℚ)-10*b)-((d : ℚ)*E+(b : ℚ)*F))/d :=
      div_nonneg (by linarith) hdq.le
    have he : ((26*(d : ℚ)-10*b)-((d : ℚ)*E+(b : ℚ)*F))/d = f+g*B := by
      dsimp [f,g,B]
      field_simp [ne_of_gt hdq]; ring
    rwa [he] at hp
  have hAB : A < B := lt_trans ha hb
  have hsum : 0 < (f+g*A)+(f+g*B) := by
    by_contra hn
    have h0 : f+g*A = 0 := by linarith
    have h1 : f+g*B = 0 := by linarith
    have hp : g*(B-A) = 0 := by
      calc
        _ = (f+g*B)-(f+g*A) := by ring
        _ = 0 := by rw [h0,h1]; ring
    have hg : g=0 := (mul_eq_zero.mp hp).resolve_right (ne_of_gt (sub_pos.mpr hAB))
    have hf : f=0 := by rw [hg,zero_mul,add_zero] at h0; exact h0
    have hE : (E : ℚ)=26 := by dsimp [f] at hf; linarith
    have hF : (F : ℚ)=-10 := by dsimp [g] at hg; linarith
    exact hmain ⟨by exact_mod_cast hE, by exact_mod_cast hF⟩
  have hleft : 0 < z-A := sub_pos.mpr ha
  have hright : 0 < B-z := sub_pos.mpr hb
  have htotal : 0 < (B-z)*(f+g*A)+(z-A)*(f+g*B) := by
    by_cases h : 0 < f+g*A
    · exact add_pos_of_pos_of_nonneg (mul_pos hright h) (mul_nonneg hleft.le hB)
    · have hp : 0 < f+g*B := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg hright.le hA) (mul_pos hleft hp)
  have hid : (B-z)*(f+g*A)+(z-A)*(f+g*B) = (B-A)*(f+g*z) := by ring
  rw [hid] at htotal
  have hpos : 0 < f+g*z := by
    by_contra hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hAB.le)
      (le_of_not_gt hn))) htotal
  dsimp [f,g] at hpos
  linarith

/-- Exact coefficient positivity for any rational slope interval
[a/d,b/d]; endpoints handled separately. -/
theorem cell_headPositive (gs : List ZJetGroup) (a b d : ℤ) (hd : 0 < d)
    (hlen : (headCoeffs gs 26 (-10)).length ≤ 20)
    (hpos : posCoeffsTest (homogenize a b d d 19 (headCoeffs gs 26 (-10))) = true)
    (z : ℚ) (ha : (a : ℚ)/d < z) (hb : z < (b : ℚ)/d) :
    0 < (gs.map (fun g => (groupWeight g 26 (-10) : ℚ)*leadingValue g.exponent z)).sum := by
  have hdq : 0 < (d : ℚ) := by exact_mod_cast hd
  have hn : 0 < (b : ℚ)-d*z := by
    have h := (lt_div_iff₀ hdq).mp hb
    linarith
  have hm : 0 < (d : ℚ)*z-a := by
    have h := (div_lt_iff₀ hdq).mp ha
    linarith
  let w : ℚ := ((d : ℚ)*z-a)/((b : ℚ)-d*z)
  have hw : 0 < w := div_pos hm hn
  have hden : 0 < (d : ℚ)+d*w := by positivity
  have hz : ((a : ℚ)+b*w)/((d : ℚ)+d*w) = z := by
    apply (div_eq_iff (ne_of_gt hden)).2
    unfold w
    field_simp [ne_of_gt hn]
    ring
  have hc := homogenize_pos_sound a b d d 19 (headCoeffs gs 26 (-10)) hlen hpos w hw hden
  rw [hz, headCoeffs_sound] at hc
  exact hc

def endpointGroupTest (gs : List ZJetGroup) (b d : ℤ) (allowed : List (ℤ × ℤ)) : Bool :=
  gs.all (fun g => g.terms.all (fun t => decide
    (d*columnE g.exponent t+b*columnF g.exponent t < 26*d-10*b ∨
      (columnE g.exponent t,columnF g.exponent t) ∈ allowed)))

theorem endpointGroup_append (gs hs : List ZJetGroup) (b d : ℤ) (allowed : List (ℤ×ℤ)) :
    endpointGroupTest (gs++hs) b d allowed =
      (endpointGroupTest gs b d allowed && endpointGroupTest hs b d allowed) := by
  simp only [endpointGroupTest, List.all_append]

theorem endpointGroup_sound (gs : List ZJetGroup) (b d : ℤ) (allowed : List (ℤ×ℤ))
    (h : endpointGroupTest gs b d allowed = true) (g : ZJetGroup) (hg : g ∈ gs)
    (t : ZXYTerm) (ht : t ∈ g.terms) :
    d*columnE g.exponent t+b*columnF g.exponent t < 26*d-10*b ∨
      (columnE g.exponent t,columnF g.exponent t) ∈ allowed := by
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h g hg) t ht)

theorem endpoint_headPositive (gs : List ZJetGroup) (z : ℚ)
    (hp : 0 < evalCoeffs (headCoeffs gs 26 (-10)) z) :
    0 < (gs.map (fun g => (groupWeight g 26 (-10) : ℚ)*leadingValue g.exponent z)).sum := by
  simpa only [headCoeffs_sound] using hp

theorem endpoint_headZero (gs : List ZJetGroup) (E F : ℤ) (z : ℚ)
    (h : evalCoeffs (headCoeffs gs E F) z = 0) :
    (gs.map (fun g => (groupWeight g E F : ℚ)*leadingValue g.exponent z)).sum = 0 := by
  simpa only [headCoeffs_sound] using h

end Conjectures.Erdos.P931.JetThirdCore
#print axioms Conjectures.Erdos.P931.JetThirdCore.supportCell_strict
#print axioms Conjectures.Erdos.P931.JetThirdCore.cell_headPositive
#print axioms Conjectures.Erdos.P931.JetThirdCore.endpoint_headZero
