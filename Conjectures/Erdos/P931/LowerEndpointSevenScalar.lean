module
public import Conjectures.Erdos.P931.LowerEndpointSevenL8

/-! Four scalar exclusions in the seven-three argument. The
hypotheses here are the exact trace/moment identities which are
discharged by the actual marked-fibre closure module. -/
@[expose] public section
namespace Conjectures.Erdos.P931.LowerEndpoint
noncomputable section

theorem sevenExtreme_scalar (a b : ℝ)
    (ha : 4/69≤a^2) (hnear : 9*|a|≤2+3*|b|)
    (hupper : 2*|b|≤23/20-1/(15*a^2)) : False := by
  have hapos : 0 < |a| := abs_pos.mpr (by intro h; rw [h] at ha; norm_num at ha)
  have hs : (|a|)^2=a^2 := sq_abs a
  have hx : 6*|a|+1/(15*(|a|)^2)≤149/60 := by
    rw [hs]
    linarith only [hnear,hupper]
  have hd : 0<15*(|a|)^2 := by positivity
  have hdiv : 1/(15*(|a|)^2)≤149/60-6*|a| := by linarith only [hx]
  have hp := (div_le_iff₀ hd).mp hdiv
  have hn : 0≤(|a|-149/540)^2*(90*|a|+149/12) := by
    positivity
  nlinarith only [hp,hn]

theorem seven_scalar_exclusion (a b g : ℝ) (s q h : ℕ → ℝ) (hole : ℕ)
    (hhole : hole≤7)
    (hL7 : 4/69≤a^2)
    (hH3 : -1/20≤h 3)
    (hH : (h 1+h 5)/2-h 3=1/(45*a^2))
    (hQ : (q 0+q 6)/2-(9/4)*((q 1+q 5)/2)+(5/4)*q 3=45*a^2)
    (hP : hole≤6 → ∀ j≤6,s j=a*((j:ℝ)-3)^2+b*((j:ℝ)-3)+g)
    (hmom : ∀ j≤6,j≠hole → |s j|≤1 ∧ 0≤q j ∧ q j≤1)
    (h8 : ∀ j, j=1 ∨ j=5 → j≠hole → |s j|≤1-3*h j) : False := by
  by_cases hQcomplete : hole=2 ∨ hole=4 ∨ hole=7
  · have h0 := hmom 0 (by decide) (by omega)
    have h1 := hmom 1 (by decide) (by omega)
    have h3 := hmom 3 (by decide) (by omega)
    have h5 := hmom 5 (by decide) (by omega)
    have h6 := hmom 6 (by decide) (by omega)
    linarith only [h0.2.2,h1.2.1,h3.2.2,h5.2.1,h6.2.2,hQ,hL7]
  have hsmall : hole≤6 := by omega
  have p0 := hP hsmall 0 (by decide)
  have p1 := hP hsmall 1 (by decide)
  have p2 := hP hsmall 2 (by decide)
  have p3 := hP hsmall 3 (by decide)
  have p4 := hP hsmall 4 (by decide)
  have p5 := hP hsmall 5 (by decide)
  have p6 := hP hsmall 6 (by decide)
  norm_num at p0 p1 p2 p3 p4 p5 p6
  by_cases hx : hole=1 ∨ hole=5
  · obtain ⟨h01,h02⟩ := abs_le.mp (hmom 0 (by decide) (by omega)).1
    obtain ⟨h31,h32⟩ := abs_le.mp (hmom 3 (by decide) (by omega)).1
    obtain ⟨h61,h62⟩ := abs_le.mp (hmom 6 (by decide) (by omega)).1
    have hlo : -(2/9:ℝ)≤a := by linarith only [h01,h32,h61,p0,p3,p6]
    have hup : a≤2/9 := by linarith only [h02,h31,h62,p0,p3,p6]
    have hs := mul_nonneg (sub_nonneg.mpr hup) (show 0≤a+2/9 by linarith)
    nlinarith only [hs,hL7]
  by_cases hmid : hole=3
  · obtain ⟨h01,h02⟩ := abs_le.mp (hmom 0 (by decide) (by omega)).1
    obtain ⟨h61,h62⟩ := abs_le.mp (hmom 6 (by decide) (by omega)).1
    obtain ⟨h21,h22⟩ := abs_le.mp (hmom 2 (by decide) (by omega)).1
    obtain ⟨h41,h42⟩ := abs_le.mp (hmom 4 (by decide) (by omega)).1
    have hlo : -(1/4:ℝ)≤a := by linarith only [h01,h61,h22,h42,p0,p6,p2,p4]
    have hup : a≤1/4 := by linarith only [h02,h62,h21,h41,p0,p6,p2,p4]
    have hs := mul_nonneg (sub_nonneg.mpr hup) (show 0≤a+1/4 by linarith)
    have hsq : a^2≤1/16 := by nlinarith only [hs]
    have hap : 0<a^2 := by linarith only [hL7]
    have hdiff : (16/45:ℝ)≤1/(45*a^2) :=
      (le_div_iff₀ (by positivity)).mpr (by nlinarith only [hsq])
    have hh : (11/36:ℝ)≤(h 1+h 5)/2 := by linarith only [hH3,hH,hdiff]
    obtain ⟨h11,h12⟩ := abs_le.mp (h8 1 (Or.inl rfl) (by omega))
    obtain ⟨h51,h52⟩ := abs_le.mp (h8 5 (Or.inr rfl) (by omega))
    have hlow : -(13/60:ℝ)≤a := by linarith only [h01,h61,h12,h52,hh,p0,p1,p5,p6]
    have hhigh : a≤13/60 := by linarith only [h02,h62,h11,h51,hh,p0,p1,p5,p6]
    have hs' := mul_nonneg (sub_nonneg.mpr hhigh) (show 0≤a+13/60 by linarith)
    nlinarith only [hs',hL7]
  have h3 := abs_le.mp (hmom 3 (by decide) (by omega)).1
  have h11 := abs_le.mp (h8 1 (Or.inl rfl) (by omega))
  have h55 := abs_le.mp (h8 5 (Or.inr rfl) (by omega))
  have hbhigh : 2*b≤23/20-1/(15*a^2) := by
    have hden : 45*a^2=3*(15*a^2) := by ring
    have hc : 3*(1/(45*a^2))=1/(15*a^2) := by rw [hden]; ring
    linarith only [hH,hH3,h11.1,h55.2,p1,p5,hc]
  have hblow : -(2*b)≤23/20-1/(15*a^2) := by
    have hden : 45*a^2=3*(15*a^2) := by ring
    have hc : 3*(1/(45*a^2))=1/(15*a^2) := by rw [hden]; ring
    linarith only [hH,hH3,h11.2,h55.1,p1,p5,hc]
  have hupper : 2*|b|≤23/20-1/(15*a^2) := by
    rcases le_total 0 b with hb|hb
    · simpa only [abs_of_nonneg hb] using hbhigh
    · rw [abs_of_nonpos hb]
      linarith only [hblow]
  have hnear : 9*|a|≤2+3*|b| := by
    by_cases hzero : hole=0
    · have h6 := abs_le.mp (hmom 6 (by decide) (by omega)).1
      rcases le_total 0 a with ha|ha
      · rw [abs_of_nonneg ha]
        linarith only [h6.2,h3.1,p3,p6,neg_le_abs b]
      · rw [abs_of_nonpos ha]
        linarith only [h6.1,h3.2,p3,p6,le_abs_self b]
    · have h0 := abs_le.mp (hmom 0 (by decide) (by omega)).1
      rcases le_total 0 a with ha|ha
      · rw [abs_of_nonneg ha]
        linarith only [h0.2,h3.1,p3,p0,le_abs_self b]
      · rw [abs_of_nonpos ha]
        linarith only [h0.1,h3.2,p3,p0,neg_le_abs b]
  exact sevenExtreme_scalar a b hL7 hnear hupper

end
end Conjectures.Erdos.P931.LowerEndpoint

#print axioms Conjectures.Erdos.P931.LowerEndpoint.sevenExtreme_scalar
#print axioms Conjectures.Erdos.P931.LowerEndpoint.seven_scalar_exclusion
