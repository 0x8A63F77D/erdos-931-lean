module
public import Erdos931.Geometry.Projective.SeriesThirdPoleWeights
public import Erdos931.Triple.Jets.JetThirdWitnessCore
public import Erdos931.Foundations.SeriesTaylorSemanticBridge

@[expose] public section

/-!
# Actual principal coefficient from the integer grouped witness

Both the finite Taylor matrix and the pole group sums use the same
ZJetGroup source. The following evaluation is a literal Laurent
evaluation of those integer coefficients. Its coefficient at the
principal pole order is computed by regrouping the actual columns,
not by introducing an independent witness.
-/
namespace Conjectures.Erdos.P931.JetThirdCore
noncomputable section
open scoped LaurentSeries BigOperators
variable {K : Type*} [Field K]

def poleColumn (e : JetExp) (t : ZXYTerm)
    (h : e.k+3*e.ell+5*e.m+5*e.u ≤ 19) : Exclusive.Column :=
  ⟨t.a,t.b,e.k,e.ell,e.m,e.u,h⟩

theorem poleColumnE_eq (e : JetExp) (t : ZXYTerm)
    (h : e.k+3*e.ell+5*e.m+5*e.u ≤ 19) :
    poleColumnE (poleColumn e t h) = columnE e t := by
  unfold poleColumnE poleColumn columnE JetExp.leadingExponent JetExp.residueExponent
  push_cast
  ring

theorem poleColumnF_eq (e : JetExp) (t : ZXYTerm)
    (h : e.k+3*e.ell+5*e.m+5*e.u ≤ 19) :
    poleColumnF (poleColumn e t h) = columnF e t := by
  unfold poleColumnF poleColumn columnF JetExp.leadingExponent
  push_cast
  ring

theorem poleColumnQ_eq [CharZero K] (e : JetExp) (t : ZXYTerm)
    (h : e.k+3*e.ell+5*e.m+5*e.u ≤ 19) (z : ℚ) :
    poleColumnQ (poleColumn e t h) (z : K) = (leadingValue e z : K) := by
  unfold poleColumnQ poleColumn leadingValue JetExp.leadingExponent
  push_cast; rfl

/-- This is exactly the monomial of Exclusive.term, multiplied by its
integer source coefficient. No pole or finite data are duplicated. -/
def actualZTerm (e : JetExp) (t : ZXYTerm) (x y f g : LS K) : LS K :=
  seriesConstant (t.coefficient : K) *
    (x^(2*t.a)*y^(2*t.b)*Exclusive.R f g^e.k*Exclusive.S f g^e.ell*
      Exclusive.T f g^e.m*Exclusive.U f g^e.u)

theorem actualZTerm_eq (e : JetExp) (t : ZXYTerm)
    (h : e.k+3*e.ell+5*e.m+5*e.u ≤ 19) (x y f g : LS K) :
    actualZTerm e t x y f g =
      seriesConstant (t.coefficient : K) * Exclusive.term x y f g (poleColumn e t h) :=
  rfl

def actualZGroup (g : ZJetGroup) (x y f w : LS K) : LS K :=
  (g.terms.map (fun t => actualZTerm g.exponent t x y f w)).sum

def actualZPoly (gs : List ZJetGroup) (x y f g : LS K) : LS K :=
  (gs.map (fun q => actualZGroup q x y f g)).sum

/-- The expansion helper is precisely the same evaluation as the
finite Taylor semantic bridge, including the coefficient map. -/
theorem actualZTerm_eq_grouped (φ : ℚ →+* LS K) (e : JetExp) (t : ZXYTerm)
    (x y f g : LS K) :
    actualZTerm e t x y f g =
      SeriesTaylorSemanticBridge.actualTerm φ e t.toQ (x^2) (y^2)
        (Exclusive.R f g) (Exclusive.S f g) (Exclusive.T f g) (Exclusive.U f g) := by
  have hc : φ (t.coefficient:ℚ) = seriesConstant (t.coefficient:K) := by
    rw [map_intCast, seriesConstant_eq_C, map_intCast]
  unfold actualZTerm SeriesTaylorSemanticBridge.actualTerm
    SeriesTaylorSemanticBridge.actualJetMonomial ZXYTerm.toQ
  rw [hc]
  simp only [pow_mul]
  ring

theorem actualZGroup_eq_grouped (φ : ℚ →+* LS K) (e : JetExp) (ts : List ZXYTerm)
    (x y f g : LS K) :
    actualZGroup ⟨e,ts⟩ x y f g =
      SeriesTaylorSemanticBridge.actualGroup φ e (ts.map ZXYTerm.toQ) (x^2) (y^2)
        (Exclusive.R f g) (Exclusive.S f g) (Exclusive.T f g) (Exclusive.U f g) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change actualZTerm e t x y f g + actualZGroup ⟨e,ts⟩ x y f g =
      SeriesTaylorSemanticBridge.actualTerm φ e t.toQ (x^2) (y^2)
        (Exclusive.R f g) (Exclusive.S f g) (Exclusive.T f g) (Exclusive.U f g) +
      SeriesTaylorSemanticBridge.actualGroup φ e (ts.map ZXYTerm.toQ) (x^2) (y^2)
        (Exclusive.R f g) (Exclusive.S f g) (Exclusive.T f g) (Exclusive.U f g)
    rw [actualZTerm_eq_grouped,ih]

theorem actualZPoly_eq_grouped (φ : ℚ →+* LS K) (gs : List ZJetGroup)
    (x y f g : LS K) :
    actualZPoly gs x y f g =
      SeriesTaylorSemanticBridge.actualGroupedEvaluation φ (gs.map ZJetGroup.toQ) (x^2) (y^2)
        (Exclusive.R f g) (Exclusive.S f g) (Exclusive.T f g) (Exclusive.U f g) := by
  induction gs with
  | nil => rfl
  | cons w gs ih =>
    change actualZGroup w x y f g + actualZPoly gs x y f g =
      SeriesTaylorSemanticBridge.actualGroup φ w.exponent (w.terms.map ZXYTerm.toQ) (x^2) (y^2)
        (Exclusive.R f g) (Exclusive.S f g) (Exclusive.T f g) (Exclusive.U f g) +
      SeriesTaylorSemanticBridge.actualGroupedEvaluation φ (gs.map ZJetGroup.toQ) (x^2) (y^2)
        (Exclusive.R f g) (Exclusive.S f g) (Exclusive.T f g) (Exclusive.U f g)
    cases w
    rw [actualZGroup_eq_grouped,ih]

def termPair (e : JetExp) (t : ZXYTerm) : ℤ × ℤ :=
  (columnE e t,columnF e t)

def poleOrderOf (m n : ℤ) (e : JetExp) (t : ZXYTerm) : ℤ :=
  -m*columnE e t-n*columnF e t

theorem actualZTermLeading [CharZero K] {x y f g : LS K} {m n : ℤ} {a b : K}
    (hm : 0 < m) (hmn : m < n) (h3 : 2*n < 3*m) (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : PoleLead (-m) a x) (hy : PoleLead (-n) b y)
    (hf : PoleLead (2*m-1) (-(m:K)/a^2) f)
    (hg : PoleLead (2*n-1) (-(n:K)/b^2) g)
    (e : JetExp) (t : ZXYTerm) (h : e.k+3*e.ell+5*e.m+5*e.u ≤ 19) :
    PoleLead (poleOrderOf m n e t)
      ((t.coefficient:K)*(leadingValue e ((n:ℚ)/(m:ℚ)):K)*
        a^(columnE e t)*b^(columnF e t)) (actualZTerm e t x y f g) := by
  have hmon := thirdPoleMonomial hm hmn h3 ha hb hx hy hf hg (poleColumn e t h)
  have hz : (((n:ℚ)/(m:ℚ):ℚ):K) = (n:K)/(m:K) := by push_cast; rfl
  rw [← hz, poleColumnQ_eq e t h, poleColumnE_eq e t h, poleColumnF_eq e t h] at hmon
  have he := poleLead_mul (poleLead_const (t.coefficient:K)) hmon
  rw [zero_add] at he
  simpa only [poleOrderOf, actualZTerm_eq e t h, mul_assoc] using he

theorem coeff_listSum {ι : Type*} (l : List ι) (f : ι → LS K) (j : ℤ) :
    ((l.map f).sum).coeff j = (l.map (fun t => (f t).coeff j)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, HahnSeries.coeff_add', Pi.add_apply, ih]

theorem jetOrder_listSum {ι : Type*} (l : List ι) (f : ι → LS K) (j : ℤ)
    (h : ∀ t ∈ l, jetOrder j (f t)) : jetOrder j (l.map f).sum := by
  induction l with
  | nil => simpa using (jetOrder_zero (K:=K) j)
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Exclusive.add (h a (by simp)) (ih (fun t ht => h t (by simp [ht])))

theorem groupWeight_cons (e : JetExp) (t : ZXYTerm) (ts : List ZXYTerm) (p : ℤ × ℤ) :
    groupWeight ⟨e,t::ts⟩ p.1 p.2 =
      (if termPair e t = p then t.coefficient else 0) + groupWeight ⟨e,ts⟩ p.1 p.2 := by
  have hp : (columnE e t = p.1 ∧ columnF e t = p.2) ↔ termPair e t = p := by
    cases p
    simp [termPair]
  by_cases he : termPair e t = p
  · have hv := hp.mpr he
    simp [groupWeight, he, hv]
  · have hv : ¬ (columnE e t = p.1 ∧ columnF e t = p.2) := fun h => he (hp.mp h)
    simp [groupWeight, he, hv]

/-- Every actual column belongs to exactly its own exponent pair;
the regrouping identity holds with repeated source terms too. -/
theorem sumByPairs (e : JetExp) (ts : List ZXYTerm)
    (S : Finset (ℤ × ℤ)) (w : ℤ × ℤ → K) :
    (ts.map (fun t => if termPair e t ∈ S then
      (t.coefficient:K)*w (termPair e t) else 0)).sum =
      ∑ p ∈ S, (groupWeight ⟨e,ts⟩ p.1 p.2:K)*w p := by
  classical
  induction ts with
  | nil => simp [groupWeight]
  | cons t ts ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [groupWeight_cons, Int.cast_add, add_mul, Finset.sum_add_distrib]
    have he :
        (∑ p ∈ S, (((if termPair e t = p then t.coefficient else 0):ℤ):K)*w p) =
          if termPair e t ∈ S then (t.coefficient:K)*w (termPair e t) else 0 := by
      simp only [apply_ite, Int.cast_zero, ite_mul, zero_mul]
      by_cases hs : termPair e t ∈ S
      · simp [hs]
      · simp [hs]
    rw [he]

theorem listSumFinsetComm {ι κ : Type*} (l : List ι) (S : Finset κ) (F : ι → κ → K) :
    (l.map (fun g => ∑ p ∈ S, F g p)).sum =
      ∑ p ∈ S, (l.map (fun g => F g p)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib]

theorem castHeadCoeffs [CharZero K] (gs : List ZJetGroup) (E F : ℤ) (z : ℚ) :
    (evalCoeffs (headCoeffs gs E F) z : K) =
      (gs.map (fun g => (groupWeight g E F:K)*(leadingValue g.exponent z:K))).sum := by
  rw [headCoeffs_sound]
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons,List.sum_cons,Rat.cast_add,Rat.cast_mul,Rat.cast_intCast,ih]

theorem factorHeadCoeffs [CharZero K] (gs : List ZJetGroup) (p : ℤ × ℤ)
    (z : ℚ) (a b : K) :
    (gs.map (fun g => (groupWeight g p.1 p.2:K)*
      ((leadingValue g.exponent z:K)*a^p.1*b^p.2))).sum =
    (evalCoeffs (headCoeffs gs p.1 p.2) z : K)*a^p.1*b^p.2 := by
  rw [castHeadCoeffs]
  induction gs with
  | nil => simp
  | cons g gs ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    ring

/-- Coefficient grouping at an actual common pole. Only the columns
whose pole order equals j contribute. Higher-order columns vanish.
The sum is exactly the headCoeffs grouped source expression. -/
theorem actualZPolyLeadingGroups [CharZero K] (gs : List ZJetGroup)
    (x y f g : LS K) (m n j : ℤ) (z : ℚ) (a b : K)
    (S : Finset (ℤ × ℤ))
    (hLead : ∀ w ∈ gs, ∀ t ∈ w.terms,
      PoleLead (poleOrderOf m n w.exponent t)
        ((t.coefficient:K)*(leadingValue w.exponent z:K)*
          a^(columnE w.exponent t)*b^(columnF w.exponent t))
        (actualZTerm w.exponent t x y f g))
    (hSupport : ∀ w ∈ gs, ∀ t ∈ w.terms, j ≤ poleOrderOf m n w.exponent t)
    (hTop : ∀ w ∈ gs, ∀ t ∈ w.terms,
      poleOrderOf m n w.exponent t = j ↔ termPair w.exponent t ∈ S) :
    PoleLead j
      (∑ p ∈ S, (evalCoeffs (headCoeffs gs p.1 p.2) z:K)*a^p.1*b^p.2)
      (actualZPoly gs x y f g) := by
  classical
  refine ⟨?_,?_⟩
  · unfold actualZPoly
    apply jetOrder_listSum
    intro w hw
    unfold actualZGroup
    apply jetOrder_listSum
    intro t ht i hi
    exact (hLead w hw t ht).1 i (hi.trans_le (hSupport w hw t ht))
  · unfold actualZPoly
    rw [coeff_listSum]
    have heq :
        (gs.map (fun w => (actualZGroup w x y f g).coeff j)) =
        gs.map (fun w => ∑ p ∈ S, (groupWeight w p.1 p.2:K)*
            ((leadingValue w.exponent z:K)*a^p.1*b^p.2)) := by
      apply List.map_congr_left
      intro w hw
      unfold actualZGroup
      rw [coeff_listSum]
      have he :
          (w.terms.map (fun t => (actualZTerm w.exponent t x y f g).coeff j)) =
          w.terms.map (fun t => if termPair w.exponent t ∈ S then
            (t.coefficient:K)*((leadingValue w.exponent z:K)*
              a^(termPair w.exponent t).1*b^(termPair w.exponent t).2) else 0) := by
        apply List.map_congr_left
        intro t ht
        have h := hLead w hw t ht
        by_cases hs : termPair w.exponent t ∈ S
        · have he := (hTop w hw t ht).mpr hs
          rw [ite_eq_left hs]
          rw [he] at h
          simpa only [termPair,mul_assoc] using h.2
        · rw [ite_eq_right hs]
          have hne : poleOrderOf m n w.exponent t ≠ j := fun he => hs ((hTop w hw t ht).mp he)
          exact h.1 j (lt_of_le_of_ne (hSupport w hw t ht) (Ne.symm hne))
      rw [he]
      exact sumByPairs (K:=K) w.exponent w.terms S
        (fun p => (leadingValue w.exponent z:K)*a^p.1*b^p.2)
    rw [heq,listSumFinsetComm]
    apply Finset.sum_congr rfl
    intro p _
    exact factorHeadCoeffs gs p z a b

/-- A genuine main group and the vanishing of the other tied groups
give the actual principal coefficient of the entire source polynomial. -/
theorem actualZPolyMainGroup [CharZero K] (gs : List ZJetGroup)
    (x y f g : LS K) (m n j : ℤ) (z : ℚ) (a b : K)
    (S : Finset (ℤ × ℤ)) (main : ℤ × ℤ) (q : ℚ)
    (hLead : ∀ w ∈ gs, ∀ t ∈ w.terms,
      PoleLead (poleOrderOf m n w.exponent t)
        ((t.coefficient:K)*(leadingValue w.exponent z:K)*
          a^(columnE w.exponent t)*b^(columnF w.exponent t))
        (actualZTerm w.exponent t x y f g))
    (hSupport : ∀ w ∈ gs, ∀ t ∈ w.terms, j ≤ poleOrderOf m n w.exponent t)
    (hTop : ∀ w ∈ gs, ∀ t ∈ w.terms,
      poleOrderOf m n w.exponent t = j ↔ termPair w.exponent t ∈ S)
    (hmem : main ∈ S)
    (hmain : evalCoeffs (headCoeffs gs main.1 main.2) z = q)
    (hother : ∀ p ∈ S, p ≠ main → evalCoeffs (headCoeffs gs p.1 p.2) z = 0) :
    PoleLead j ((q:K)*a^main.1*b^main.2) (actualZPoly gs x y f g) := by
  have h := actualZPolyLeadingGroups gs x y f g m n j z a b S hLead hSupport hTop
  refine ⟨h.1,?_⟩
  rw [h.2]
  calc
    _ = (evalCoeffs (headCoeffs gs main.1 main.2) z:K)*a^main.1*b^main.2 := by
      apply Finset.sum_eq_single main
      · intro p hp hne
        rw [hother p hp hne]
        simp
      · intro hn
        exact (hn hmem).elim
    _ = _ := by rw [hmain]

/-- Polynomial and explicit prefactor combined at a genuine pole.
The source support, equal-weight pairs, and leading group values are
the same exact rational certificates as in the finite-row proof. -/
theorem thirdPsiFromGroups [CharZero K] {x y f g : LS K} {m n : ℤ} {a b : K}
    (hm : 0 < m) (hmn : m < n) (h3 : 2*n < 3*m) (ha : a ≠ 0) (hb : b ≠ 0)
    (hx : PoleLead (-m) a x) (hy : PoleLead (-n) b y)
    (hf : PoleLead (2*m-1) (-(m:K)/a^2) f)
    (hg : PoleLead (2*n-1) (-(n:K)/b^2) g)
    (gs : List ZJetGroup) (S : Finset (ℤ × ℤ)) (q : ℚ)
    (hBound : ∀ w ∈ gs, w.exponent.k+3*w.exponent.ell+5*w.exponent.m+5*w.exponent.u ≤ 19)
    (hSupport : ∀ w ∈ gs, ∀ t ∈ w.terms,
      -26*m+10*n ≤ poleOrderOf m n w.exponent t)
    (hTop : ∀ w ∈ gs, ∀ t ∈ w.terms,
      poleOrderOf m n w.exponent t = -26*m+10*n ↔ termPair w.exponent t ∈ S)
    (hmem : (26,-10) ∈ S)
    (hmain : evalCoeffs (headCoeffs gs 26 (-10)) ((n:ℚ)/(m:ℚ)) = q)
    (hother : ∀ p ∈ S, p ≠ (26,-10) →
      evalCoeffs (headCoeffs gs p.1 p.2) ((n:ℚ)/(m:ℚ)) = 0) :
    PoleLead (-21) ((-(m:K))^21*(q:K))
      (Exclusive.psi x y f g (actualZPoly gs x y f g)) := by
  have hP := actualZPolyMainGroup gs x y f g m n (-26*m+10*n)
      ((n:ℚ)/(m:ℚ)) a b S (26,-10) q
      (fun w hw t _ => actualZTermLeading hm hmn h3 ha hb hx hy hf hg
        w.exponent t (hBound w hw)) hSupport hTop hmem hmain hother
  have hp : PoleLead (-26*m+10*n) ((q:K)*a^26/b^10) (actualZPoly gs x y f g) := by
    refine ⟨hP.1,?_⟩
    rw [hP.2]
    norm_num [zpow_neg, div_eq_mul_inv]
  exact thirdPsiPole hm hmn ha hb hx hy hf hg hp

end
end Conjectures.Erdos.P931.JetThirdCore

#print axioms Conjectures.Erdos.P931.JetThirdCore.actualZPoly_eq_grouped
#print axioms Conjectures.Erdos.P931.JetThirdCore.actualZTermLeading
#print axioms Conjectures.Erdos.P931.JetThirdCore.sumByPairs
#print axioms Conjectures.Erdos.P931.JetThirdCore.castHeadCoeffs
#print axioms Conjectures.Erdos.P931.JetThirdCore.actualZPolyLeadingGroups
#print axioms Conjectures.Erdos.P931.JetThirdCore.actualZPolyMainGroup
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdPsiFromGroups
