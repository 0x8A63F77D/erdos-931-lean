module
public import Conjectures.Erdos.P931.GlobalTripleClosure
public import Conjectures.Erdos.P931.GlobalTriplePole
public import Conjectures.Erdos.P931.SeriesThirdPoleGroups

@[expose] public section

/-! A single source list of integer coefficients is used at all finite
points and in both pole charts. The only remaining premises are the
finite rational row/leading-group certificates and the actual
geometric normalization hypotheses. -/
namespace Conjectures.Erdos.P931
open JetThirdCore SeriesTaylorSemanticBridge
open scoped LaurentSeries
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def triplePoleOK (gs : List ZJetGroup) (m n : ℤ) : Prop :=
  ∃ (S : Finset (ℤ × ℤ)) (q : ℚ), 0 < q ∧
    (∀ w ∈ gs, ∀ t ∈ w.terms, -26*m+10*n ≤ poleOrderOf m n w.exponent t) ∧
    (∀ w ∈ gs, ∀ t ∈ w.terms,
      poleOrderOf m n w.exponent t = -26*m+10*n ↔ termPair w.exponent t ∈ S) ∧
    (26,-10) ∈ S ∧
    evalCoeffs (headCoeffs gs 26 (-10)) ((n:ℚ)/(m:ℚ)) = q ∧
    (∀ p ∈ S, p ≠ (26,-10) →
      evalCoeffs (headCoeffs gs p.1 p.2) ((n:ℚ)/(m:ℚ)) = 0)

def tripleZWeightsOK (gs : List ZJetGroup) : Prop :=
  ∀ w ∈ gs, w.exponent.k+3*w.exponent.ell+5*w.exponent.m+5*w.exponent.u ≤ 19

theorem tripleZWeights_sound (gs : List ZJetGroup) (hw : tripleZWeightsOK gs) :
    tripleWeightsOK (gs.map ZJetGroup.toQ) := by
  intro w h
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
  exact hw g hg

omit [CharZero K] in
theorem tripleSharedPsi_eq_exclusive (x y f g p : LS K) :
    tripleSharedPsi x y f g p = Exclusive.psi x y f g p := by
  unfold tripleSharedPsi Exclusive.psi Exclusive.roots
  ring

theorem actualTriplePoleCoefficient (gs : List ZJetGroup)
    (hw : tripleZWeightsOK gs) (m n : ℤ) (hc : triplePoleOK gs m n)
    (hm : 0 < m) (hmn : m < n) (h3 : 2*n < 3*m)
    (x y : LS K) (a b : K)
    (hx : PoleLead (-m) a x) (hy : PoleLead (-n) b y)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    let f := LaurentSeries.derivative K x / (x^3-x)
    let g := LaurentSeries.derivative K y / (y^3-y)
    ∃ q' : ℚ, q' < 0 ∧
      PoleLead (-21) (algebraMap ℚ K q')
        (tripleSharedPsi x y f g
          (actualGroupedEvaluation (rationalTaylorCoeffHom K) (gs.map ZJetGroup.toQ)
            (x^2) (y^2) (seriesR f g) (seriesS f g) (seriesT f g) (seriesU f g))) := by
  dsimp only
  let f := LaurentSeries.derivative K x / (x^3-x)
  let g := LaurentSeries.derivative K y / (y^3-y)
  obtain ⟨S,q,hq,hSupport,hTop,hmem,hmain,hother⟩ := hc
  have hfx := poleLogLeading hm hx.1 (show x.coeff (-m) ≠ 0 by rw [hx.2]; exact ha)
  have hgy := poleLogLeading (show 0 < n by omega) hy.1 (show y.coeff (-n) ≠ 0 by rw [hy.2]; exact hb)
  have hf : PoleLead (2*m-1) (-(m:K)/a^2) f := by
    dsimp only at hfx
    rw [hx.2] at hfx
    exact hfx
  have hg : PoleLead (2*n-1) (-(n:K)/b^2) g := by
    dsimp only at hgy
    rw [hy.2] at hgy
    exact hgy
  have h := thirdPsiFromGroups hm hmn h3 ha hb hx hy hf hg gs S q hw hSupport hTop hmem hmain hother
  rw [actualZPoly_eq_grouped (rationalTaylorCoeffHom K), exclusiveS_eq, exclusiveT_eq, exclusiveU_eq] at h
  let q' : ℚ := (-(m:ℚ))^21*q
  have hq' : q' < 0 := by
    dsimp [q']
    have hmQ : 0 < (m:ℚ) := by exact_mod_cast hm
    have hh := pow_pos hmQ 21
    rw [show (-(m:ℚ))^21 = -((m:ℚ)^21) by ring]
    exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hh) hq
  refine ⟨q',hq',?_⟩
  have hcast : algebraMap ℚ K q' = (-(m:K))^21*(q:K) := by
    calc
      algebraMap ℚ K q' = (-(m:K))^21 * algebraMap ℚ K q := by
        dsimp [q']
        rw [map_mul,map_pow,map_neg,map_intCast]
      _ = _ := congrArg (fun c : K => (-(m:K))^21*c) (eq_ratCast (algebraMap ℚ K) q)
  rw [hcast, tripleSharedPsi_eq_exclusive]
  rw [← seriesR_exclusive] at h
  exact h

variable [DecidableEq K]

theorem actualTripleInfinityCoefficient (gs : List ZJetGroup) (hw : tripleZWeightsOK gs)
    (F G : InfinityPoleMap K)
    (m n : ℤ)
    (hM : m = (F.map.num.natDegree : ℤ) - F.map.denom.natDegree)
    (hN : n = (G.map.num.natDegree : ℤ) - G.map.denom.natDegree)
    (hmn : m < n) (h3 : 2*n < 3*m) (hc : triplePoleOK gs m n) :
    ∃ q' : ℚ, q' < 0 ∧
      PoleLead (-21) (algebraMap ℚ K q')
        (inverseJacobian^21 * infRatAlg (tripleAux (gs.map ZJetGroup.toQ) F G)) := by
  have hF := actualInfinityPole F
  have hG := actualInfinityPole G
  dsimp only at hF hG
  rw [← hM] at hF
  rw [← hN] at hG
  have h := actualTriplePoleCoefficient gs hw m n hc hF.1 hmn h3
    (infRatAlg F.map) (infRatAlg G.map) _ _ hF.2.1 hG.2.1 hF.2.2 hG.2.2
  rw [tripleAux, infTriplePsi, inverseMarkedLog, inverseMarkedLog]
  exact h

theorem actualTripleFiniteCoefficient (gs : List ZJetGroup) (hw : tripleZWeightsOK gs)
    (F G : InfinityPoleMap K) (t : K) (hF : t ∈ F.poles) (hG : t ∈ G.poles)
    (m n : ℤ)
    (hM : m = (Polynomial.rootMultiplicity t F.map.denom : ℤ))
    (hN : n = (Polynomial.rootMultiplicity t G.map.denom : ℤ))
    (hmn : m < n) (h3 : 2*n < 3*m) (hc : triplePoleOK gs m n) :
    ∃ q' : ℚ, q' < 0 ∧
      PoleLead (-21) (algebraMap ℚ K q')
        (ratLocalSeries t (tripleAux (gs.map ZJetGroup.toQ) F G)) := by
  have hF' := actualFinitePole F t hF
  have hG' := actualFinitePole G t hG
  dsimp only at hF' hG'
  rw [← hM] at hF'
  rw [← hN] at hG'
  have h := actualTriplePoleCoefficient gs hw m n hc hF'.1 hmn h3
    (localRatAlg t F.map) (localRatAlg t G.map) _ _ hF'.2.1 hG'.2.1 hF'.2.2 hG'.2.2
  rw [← localRatAlg_eq, tripleAux, localTriplePsi, localMarkedLog, localMarkedLog]
  exact h

variable [IsAlgClosed K]

/-- The normalized geometric rigidity theorem with only arithmetic
source-list checks remaining. The same slope is assumed at the two
actual poles, as in the paper. -/
theorem tripleRigidity_from_certificates
    (gs : List ZJetGroup) (hw : tripleZWeightsOK gs)
    (hrows : tripleFiniteRowsOK (gs.map ZJetGroup.toQ))
    (F G : InfinityPoleMap K)
    (hP : F.poles = G.poles)
    (hcard : (tripleExclusiveMarks F G).card ≤ 1)
    (m n : ℤ)
    (hM : m = (F.map.num.natDegree : ℤ) - F.map.denom.natDegree)
    (hN : n = (G.map.num.natDegree : ℤ) - G.map.denom.natDegree)
    (hmn : m < n) (h3 : 2*n < 3*m) (hc : triplePoleOK gs m n)
    (hcase : F.poles = ∅ ∨
      (F.poles = {0} ∧ tripleExclusiveMarks F G = ∅ ∧
        let m0 := (Polynomial.rootMultiplicity 0 F.map.denom : ℤ)
        let n0 := (Polynomial.rootMultiplicity 0 G.map.denom : ℤ)
        m0 < n0 ∧ 2*n0 < 3*m0 ∧ triplePoleOK gs m0 n0)) : False := by
  obtain ⟨qi,hqi,hi⟩ := actualTripleInfinityCoefficient gs hw F G m n hM hN hmn h3 hc
  rcases hcase with hEmpty | ⟨hZero,hEx,hlocal⟩
  · apply tripleAux_singlePole_impossible _ (tripleZWeights_sound gs hw) hrows F G hP hEmpty hcard hi.1
    rw [hi.2]
    exact fun h => (ne_of_lt hqi) ((algebraMap ℚ K).injective (h.trans (map_zero _).symm))
  · dsimp only at hlocal
    have hF : (0:K) ∈ F.poles := by simp [hZero]
    have hG : (0:K) ∈ G.poles := by simpa only [← hP] using hF
    obtain ⟨q0,hq0,h0⟩ := actualTripleFiniteCoefficient gs hw F G 0 hF hG _ _ rfl rfl hlocal.1 hlocal.2.1 hlocal.2.2
    exact tripleAux_twoPole_impossible _ (tripleZWeights_sound gs hw) hrows F G hP hZero hEx
      h0.1 hi.1 q0 qi hq0 hqi h0.2 hi.2


/-- A normalized two-map statement with the geometric hypotheses of
the three-label rigidity problem and one certified common slope. The
certificate is uniform in the actual positive pole multiplicities. -/
theorem tripleNormalizedRigidity_from_certificates
    (gs : List ZJetGroup) (hw : tripleZWeightsOK gs)
    (hrows : tripleFiniteRowsOK (gs.map ZJetGroup.toQ))
    (F G : InfinityPoleMap K) (hP : F.poles = G.poles)
    (hshape : F.poles = ∅ ∨ F.poles = {0})
    (hcard : (tripleExclusiveMarks F G).card + F.poles.card ≤ 1)
    (z : ℚ) (hz1 : 1 < z) (hz3 : z < 3/2)
    (hRatioInf :
      ((G.map.num.natDegree : ℚ) - G.map.denom.natDegree) /
        ((F.map.num.natDegree : ℚ) - F.map.denom.natDegree) = z)
    (hRatio0 : (0:K) ∈ F.poles →
      (Polynomial.rootMultiplicity 0 G.map.denom : ℚ) /
        (Polynomial.rootMultiplicity 0 F.map.denom : ℚ) = z)
    (hcert : ∀ m n : ℤ, 0 < m → (n:ℚ)/(m:ℚ) = z → triplePoleOK gs m n) :
    False := by
  have hslope (m n : ℤ) (hm : 0 < m) (hr : (n:ℚ)/(m:ℚ) = z) :
      m < n ∧ 2*n < 3*m := by
    have hmQ : 0 < (m:ℚ) := by exact_mod_cast hm
    have h1 : (1:ℚ) < (n:ℚ)/(m:ℚ) := by rw [hr]; exact hz1
    have h2 : (n:ℚ)/(m:ℚ) < (3:ℚ)/2 := by rw [hr]; exact hz3
    have h1' := (lt_div_iff₀ hmQ).mp h1
    have h2' := (div_lt_iff₀ hmQ).mp h2
    constructor
    · exact_mod_cast (show (m:ℚ) < (n:ℚ) by linarith)
    · exact_mod_cast (show 2*(n:ℚ) < 3*(m:ℚ) by linarith)
  let m : ℤ := (F.map.num.natDegree : ℤ) - F.map.denom.natDegree
  let n : ℤ := (G.map.num.natDegree : ℤ) - G.map.denom.natDegree
  have hm : 0 < m := by
    dsimp [m]
    exact sub_pos.mpr (by exact_mod_cast F.degree_lt)
  have hr : (n:ℚ)/(m:ℚ) = z := by
    dsimp [m,n]
    push_cast; exact hRatioInf
  have hsl := hslope m n hm hr
  apply tripleRigidity_from_certificates gs hw hrows F G hP (by omega) m n rfl rfl
    hsl.1 hsl.2 (hcert m n hm hr)
  rcases hshape with hEmpty | hZero
  · exact Or.inl hEmpty
  · right
    have hfc : F.poles.card = 1 := by simp [hZero]
    have he : tripleExclusiveMarks F G = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    refine ⟨hZero,he,?_⟩
    dsimp only
    let m0 := (Polynomial.rootMultiplicity 0 F.map.denom : ℤ)
    let n0 := (Polynomial.rootMultiplicity 0 G.map.denom : ℤ)
    have hp : (0:K) ∈ F.poles := by simp [hZero]
    have h0 := (actualFinitePole F 0 hp).1
    have hr0 : (n0:ℚ)/(m0:ℚ) = z := by
      dsimp [m0,n0]
      push_cast; exact hRatio0 hp
    have hsl0 := hslope m0 n0 h0 hr0
    exact ⟨hsl0.1,hsl0.2,hcert m0 n0 h0 hr0⟩

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.actualTriplePoleCoefficient
#print axioms Conjectures.Erdos.P931.actualTripleInfinityCoefficient
#print axioms Conjectures.Erdos.P931.actualTripleFiniteCoefficient

#print axioms Conjectures.Erdos.P931.tripleRigidity_from_certificates

#print axioms Conjectures.Erdos.P931.tripleNormalizedRigidity_from_certificates
