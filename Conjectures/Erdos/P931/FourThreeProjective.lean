module
public import Conjectures.Erdos.P931.ProjectiveTransportAffine
public import Conjectures.Erdos.P931.FourThreeZoom
public import Conjectures.Erdos.P931.FourThreeCases

@[expose] public section

/-!
# 4+3 transport from arbitrary projective parameter and affine labels

Only the seven supported interpolation witnesses remain outside this
transport. The original input is actual nonconstant rational functions,
their actual projective pole and preimage sets, and independent finite
arithmetic progressions. No choice of pole chart or label normalization
is an extra hypothesis.
-/
namespace Conjectures.Erdos.P931.ProjectiveTransport
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

def infinityMap (f : RatFunc K) (h : pOrder none f < 0) : InfinityPoleMap K where
  map := f
  degree_lt := by
    change -((f.num.natDegree : ℤ)-f.denom.natDegree) < 0 at h
    omega

omit [CharZero K] [DecidableEq K] [IsAlgClosed K] in
theorem infinityMap_degree (F : InfinityPoleMap K) :
    pDegree F.map = F.M := by
  unfold pDegree InfinityPoleMap.M
  exact max_eq_left (by exact_mod_cast F.degree_lt.le)

omit [CharZero K] [DecidableEq K] [IsAlgClosed K] in
theorem infinityMap_nonConstant (F : InfinityPoleMap K) :
    ∀ c : K, F.map ≠ RatFunc.C c := by
  intro c h
  have e := F.degree_lt
  simp [h] at e

omit [CharZero K] [IsAlgClosed K] in
theorem infinityMap_pPoles (F : InfinityPoleMap K) :
    pPoles F.map = insert none (finiteLift F.poles) := by
  have h : pOrder none F.map < 0 := by
    change infinityOrder F.map < 0
    unfold infinityOrder RatFunc.intDegree
    have e := F.degree_lt
    omega
  simp only [pPoles, h, ↓reduceIte, InfinityPoleMap.poles]

omit [CharZero K] [DecidableEq K] [IsAlgClosed K] in
theorem infinityMap_polePart_infty (F : InfinityPoleMap K) :
    polePart none F.map = (F.M : ℤ) - F.Q := by
  change max 0 (-infinityOrder F.map) = _
  rw [FourThree.mapInfinity, neg_neg, max_eq_right (FourThree.mapPositive F).le]

omit [CharZero K] [IsAlgClosed K] in
theorem infinityMap_polePart_finite (F : InfinityPoleMap K) (a : K) (ha : a ∈ F.poles) :
    polePart (some a) F.map = FourThree.pole F a := by
  change max 0 (-finiteOrder F.map a) = _
  rw [FourThree.poleOrder F a ha, neg_neg, max_eq_right (by positivity)]

omit [CharZero K] [DecidableEq K] [IsAlgClosed K] in
theorem infinityMap_order_shift (F : InfinityPoleMap K) (c : K) (P : Point K) :
    pOrder P (F.map-RatFunc.C c) =
      pOrder P (algebraMap K[X] (RatFunc K) (F.fiberPoly c)) -
        pOrder P (algebraMap K[X] (RatFunc K) F.map.denom) := by
  have hq := RatFunc.algebraMap_ne_zero F.map.denom_ne_zero
  have e : F.map-RatFunc.C c =
      algebraMap K[X] (RatFunc K) (F.fiberPoly c) / algebraMap K[X] (RatFunc K) F.map.denom := by
    conv_lhs => rw [← RatFunc.num_div_denom F.map]
    rw [InfinityPoleMap.fiberPoly,map_sub,map_mul,RatFunc.algebraMap_C,sub_div,
      mul_div_cancel_right₀ _ hq]
  rw [e,pOrder_div P (RatFunc.algebraMap_ne_zero (F.fiberPoly_ne_zero c)) hq]

omit [CharZero K] [IsAlgClosed K] in
theorem infinityMap_pMarks (F : InfinityPoleMap K) (S : Finset K) :
    pMarks F.map S = finiteLift (F.marks S) := by
  ext P
  rw [mem_pMarks _ (infinityMap_nonConstant F)]
  cases P with
  | none =>
    constructor
    · rintro ⟨c,_,hc⟩
      rw [infinityMap_order_shift,pOrder_poly,pOrder_poly,F.fiberPoly_degree] at hc
      change 0 < -(F.M : ℤ) - -(F.Q : ℤ) at hc
      have h := FourThree.mapPositive F
      omega
    · intro hc
      exact False.elim (none_not_mem_lift _ hc)
  | some a =>
    rw [some_mem_lift]
    constructor
    · rintro ⟨c,hc,h⟩
      rw [infinityMap_order_shift,pOrder_poly,pOrder_poly] at h
      change 0 < (rootMultiplicity a (F.fiberPoly c) : ℤ) - rootMultiplicity a F.map.denom at h
      have hm : 0 < rootMultiplicity a (F.fiberPoly c) := by omega
      exact Finset.mem_biUnion.mpr ⟨c,hc,Multiset.mem_toFinset.mpr
        ((mem_roots (F.fiberPoly_ne_zero c)).mpr ((rootMultiplicity_pos (F.fiberPoly_ne_zero c)).mp hm))⟩
    · intro h
      obtain ⟨c,hc,ha⟩ := Finset.mem_biUnion.mp h
      have he : (F.fiberPoly c).eval a = 0 :=
        (mem_roots (F.fiberPoly_ne_zero c)).mp (Multiset.mem_toFinset.mp ha)
      have hd : rootMultiplicity a F.map.denom = 0 :=
        rootMultiplicity_eq_zero (show ¬ F.map.denom.IsRoot a from F.fiber_eval_denom_ne_zero c a he)
      have hm := (rootMultiplicity_pos (F.fiberPoly_ne_zero c)).mpr he
      refine ⟨c,hc,?_⟩
      rw [infinityMap_order_shift,pOrder_poly,pOrder_poly]
      change 0 < (rootMultiplicity a (F.fiberPoly c) : ℤ) - rootMultiplicity a F.map.denom
      rw [hd,Nat.cast_zero,sub_zero]
      exact_mod_cast hm

def earlyLabels (a h : K) : Finset K := {a,a+h,a+2*h,a+3*h}
def lateLabels (b h : K) : Finset K := {b,b+h,b+2*h}

def scale (h : K) := 2/h
def shift (a h : K) (k : ℕ) := -(scale h)*a-k

omit [DecidableEq K] [IsAlgClosed K] in
theorem scale_ne {h : K} (hh : h ≠ 0) : scale h ≠ 0 :=
  div_ne_zero (by norm_num) hh

omit [CharZero K] [IsAlgClosed K] in
theorem earlyLabels_image (a h : K) (hh : h ≠ 0) :
    (earlyLabels a h).image (fun c => scale h*c+shift a h 3) = FourThree.early := by
  have h0 : scale h*a+shift a h 3 = -3 := by unfold shift; ring
  have h1 : scale h*(a+h)+shift a h 3 = -1 := by unfold shift scale; field_simp [hh]; ring
  have h2 : scale h*(a+2*h)+shift a h 3 = 1 := by unfold shift scale; field_simp [hh]; ring
  have h3 : scale h*(a+3*h)+shift a h 3 = 3 := by unfold shift scale; field_simp [hh]; ring
  simp [earlyLabels, FourThree.early, h0,h1,h2,h3]

omit [CharZero K] [IsAlgClosed K] in
theorem lateLabels_image (a h : K) (hh : h ≠ 0) :
    (lateLabels a h).image (fun c => scale h*c+shift a h 2) = FourThree.late := by
  have h0 : scale h*a+shift a h 2 = -2 := by unfold shift; ring
  have h1 : scale h*(a+h)+shift a h 2 = 0 := by unfold shift scale; field_simp [hh]; ring
  have h2 : scale h*(a+2*h)+shift a h 2 = 2 := by unfold shift scale; field_simp [hh]; ring
  simp [lateLabels, FourThree.late, h0,h1,h2]

def normalizedMap (base : Point K) (f : RatFunc K) (a h : K) (k : ℕ) : RatFunc K :=
  affine (scale h) (shift a h k) (parameterChange base f)

theorem normalized_polePart (base P : Point K) (f : RatFunc K) (hf : ∀ c : K, f ≠ RatFunc.C c)
    (a h : K) (hh : h ≠ 0) (k : ℕ) :
    polePart P (normalizedMap base f a h k) = polePart (pointChange base P) f := by
  have h0 : f ≠ 0 := by simpa only [map_zero] using hf 0
  rw [normalizedMap,affine_polePart _ _ (scale_ne hh) _ (parameterChange_nonConstant base f hf),
    polePart_change base P h0]

theorem normalized_pPoles (base : Point K) (f : RatFunc K) (hf : ∀ c : K, f ≠ RatFunc.C c)
    (a h : K) (hh : h ≠ 0) (k : ℕ) :
    (pPoles (normalizedMap base f a h k)).map (pointChange base).toEmbedding = pPoles f := by
  have h0 : f ≠ 0 := by simpa only [map_zero] using hf 0
  rw [normalizedMap,affine_pPoles _ _ (scale_ne hh) _ (parameterChange_nonConstant base f hf),
    pPoles_change base h0]

theorem normalized_pDegree (base : Point K) (f : RatFunc K) (hf : ∀ c : K, f ≠ RatFunc.C c)
    (a h : K) (hh : h ≠ 0) (k : ℕ) :
    pDegree (normalizedMap base f a h k) = pDegree f := by
  have h0 : f ≠ 0 := by simpa only [map_zero] using hf 0
  rw [normalizedMap,affine_pDegree _ _ (scale_ne hh) _ (parameterChange_nonConstant base f hf),
    pDegree_change base h0]

theorem normalized_pMarks (base : Point K) (f : RatFunc K) (hf : ∀ c : K, f ≠ RatFunc.C c)
    (a h : K) (hh : h ≠ 0) (k : ℕ) (S : Finset K) :
    (pMarks (normalizedMap base f a h k) (S.image (fun c => scale h*c+shift a h k))).map
      (pointChange base).toEmbedding = pMarks f S := by
  rw [normalizedMap,affine_pMarks _ _ (scale_ne hh) _ (parameterChange_nonConstant base f hf),
    pMarks_change base hf]

theorem normalized_infty (base : Point K) (f : RatFunc K) (hf : ∀ c : K, f ≠ RatFunc.C c)
    (hb : base ∈ pPoles f) (a h : K) (hh : h ≠ 0) (k : ℕ) :
    pOrder none (normalizedMap base f a h k) < 0 := by
  have h0 : f ≠ 0 := by simpa only [map_zero] using hf 0
  have e := normalized_polePart base none f hf a h hh k
  rw [pointChange_infinity] at e
  have hb' := (mem_pPoles f h0 base).mp hb
  unfold polePart at e
  omega

def symmetricDifference {α : Type*} [DecidableEq α] (S T : Finset α) : Finset α :=
  (S \ T) ∪ (T \ S)

theorem map_symmetricDifference {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (S T : Finset α) :
    (symmetricDifference S T).map e =
      symmetricDifference (S.map e) (T.map e) := by
  simp only [symmetricDifference,Finset.map_union,Finset.map_sdiff]

/-- The input geometry of the 4+3 branch expressed entirely with
actual rational functions on P^1. Each witness is an actual weight-
 and Taylor-verified system, not an assumption of a contradiction. -/
theorem projectiveSlopeCriterion
    (f g : RatFunc K) (hf : ∀ c : K, f ≠ RatFunc.C c) (hg : ∀ c : K, g ≠ RatFunc.C c)
    (a h b j : K) (hh : h ≠ 0) (hj : j ≠ 0)
    (hp : pPoles f = pPoles g)
    (hbudget : (pPoles f).card +
      (symmetricDifference (pMarks f (earlyLabels a h)) (pMarks g (lateLabels b j))).card ≤ 2)
    (hproper : ∀ P ∈ pPoles f, polePart P g * pDegree f = pDegree g * polePart P f)
    {ι : Type*} {n : ℕ}
    (A B : ℕ) (s : Finset ι) (w : ι → K) (l : ι → FourThree.Col n) (c : FourThree.Col n)
    (hn : 0 < n) (hc : c.t = 0)
    (ht : FourThree.jets A B (FourThree.withTop s) (FourThree.plus 1 w) (FourThree.plus c l))
    (hw : FourThree.admissible (pDegree f) (pDegree g) A B s l c) : False := by
  obtain ⟨base,hbase⟩ := pPoles_nonempty f hf
  have hbaseG : base ∈ pPoles g := hp ▸ hbase
  let F := infinityMap (normalizedMap base f a h 3) (normalized_infty base f hf hbase a h hh 3)
  let G := infinityMap (normalizedMap base g b j 2) (normalized_infty base g hg hbaseG b j hj 2)
  let e := (pointChange base).toEmbedding
  have pf : (pPoles F.map).map e = pPoles f := normalized_pPoles base f hf a h hh 3
  have pg : (pPoles G.map).map e = pPoles g := normalized_pPoles base g hg b j hj 2
  have pfpg : pPoles F.map = pPoles G.map := (Finset.map_injective e) (pf.trans (hp.trans pg.symm))
  have hP : F.poles = G.poles := by
    ext t
    calc
      t ∈ F.poles ↔ some t ∈ pPoles F.map := by rw [infinityMap_pPoles]; simp
      _ ↔ some t ∈ pPoles G.map := by rw [pfpg]
      _ ↔ t ∈ G.poles := by rw [infinityMap_pPoles]; simp
  have mf : (pMarks F.map FourThree.early).map e = pMarks f (earlyLabels a h) := by
    rw [← earlyLabels_image a h hh]
    exact normalized_pMarks base f hf a h hh 3 (earlyLabels a h)
  have mg : (pMarks G.map FourThree.late).map e = pMarks g (lateLabels b j) := by
    rw [← lateLabels_image b j hj]
    exact normalized_pMarks base g hg b j hj 2 (lateLabels b j)
  have degreeF : (F.M : ℤ) = pDegree f :=
    (infinityMap_degree F).symm.trans (normalized_pDegree base f hf a h hh 3)
  have degreeG : (G.M : ℤ) = pDegree g :=
    (infinityMap_degree G).symm.trans (normalized_pDegree base g hg b j hj 2)
  have cPole : (pPoles f).card = F.poles.card + 1 := by
    rw [← pf,Finset.card_map,infinityMap_pPoles,Finset.card_insert_of_notMem (none_not_mem_lift _),
      finiteLift,Finset.card_map]
  have cExclusive :
      (symmetricDifference (pMarks f (earlyLabels a h)) (pMarks g (lateLabels b j))).card =
        (symmetricDifference (F.marks FourThree.early) (G.marks FourThree.late)).card := by
    rw [← mf, ← mg, ← map_symmetricDifference, Finset.card_map, infinityMap_pMarks F,
      infinityMap_pMarks G]
    unfold finiteLift
    rw [← map_symmetricDifference, Finset.card_map]
  have hE : (FourThree.exceptional F G).card ≤ 1 := by
    rw [cPole,cExclusive] at hbudget
    have t := Finset.card_union_le F.poles (symmetricDifference (F.marks FourThree.early) (G.marks FourThree.late))
    change (F.poles ∪ symmetricDifference (F.marks FourThree.early) (G.marks FourThree.late)).card ≤ 1
    omega
  have pF (P : Point K) : polePart P F.map = polePart (pointChange base P) f :=
    normalized_polePart base P f hf a h hh 3
  have pG (P : Point K) : polePart P G.map = polePart (pointChange base P) g :=
    normalized_polePart base P g hg b j hj 2
  have hinf : ((G.M:ℤ)-G.Q)*F.M = (G.M:ℤ)*((F.M:ℤ)-F.Q) := by
    rw [← infinityMap_polePart_infty G, ← infinityMap_polePart_infty F, pG, pF,
      pointChange_infinity, degreeF, degreeG]
    exact hproper base hbase
  have hfin : ∀ t ∈ F.poles,
      (FourThree.pole G t : ℤ)*F.M = (G.M:ℤ)*FourThree.pole F t := by
    intro t ht
    have htg : t ∈ G.poles := hP ▸ ht
    have hQ : pointChange base (some t) ∈ pPoles f := by
      rw [← pf]
      exact Finset.mem_map.mpr ⟨some t, by rw [infinityMap_pPoles]; simp [ht], rfl⟩
    rw [← infinityMap_polePart_finite G t htg, ← infinityMap_polePart_finite F t ht,
      pF,pG,degreeF,degreeG]
    exact hproper _ hQ
  rw [← degreeF, ← degreeG] at hw
  exact FourThree.slopeCriterion F G hP hE hinf hfin A B s w l c hn hc ht hw


/-- The precise remaining certificate interface. Coordinates are actual
elements of K; the Taylor vanishing is for the original finite
coefficient sums with the top coefficient one. -/
def ActualWitness (M D : ℤ) (n A B : ℕ) : Prop :=
  ∃ (s : Finset ℕ) (w : ℕ → K) (l : ℕ → FourThree.Col n) (c : FourThree.Col n),
    0 < n ∧ c.t = 0 ∧
    FourThree.jets A B (FourThree.withTop s) (FourThree.plus 1 w) (FourThree.plus c l) ∧
    FourThree.admissible M D A B s l c

structure SevenSystems (M D : ℤ) : Prop where
  first : 5*D < 6*M → ActualWitness (K := K) M D 15 2 4
  second : 5*D = 6*M → ActualWitness (K := K) M D 16 3 4
  third : 6*M < 5*D → 3*D < 4*M → ActualWitness (K := K) M D 20 4 5
  fourth : 3*D = 4*M → ActualWitness (K := K) M D 21 5 4
  fifth : 4*M < 3*D → 2*D < 3*M → ActualWitness (K := K) M D 18 4 3
  sixth : 2*D = 3*M → ActualWitness (K := K) M D 19 6 3
  seventh : 3*M < 2*D → ActualWitness (K := K) M D 21 6 3

/-- Exactly the seven matrix-witness obligations suffice; the entire
arbitrary-coordinate geometry, including the resonant slope and
possible exclusive point, is transferred by the proved bridge. -/
theorem projectiveSevenCriterion
    (f g : RatFunc K) (hf : ∀ c : K, f ≠ RatFunc.C c) (hg : ∀ c : K, g ≠ RatFunc.C c)
    (a h b j : K) (hh : h ≠ 0) (hj : j ≠ 0)
    (hp : pPoles f = pPoles g)
    (hbudget : (pPoles f).card +
      (symmetricDifference (pMarks f (earlyLabels a h)) (pMarks g (lateLabels b j))).card ≤ 2)
    (hproper : ∀ P ∈ pPoles f, polePart P g * pDegree f = pDegree g * polePart P f)
    (hs : pDegree f < pDegree g) (hu : pDegree g < 2*pDegree f)
    (systems : SevenSystems (K := K) (pDegree f) (pDegree g)) : False := by
  have close {n A B : ℕ} (w : ActualWitness (K := K) (pDegree f) (pDegree g) n A B) : False := by
    obtain ⟨s,w,l,c,hn,hc,ht,hw⟩ := w
    exact projectiveSlopeCriterion f g hf hg a h b j hh hj hp hbudget hproper A B s w l c hn hc ht hw
  rcases FourThree.cover hs hu with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact close (systems.first h1.1)
  · exact close (systems.second h2.1)
  · exact close (systems.third h3.1 h3.2.1)
  · exact close (systems.fourth h4.1)
  · exact close (systems.fifth h5.1 h5.2.1)
  · exact close (systems.sixth h6.1)
  · exact close (systems.seventh h7.1)

#print axioms projectiveSevenCriterion

#print axioms infinityMap_pMarks
#print axioms normalized_pMarks
#print axioms projectiveSlopeCriterion
end
end Conjectures.Erdos.P931.ProjectiveTransport
