module
public import Erdos931.Geometry.Projective.ProjectiveTransportAffine
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderCriterion

@[expose] public section

/-!
# Arbitrary projective coordinates and independent AP labels
A common pole may be placed at infinity. Both target arithmetic
progressions are centered independently, preserving all actual
marked preimages and pole orders, degrees and loss budget.
-/
namespace Conjectures.Erdos.P931.GeneralFirstOrder
open ProjectiveTransport Polynomial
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
  rw [mapInfinity, neg_neg, max_eq_right (mapPositive F).le]

omit [CharZero K] [IsAlgClosed K] in
theorem infinityMap_polePart_finite (F : InfinityPoleMap K) (a : K) (ha : a ∈ F.poles) :
    polePart (some a) F.map = pole F a := by
  change max 0 (-finiteOrder F.map a) = _
  rw [poleOrder F a ha, neg_neg, max_eq_right (by positivity)]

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
      have h := mapPositive F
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

def apLabels (a h : K) (k : ℕ) : Finset K :=
  (Finset.range k).image (fun i : ℕ => a+(i:K)*h)

def centeredLabels (k : ℕ) : Finset K :=
  (Finset.range k).image (fun i : ℕ => 2*(i:K)+1-(k:K))

omit [IsAlgClosed K] in
theorem cards (k : ℕ) : (centeredLabels (K := K) k).card = k := by
  unfold centeredLabels
  rw [Finset.card_image_of_injective _ (by
    intro i j e
    have h : (2:K)*(i:K) = 2*(j:K) := by linear_combination e
    exact_mod_cast (mul_left_cancel₀ (by norm_num : (2:K) ≠ 0) h)),Finset.card_range]

def scale (h : K) := 2/h
def shift (a h : K) (k : ℕ) := -(scale h)*a+1-k

omit [DecidableEq K] [IsAlgClosed K] in
theorem scale_ne {h : K} (hh : h ≠ 0) : scale h ≠ 0 :=
  div_ne_zero (by norm_num) hh

omit [CharZero K] [IsAlgClosed K] in
theorem apLabels_image (a h : K) (k : ℕ) (hh : h ≠ 0) :
    (apLabels a h k).image (fun c => scale h*c+shift a h k) = centeredLabels k := by
  unfold apLabels centeredLabels
  rw [Finset.image_image]
  apply Finset.image_congr
  intro i _
  change scale h * (a+(i:K)*h) + shift a h k = 2*(i:K)+1-(k:K)
  unfold shift scale
  field_simp [hh]
  ring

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

/-- The input geometry of the general first-order branch expressed entirely with
actual rational functions on P^1. Each witness is an actual weight-
 and Taylor-verified system, not an assumption of a contradiction. -/
theorem projectiveSlopeCriterion
    (f g : RatFunc K) (hf : ∀ c : K, f ≠ RatFunc.C c) (hg : ∀ c : K, g ≠ RatFunc.C c)
    (a h b j : K) (hh : h ≠ 0) (hj : j ≠ 0)
    (k l' : ℕ)
    (hp : pPoles f = pPoles g)
    (hbudget : (pPoles f).card +
      (symmetricDifference (pMarks f (apLabels a h k)) (pMarks g (apLabels b j l'))).card ≤ 2)
    (hproper : ∀ P ∈ pPoles f, polePart P g * pDegree f = pDegree g * polePart P f)
    {ι : Type*} {n : ℕ}
    (A B : ℕ) (s : Finset ι) (w : ι → K) (l : ι → Col n) (c : Col n)
    (ht : TaylorOK (centeredLabels k) (centeredLabels l') A B (withTop s) (plus 1 w) (plus c l))
    (hw : admissible k l' (pDegree f) (pDegree g) A B s l c) : False := by
  obtain ⟨base,hbase⟩ := pPoles_nonempty f hf
  have hbaseG : base ∈ pPoles g := hp ▸ hbase
  let F := infinityMap (normalizedMap base f a h k) (normalized_infty base f hf hbase a h hh k)
  let G := infinityMap (normalizedMap base g b j l') (normalized_infty base g hg hbaseG b j hj l')
  let e := (pointChange base).toEmbedding
  have pf : (pPoles F.map).map e = pPoles f := normalized_pPoles base f hf a h hh k
  have pg : (pPoles G.map).map e = pPoles g := normalized_pPoles base g hg b j hj l'
  have pfpg : pPoles F.map = pPoles G.map := (Finset.map_injective e) (pf.trans (hp.trans pg.symm))
  have hP : F.poles = G.poles := by
    ext t
    calc
      t ∈ F.poles ↔ some t ∈ pPoles F.map := by rw [infinityMap_pPoles]; simp
      _ ↔ some t ∈ pPoles G.map := by rw [pfpg]
      _ ↔ t ∈ G.poles := by rw [infinityMap_pPoles]; simp
  have mf : (pMarks F.map (centeredLabels k)).map e = pMarks f (apLabels a h k) := by
    rw [← apLabels_image a h k hh]
    exact normalized_pMarks base f hf a h hh k (apLabels a h k)
  have mg : (pMarks G.map (centeredLabels l')).map e = pMarks g (apLabels b j l') := by
    rw [← apLabels_image b j l' hj]
    exact normalized_pMarks base g hg b j hj l' (apLabels b j l')
  have degreeF : (F.M : ℤ) = pDegree f :=
    (infinityMap_degree F).symm.trans (normalized_pDegree base f hf a h hh k)
  have degreeG : (G.M : ℤ) = pDegree g :=
    (infinityMap_degree G).symm.trans (normalized_pDegree base g hg b j hj l')
  have cPole : (pPoles f).card = F.poles.card + 1 := by
    rw [← pf,Finset.card_map,infinityMap_pPoles,Finset.card_insert_of_notMem (none_not_mem_lift _),
      finiteLift,Finset.card_map]
  have cExclusive :
      (symmetricDifference (pMarks f (apLabels a h k)) (pMarks g (apLabels b j l'))).card =
        (symmetricDifference (F.marks (centeredLabels k)) (G.marks (centeredLabels l'))).card := by
    rw [← mf, ← mg, ← map_symmetricDifference, Finset.card_map, infinityMap_pMarks F,
      infinityMap_pMarks G]
    unfold finiteLift
    rw [← map_symmetricDifference, Finset.card_map]
  have hE : (exceptional (centeredLabels k) (centeredLabels l') F G).card ≤ 1 := by
    rw [cPole,cExclusive] at hbudget
    have t := Finset.card_union_le F.poles (symmetricDifference (F.marks (centeredLabels k)) (G.marks (centeredLabels l')))
    change (F.poles ∪ symmetricDifference (F.marks (centeredLabels k)) (G.marks (centeredLabels l'))).card ≤ 1
    omega
  have pF (P : Point K) : polePart P F.map = polePart (pointChange base P) f :=
    normalized_polePart base P f hf a h hh k
  have pG (P : Point K) : polePart P G.map = polePart (pointChange base P) g :=
    normalized_polePart base P g hg b j hj l'
  have hinf : ((G.M:ℤ)-G.Q)*F.M = (G.M:ℤ)*((F.M:ℤ)-F.Q) := by
    rw [← infinityMap_polePart_infty G, ← infinityMap_polePart_infty F, pG, pF,
      pointChange_infinity, degreeF, degreeG]
    exact hproper base hbase
  have hfin : ∀ t ∈ F.poles,
      (pole G t : ℤ)*F.M = (G.M:ℤ)*pole F t := by
    intro t ht
    have htg : t ∈ G.poles := hP ▸ ht
    have hQ : pointChange base (some t) ∈ pPoles f := by
      rw [← pf]
      exact Finset.mem_map.mpr ⟨some t, by rw [infinityMap_pPoles]; simp [ht], rfl⟩
    rw [← infinityMap_polePart_finite G t htg, ← infinityMap_polePart_finite F t ht,
      pF,pG,degreeF,degreeG]
    exact hproper _ hQ
  rw [← degreeF, ← degreeG] at hw
  rw [show k = (centeredLabels (K := K) k).card from (cards k).symm,
    show l' = (centeredLabels (K := K) l').card from (cards l').symm] at hw
  exact slopeCriterion (centeredLabels k) (centeredLabels l') F G hP hE hinf hfin A B s w l c ht hw



#print axioms projectiveSlopeCriterion
#print axioms apLabels_image
#print axioms cards
end
end Conjectures.Erdos.P931.GeneralFirstOrder

