module
public import Conjectures.Erdos.P931.ProjectiveInfinityMap
public import Conjectures.Erdos.P931.GlobalTripleCertificate

@[expose] public section

/-!
# 3+3 projective and independent affine normalization

Reuse the genuine rational-function projective order transform. A pair
of reciprocal charts also gives the translation that sends the possible
second finite common pole to zero, fixing infinity. No arithmetic
certificate is proved or altered in this module.
-/
namespace Conjectures.Erdos.P931.TripleProjective
open Polynomial ProjectiveTransport
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

/-- The actual translation by t0, as a composition of two already
verified reciprocal coordinate changes. -/
def shiftPoint (t0 : K) : Point K ≃ Point K :=
  (pointChange (some (0 : K))).trans (pointChange (some t0))

omit [CharZero K] [IsAlgClosed K] in
theorem shiftPoint_infty (t0 : K) : shiftPoint t0 none = none := by
  change chartPoint t0 (chartPoint 0 none) = none
  simp [chartPoint]

omit [CharZero K] [IsAlgClosed K] in
theorem shiftPoint_zero (t0 : K) : shiftPoint t0 (some 0) = some t0 := by
  change chartPoint t0 (chartPoint 0 (some 0)) = some t0
  simp [chartPoint]

def reparamPoint (base : Point K) (t0 : K) : Point K ≃ Point K :=
  (shiftPoint t0).trans (pointChange base)

def reparam (base : Point K) (t0 : K) : RatFunc K →ₐ[K] RatFunc K :=
  (parameterChange (some (0 : K))).comp ((parameterChange (some t0)).comp (parameterChange base))

omit [CharZero K] [IsAlgClosed K] in
theorem reparamPoint_infty (base : Point K) (t0 : K) : reparamPoint base t0 none = base := by
  change pointChange base (shiftPoint t0 none) = base
  rw [shiftPoint_infty,pointChange_infinity]

omit [CharZero K] in
theorem reparam_order (base P : Point K) (t0 : K) {f : RatFunc K} (hf : f ≠ 0) :
    pOrder P (reparam base t0 f) = pOrder (reparamPoint base t0 P) f := by
  have h1 : parameterChange base f ≠ 0 := (_root_.map_ne_zero (parameterChange base)).mpr hf
  have h2 : parameterChange (some t0) (parameterChange base f) ≠ 0 :=
    (_root_.map_ne_zero (parameterChange (some t0))).mpr h1
  change pOrder P (parameterChange (some (0:K)) (parameterChange (some t0) (parameterChange base f))) =
    pOrder (pointChange base (pointChange (some t0) (pointChange (some (0:K)) P))) f
  rw [parameterChange_order _ _ h2, parameterChange_order _ _ h1, parameterChange_order _ _ hf]

omit [CharZero K] [DecidableEq K] in
theorem reparam_nonConstant (base : Point K) (t0 : K) (f : RatFunc K)
    (hf : ∀ c : K, f ≠ RatFunc.C c) : ∀ c : K, reparam base t0 f ≠ RatFunc.C c :=
  parameterChange_nonConstant (some (0:K)) _ (parameterChange_nonConstant (some t0) _
    (parameterChange_nonConstant base f hf))

omit [CharZero K] [DecidableEq K] in
theorem reparam_const (base : Point K) (t0 c : K) : reparam base t0 (RatFunc.C c) = RatFunc.C c :=
  (reparam base t0).commutes c

omit [CharZero K] in
theorem reparam_pPoles (base : Point K) (t0 : K) {f : RatFunc K} (hf : f ≠ 0) :
    (pPoles (reparam base t0 f)).map (reparamPoint base t0).toEmbedding = pPoles f := by
  apply map_equiv_finset
  intro P
  rw [mem_pPoles _ ((_root_.map_ne_zero (reparam base t0)).mpr hf),
    mem_pPoles _ hf, reparam_order base P t0 hf]

omit [CharZero K] in
theorem reparam_pMarks (base : Point K) (t0 : K) {f : RatFunc K} (hf : ∀ c : K, f ≠ RatFunc.C c)
    (S : Finset K) :
    (pMarks (reparam base t0 f) S).map (reparamPoint base t0).toEmbedding = pMarks f S := by
  apply map_equiv_finset
  intro P
  rw [mem_pMarks _ (reparam_nonConstant base t0 f hf), mem_pMarks _ hf]
  have e (c : K) : pOrder P (reparam base t0 f - RatFunc.C c) =
      pOrder (reparamPoint base t0 P) (f-RatFunc.C c) := by
    calc
      _ = pOrder P (reparam base t0 (f-RatFunc.C c)) := by rw [map_sub,reparam_const]
      _ = _ := reparam_order base P t0 (sub_ne_zero.mpr (hf c))
  simp only [e]

omit [CharZero K] in
theorem reparam_pDegree (base : Point K) (t0 : K) {f : RatFunc K} (hf : f ≠ 0) :
    pDegree (reparam base t0 f) = pDegree f := by
  rw [pDegree_eq_sum _ ((_root_.map_ne_zero (reparam base t0)).mpr hf),
    pDegree_eq_sum _ hf, ← reparam_pPoles base t0 hf,Finset.sum_map]
  apply Finset.sum_congr rfl
  intro P _
  rw [polePart,polePart,reparam_order base P t0 hf]
  rfl

/- Any set of at most two projective points containing infinity is
contained in infinity together with a single finite value. -/
omit [CharZero K] [IsAlgClosed K] in
theorem selectSecond (S : Finset (Point K)) (hi : none ∈ S) (hc : S.card ≤ 2) :
    ∃ t : K, S ⊆ {none,some t} := by
  by_cases h : ∃ t : K, some t ∈ S
  · obtain ⟨t,ht⟩ := h
    have hsub : ({none,some t} : Finset (Point K)) ⊆ S := by
      intro p hp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact hi
      · exact ht
    have e := Finset.eq_of_subset_of_card_le hsub (show S.card ≤ ({none,some t} : Finset (Point K)).card by
      simpa using hc)
    exact ⟨t,fun _ hp => e.symm ▸ hp⟩
  · refine ⟨0,?_⟩
    intro p hp
    cases p with
    | none => simp
    | some a => exact False.elim (h ⟨a,hp⟩)

def apLabels (a h : K) : Finset K := {a,a+h,a+2*h}
def labelScale (h : K) : K := h⁻¹
def labelShift (a h : K) : K := -(labelScale h)*a-1

omit [CharZero K] [DecidableEq K] [IsAlgClosed K] in
theorem labelScale_ne {h : K} (hh : h ≠ 0) : labelScale h ≠ 0 := inv_ne_zero hh

omit [CharZero K] [IsAlgClosed K] in
theorem apLabels_image (a h : K) (hh : h ≠ 0) :
    (apLabels a h).image (fun c => labelScale h*c+labelShift a h) = tripleLabels K := by
  have h0 : labelScale h*a+labelShift a h = -1 := by unfold labelShift; ring
  have he : labelScale h*h = 1 := inv_mul_cancel₀ hh
  have h1 : labelScale h*(a+h)+labelShift a h = 0 := by
    unfold labelShift
    calc _ = labelScale h*h-1 := by ring
         _ = _ := by rw [he,sub_self]
  have h2 : labelScale h*(a+2*h)+labelShift a h = 1 := by
    unfold labelShift
    calc _ = 2*(labelScale h*h)-1 := by ring
         _ = _ := by rw [he]; ring
  simp [apLabels,tripleLabels,h0,h1,h2]

def normalizedMap (base : Point K) (t0 : K) (f : RatFunc K) (a h : K) : RatFunc K :=
  affine (labelScale h) (labelShift a h) (reparam base t0 f)

omit [CharZero K] in
theorem normalized_polePart (base P : Point K) (t0 : K) (f : RatFunc K)
    (hf : ∀ c : K, f ≠ RatFunc.C c) (a h : K) (hh : h ≠ 0) :
    polePart P (normalizedMap base t0 f a h) = polePart (reparamPoint base t0 P) f := by
  have h0 : f ≠ 0 := by simpa only [map_zero] using hf 0
  rw [normalizedMap,affine_polePart _ _ (labelScale_ne hh) _ (reparam_nonConstant base t0 f hf),
    polePart,polePart,reparam_order base P t0 h0]

omit [CharZero K] in
theorem normalized_pPoles (base : Point K) (t0 : K) (f : RatFunc K)
    (hf : ∀ c : K, f ≠ RatFunc.C c) (a h : K) (hh : h ≠ 0) :
    (pPoles (normalizedMap base t0 f a h)).map (reparamPoint base t0).toEmbedding = pPoles f := by
  have h0 : f ≠ 0 := by simpa only [map_zero] using hf 0
  rw [normalizedMap,affine_pPoles _ _ (labelScale_ne hh) _ (reparam_nonConstant base t0 f hf),
    reparam_pPoles base t0 h0]

omit [CharZero K] in
theorem normalized_pMarks (base : Point K) (t0 : K) (f : RatFunc K)
    (hf : ∀ c : K, f ≠ RatFunc.C c) (a h : K) (hh : h ≠ 0) :
    (pMarks (normalizedMap base t0 f a h) (tripleLabels K)).map (reparamPoint base t0).toEmbedding =
      pMarks f (apLabels a h) := by
  rw [← apLabels_image a h hh,normalizedMap,
    affine_pMarks _ _ (labelScale_ne hh) _ (reparam_nonConstant base t0 f hf),
    reparam_pMarks base t0 hf]

omit [CharZero K] in
theorem normalized_infty (base : Point K) (t0 : K) (f : RatFunc K)
    (hf : ∀ c : K, f ≠ RatFunc.C c) (hb : base ∈ pPoles f)
    (a h : K) (hh : h ≠ 0) : pOrder none (normalizedMap base t0 f a h) < 0 := by
  have h0 : f ≠ 0 := by simpa only [map_zero] using hf 0
  have e := normalized_polePart base none t0 f hf a h hh
  rw [reparamPoint_infty] at e
  have hb' := (mem_pPoles f h0 base).mp hb
  unfold polePart at e
  omega

def symmetricDifference {α : Type*} [DecidableEq α] (S T : Finset α) : Finset α :=
  (S \ T) ∪ (T \ S)

theorem map_symmetricDifference {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (S T : Finset α) :
    (symmetricDifference S T).map e = symmetricDifference (S.map e) (T.map e) := by
  simp only [symmetricDifference,Finset.map_union,Finset.map_sdiff]

/-- Transport the full normalized 3+3 geometry. The arithmetic inputs
are unchanged: genuine weights, finite Taylor rows, and the uniform
pole certificate for the same positive rational slope z. -/
theorem tripleProjectiveRigidity_from_certificates
    (gs : List JetThirdCore.ZJetGroup) (hw : tripleZWeightsOK gs)
    (hrows : tripleFiniteRowsOK (gs.map JetThirdCore.ZJetGroup.toQ))
    (f g : RatFunc K) (hf : ∀ c : K, f ≠ RatFunc.C c) (hg : ∀ c : K, g ≠ RatFunc.C c)
    (a h b j : K) (hh : h ≠ 0) (hj : j ≠ 0)
    (hp : pPoles f = pPoles g)
    (hbudget : (pPoles f).card +
      (symmetricDifference (pMarks f (apLabels a h)) (pMarks g (apLabels b j))).card ≤ 2)
    (z : ℚ) (hz1 : 1 < z) (hz3 : z < 3/2)
    (hRatio : ∀ P ∈ pPoles f, (polePart P g : ℚ)/(polePart P f : ℚ) = z)
    (hcert : ∀ m n : ℤ, 0 < m → (n:ℚ)/(m:ℚ) = z → triplePoleOK gs m n) : False := by
  have hf0 : f ≠ 0 := by simpa only [map_zero] using hf 0
  obtain ⟨base,hbase⟩ := pPoles_nonempty f hf
  have hbG : base ∈ pPoles g := hp ▸ hbase
  have hFirst : (pPoles (parameterChange base f)).map (pointChange base).toEmbedding = pPoles f :=
    pPoles_change base hf0
  have hFirstInf : none ∈ pPoles (parameterChange base f) := by
    rw [mem_pPoles _ ((_root_.map_ne_zero (parameterChange base)).mpr hf0),
      parameterChange_order _ _ hf0,pointChange_infinity]
    exact (mem_pPoles _ hf0 _).mp hbase
  have hFirstCard : (pPoles (parameterChange base f)).card ≤ 2 := by
    rw [← hFirst,Finset.card_map] at hbudget
    omega
  obtain ⟨t0,hsub⟩ := selectSecond (pPoles (parameterChange base f)) hFirstInf hFirstCard
  let F := infinityMap (normalizedMap base t0 f a h) (normalized_infty base t0 f hf hbase a h hh)
  let G := infinityMap (normalizedMap base t0 g b j) (normalized_infty base t0 g hg hbG b j hj)
  let e := (reparamPoint base t0).toEmbedding
  have pf : (pPoles F.map).map e = pPoles f := normalized_pPoles base t0 f hf a h hh
  have pg : (pPoles G.map).map e = pPoles g := normalized_pPoles base t0 g hg b j hj
  have pfpg : pPoles F.map = pPoles G.map := (Finset.map_injective e) (pf.trans (hp.trans pg.symm))
  have hP : F.poles = G.poles := by
    ext t
    calc
      t ∈ F.poles ↔ some t ∈ pPoles F.map := by rw [infinityMap_pPoles]; simp
      _ ↔ some t ∈ pPoles G.map := by rw [pfpg]
      _ ↔ t ∈ G.poles := by rw [infinityMap_pPoles]; simp
  have hOnlyZero : ∀ t ∈ F.poles, t = 0 := by
    intro t ht
    have hq : reparamPoint base t0 (some t) ∈ pPoles f := by
      rw [← pf]
      exact Finset.mem_map.mpr ⟨some t,by rw [infinityMap_pPoles]; simp [ht],rfl⟩
    have hq' : pointChange base (shiftPoint t0 (some t)) ∈ pPoles f := hq
    rw [← hFirst] at hq'
    obtain ⟨q,hqmem,hqe⟩ := Finset.mem_map.mp hq'
    have hqe' : q = shiftPoint t0 (some t) := (pointChange base).injective hqe
    rw [hqe'] at hqmem
    have he := hsub hqmem
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with hInf | hFin
    · have he := (shiftPoint t0).injective (hInf.trans (shiftPoint_infty t0).symm)
      cases he
    · have he := (shiftPoint t0).injective (hFin.trans (shiftPoint_zero t0).symm)
      exact Option.some.inj he
  have hshape : F.poles = ∅ ∨ F.poles = {0} := by
    by_cases ht : (0:K) ∈ F.poles
    · right
      ext t
      constructor
      · intro h
        exact Finset.mem_singleton.mpr (hOnlyZero t h)
      · intro h
        rw [Finset.mem_singleton.mp h]
        exact ht
    · left
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨t,ht'⟩
      exact ht ((hOnlyZero t ht') ▸ ht')
  have mf : (pMarks F.map (tripleLabels K)).map e = pMarks f (apLabels a h) :=
    normalized_pMarks base t0 f hf a h hh
  have mg : (pMarks G.map (tripleLabels K)).map e = pMarks g (apLabels b j) :=
    normalized_pMarks base t0 g hg b j hj
  have cp : (pPoles f).card = F.poles.card+1 := by
    rw [← pf,Finset.card_map,infinityMap_pPoles,Finset.card_insert_of_notMem (none_not_mem_lift _),
      finiteLift,Finset.card_map]
  have ce : (symmetricDifference (pMarks f (apLabels a h)) (pMarks g (apLabels b j))).card =
      (tripleExclusiveMarks F G).card := by
    rw [← mf, ← mg, ← map_symmetricDifference,Finset.card_map,infinityMap_pMarks F,
      infinityMap_pMarks G]
    unfold finiteLift
    rw [← map_symmetricDifference, Finset.card_map]
    rfl
  have hcard : (tripleExclusiveMarks F G).card+F.poles.card ≤ 1 := by
    rw [cp,ce] at hbudget
    omega
  have r (P : Point K) (hP : P ∈ pPoles F.map) :
      (polePart P G.map : ℚ)/(polePart P F.map : ℚ) = z := by
    have he : reparamPoint base t0 P ∈ pPoles f := by
      rw [← pf]
      exact Finset.mem_map.mpr ⟨P,hP,rfl⟩
    rw [show polePart P F.map = polePart (reparamPoint base t0 P) f from
      normalized_polePart base P t0 f hf a h hh,
      show polePart P G.map = polePart (reparamPoint base t0 P) g from
      normalized_polePart base P t0 g hg b j hj]
    exact hRatio _ he
  have hi := r none (by rw [infinityMap_pPoles]; simp)
  rw [infinityMap_polePart_infty F,infinityMap_polePart_infty G] at hi
  push_cast at hi
  have hzero (ht : (0:K) ∈ F.poles) :
      (rootMultiplicity (0:K) G.map.denom : ℚ)/(rootMultiplicity (0:K) F.map.denom : ℚ) = z := by
    have htG : (0:K) ∈ G.poles := hP ▸ ht
    have e := r (some 0) (by rw [infinityMap_pPoles]; simp [ht])
    rw [infinityMap_polePart_finite F _ ht,infinityMap_polePart_finite G _ htG] at e
    push_cast at e
    exact e
  exact tripleNormalizedRigidity_from_certificates gs hw hrows F G hP hshape hcard
    z hz1 hz3 hi hzero hcert

end
end Conjectures.Erdos.P931.TripleProjective

#print axioms Conjectures.Erdos.P931.TripleProjective.reparam_order
#print axioms Conjectures.Erdos.P931.TripleProjective.reparam_pDegree
#print axioms Conjectures.Erdos.P931.TripleProjective.tripleProjectiveRigidity_from_certificates
