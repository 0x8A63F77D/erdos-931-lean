module
public import Erdos931.Geometry.Interior.StrictInteriorChart
public import Erdos931.Geometry.Comparable.ComparableSinglePoleCenter
public import Erdos931.Bounds.Upper.UpperEndpointProjectiveShape

public section
noncomputable section
namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931
open Conjectures.Erdos.P931.FiberNewtonTrace
open Conjectures.Erdos.P931.LowerEndpoint Conjectures.Erdos.P931.ProjectiveTransport
open Conjectures.Erdos.P931.UpperEndpoint Conjectures.Erdos.P931.TripleProjective

@[expose] def strictInteriorNegativeLabels (k : ℕ) : Finset ℂ :=
  (Finset.range k).image (fun j : ℕ=> -(j:ℂ))

@[expose] def strictInteriorCenter (f : RatFunc ℂ) (k : ℕ) : RatFunc ℂ :=
  affine (-2) (-((k-1:ℕ):ℂ)) f

theorem strictInterior_center_mark (f : RatFunc ℂ) (k : ℕ)
    (hf : ∀ c : ℂ,f≠RatFunc.C c) :
    pMarks (strictInteriorCenter f k) (comparableCenterGrid k)=
      pMarks f (strictInteriorNegativeLabels k) := by
  have he : (strictInteriorNegativeLabels k).image
      (fun c=> (-2:ℂ)*c-((k-1:ℕ):ℂ)) = comparableCenterGrid k := by
    simp [strictInteriorNegativeLabels,comparableCenterGrid,Finset.image_image,Function.comp_def]
  unfold strictInteriorCenter
  rw [← he]
  simpa only [sub_eq_add_neg] using affine_pMarks (-2:ℂ) (-((k-1:ℕ):ℂ))
    (by norm_num) f hf (strictInteriorNegativeLabels k)

theorem strictInterior_center_generates (f g : RatFunc ℂ) (k l : ℕ)
    (hgen : IntermediateField.adjoin ℂ ({f,g} : Set (RatFunc ℂ))=⊤) :
    IntermediateField.adjoin ℂ ({strictInteriorCenter f k,strictInteriorCenter g l} :
      Set (RatFunc ℂ))=⊤ := by
  let A := IntermediateField.adjoin ℂ ({strictInteriorCenter f k,strictInteriorCenter g l} : Set (RatFunc ℂ))
  have hF : strictInteriorCenter f k∈A := IntermediateField.subset_adjoin _ _ (by simp)
  have hG : strictInteriorCenter g l∈A := IntermediateField.subset_adjoin _ _ (by simp)
  have h (x : RatFunc ℂ) (n : ℕ) (hx : strictInteriorCenter x n∈A) : x∈A := by
    have ha : RatFunc.C (((n-1:ℕ):ℂ))∈A := A.algebraMap_mem _
    have hb : RatFunc.C (-2:ℂ)∈A := A.algebraMap_mem _
    have hs : strictInteriorCenter x n+RatFunc.C (((n-1:ℕ):ℂ))∈A := A.add_mem hx ha
    have he : strictInteriorCenter x n+RatFunc.C (((n-1:ℕ):ℂ))=RatFunc.C (-2:ℂ)*x := by
      unfold strictInteriorCenter affine
      simp only [map_neg]
      abel
    rw [he] at hs
    have hc := A.mul_mem (A.inv_mem hb) hs
    rwa [← mul_assoc,inv_mul_cancel₀ ((_root_.map_ne_zero RatFunc.C).mpr (by norm_num)),one_mul] at hc
  apply top_unique
  rw [← hgen,IntermediateField.adjoin_le_iff]
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl|hx
  · exact h _ _ hF
  · rw [Set.mem_singleton_iff] at hx
    rw [hx]
    exact h g l hG

/-- Normalized data available to every centered interpolation
criterion, with degrees and multiplicities retained on actual maps. -/
structure StrictInteriorGeometry (F G : InfinityPoleMap ℂ) (k l : ℕ) : Prop where
  fixedF : conjRat F.map=F.map
  fixedG : conjRat G.map=G.map
  samePoles : F.poles=G.poles
  polesAtZero : F.poles⊆{0}
  denominatorF : F.map.denom=X^F.Q
  denominatorG : G.map.denom=X^G.Q
  sameMode : (F.Q=0 ∧ G.Q=0) ∨ (F.M=2*F.Q ∧ G.M=2*G.Q)
  outsideZero : ∀ a : ℂ,a≠0 → (a∈F.marks (comparableCenterGrid k) ↔
    a∈G.marks (comparableCenterGrid l))
  sharedBipolar : F.Q≠0 → F.marks (comparableCenterGrid k)=G.marks (comparableCenterGrid l)
  strictDegree : F.M<G.M
  lowerWindow : (k-1)*F.M<l*G.M
  upperWindow : (l-1)*G.M<k*F.M
  primitive : IntermediateField.adjoin ℂ ({F.map,G.map} : Set (RatFunc ℂ))=⊤

/-- Extract finite fibers, exact monomial denominators and shared
mark geometry from the actual normalized projective chart. -/
theorem strictInterior_geometry
    (F G : InfinityPoleMap ℂ) (k l : ℕ)
    (hFre : conjRat F.map=F.map) (hGre : conjRat G.map=G.map)
    (hp : pPoles F.map=pPoles G.map)
    (hForders : ∀ P∈pPoles F.map,∀ Q∈pPoles F.map,polePart P F.map=polePart Q F.map)
    (hGorders : ∀ P∈pPoles G.map,∀ Q∈pPoles G.map,polePart P G.map=polePart Q G.map)
    (hs : upperSpecial F.map G.map (comparableCenterGrid k)
      (comparableCenterGrid l)⊆{none,some 0})
    (hm : F.M<G.M) (hlo : (k-1)*F.M<l*G.M) (hhi : (l-1)*G.M<k*F.M)
    (hgen : IntermediateField.adjoin ℂ ({F.map,G.map} : Set (RatFunc ℂ))=⊤) :
    StrictInteriorGeometry F G k l := by
  classical
  have hF0 : F.map≠0 := by simpa only [map_zero] using infinityMap_nonConstant F 0
  have hG0 : G.map≠0 := by simpa only [map_zero] using infinityMap_nonConstant G 0
  have hFp (a : ℂ) : some a∈pPoles F.map ↔ a∈F.poles := by rw [infinityMap_pPoles]; simp
  have hGp (a : ℂ) : some a∈pPoles G.map ↔ a∈G.poles := by rw [infinityMap_pPoles]; simp
  have he : F.poles=G.poles := by ext a; rw [← hFp,← hGp,hp]
  have hz : F.poles⊆{0} := by
    intro a ha
    have h := hs (Finset.mem_union_left _ ((hFp a).mpr ha))
    simpa using h
  have hFr : ∀ a∈F.map.denom.roots,a=0 := by
    intro a ha
    exact Finset.mem_singleton.mp (hz (Multiset.mem_toFinset.mpr ha))
  have hGr : ∀ a∈G.map.denom.roots,a=0 := by
    intro a ha
    exact Finset.mem_singleton.mp (hz (he.symm ▸ (show a∈G.poles from Multiset.mem_toFinset.mpr ha)))
  have hmode := normalizedPoleMode F.map G.map hF0 hG0 hFr hGr F.degree_lt G.degree_lt hp hForders hGorders
  have hFm (a : ℂ) : some a∈pMarks F.map (comparableCenterGrid k) ↔
      a∈F.marks (comparableCenterGrid k) := by rw [infinityMap_pMarks,some_mem_lift]
  have hGm (a : ℂ) : some a∈pMarks G.map (comparableCenterGrid l) ↔
      a∈G.marks (comparableCenterGrid l) := by rw [infinityMap_pMarks,some_mem_lift]
  have hshare (a : ℂ) (ha : a≠0) : a∈F.marks (comparableCenterGrid k) ↔
      a∈G.marks (comparableCenterGrid l) := by
    rw [← hFm,← hGm]
    constructor
    · intro hx
      by_contra hn
      have h := hs (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx,hn⟩)))
      exact ha (by simpa using h)
    · intro hx
      by_contra hn
      have h := hs (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,hn⟩)))
      exact ha (by simpa using h)
  refine ⟨hFre,hGre,he,hz,ratFunc_denom_eq_X_pow F.map hFr,
    ratFunc_denom_eq_X_pow G.map hGr,hmode,hshare,?_,hm,hlo,hhi,hgen⟩
  intro hn
  have h0F : (0:ℂ)∈F.poles := (hFp 0).mp (zeroDenom_pos _ hFr (Nat.pos_of_ne_zero hn))
  have h0G : (0:ℂ)∈G.poles := he ▸ h0F
  ext a
  by_cases h0 : a=0
  · subst a
    have h1 : (0:ℂ)∉F.marks (comparableCenterGrid k) := fun h=>
      Finset.disjoint_left.mp (F.marks_disjoint_poles _) h h0F
    have h2 : (0:ℂ)∉G.marks (comparableCenterGrid l) := fun h=>
      Finset.disjoint_left.mp (G.marks_disjoint_poles _) h h0G
    simp [h1,h2]
  · exact hshare a h0

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.strictInterior_center_mark
#print axioms P931.UpstreamCurve.strictInterior_center_generates
#print axioms P931.UpstreamCurve.strictInterior_geometry
