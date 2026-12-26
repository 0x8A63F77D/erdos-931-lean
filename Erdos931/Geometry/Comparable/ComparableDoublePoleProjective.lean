module
public import Erdos931.Geometry.Comparable.ComparableDoublePoleOrdered
public import Erdos931.Geometry.Projective.ProjectiveInfinityMap

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial LowerEndpoint UpperEndpoint ProjectiveTransport TripleProjective
open scoped BigOperators

/-- Convert containment of genuine projective marked sets to actual
finite-fibre sharing, when infinity is a pole of each map. -/
theorem comparableFibreShare_of_projective
    (F G : RatFunc ℂ) (hF : F.denom.natDegree<F.num.natDegree)
    (hG : G.denom.natDegree<G.num.natDegree) (S T : Finset ℝ)
    (hmark : pMarks G (T.image (fun v : ℝ=>(v:ℂ))) ⊆
      pMarks F (S.image (fun v : ℝ=>(v:ℂ)))) :
    comparableFibreShare F G S T := by
  let HF : InfinityPoleMap ℂ := ⟨F,hF⟩
  let HG : InfinityPoleMap ℂ := ⟨G,hG⟩
  intro v hv x hx
  have hmem : x∈HG.marks (T.image (fun v : ℝ=>(v:ℂ))) :=
    Finset.mem_biUnion.mpr ⟨(v:ℂ),Finset.mem_image.mpr ⟨v,hv,rfl⟩,Multiset.mem_toFinset.mpr hx⟩
  have hs : some x∈pMarks G (T.image (fun v : ℝ=>(v:ℂ))) := by
    change some x∈pMarks HG.map _
    rw [infinityMap_pMarks,some_mem_lift]
    exact hmem
  have h := hmark hs
  change some x∈pMarks HF.map _ at h
  rw [infinityMap_pMarks,some_mem_lift] at h
  obtain ⟨u,hu,hx'⟩ := Finset.mem_biUnion.mp h
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hu
  exact ⟨a,ha,Multiset.mem_toFinset.mp hx'⟩

/-- A projective double-pole map with poles infinity and zero and
equal local orders has exactly numerator degree 2m and denominator
degree m with m positive. -/
theorem comparableDoublePole_projective_shape
    (F : RatFunc ℂ)
    (hP : pPoles F={none,some (0:ℂ)})
    (hpart : polePart none F=polePart (some (0:ℂ)) F) :
    F.num.natDegree=2*F.denom.natDegree ∧ 0<F.denom.natDegree ∧
      ∀ a∈F.denom.roots,a=0 := by
  have hInf : pOrder none F<0 := by
    by_contra hn
    have h : none∈pPoles F := by rw [hP]; simp
    rw [pPoles,ite_eq_right hn] at h
    exact none_not_mem_lift _ h
  let H := infinityMap F hInf
  have hPF : pPoles F=insert none (finiteLift H.poles) := infinityMap_pPoles H
  have hroots (a : ℂ) (ha : a∈F.denom.roots) : a=0 := by
    have ha' : some a∈pPoles F := by
      rw [hPF,Finset.mem_insert]
      exact Or.inr ((some_mem_lift _ _).mpr (Multiset.mem_toFinset.mpr ha))
    rw [hP] at ha'
    simpa only [Finset.mem_insert,Finset.mem_singleton,Option.some_ne_none,false_or,Option.some.injEq] using ha'
  have h0 : (0:ℂ)∈H.poles := by
    have h : some (0:ℂ)∈pPoles F := by rw [hP]; simp
    rw [hPF] at h
    simpa only [Finset.mem_insert,Option.some_ne_none,false_or,some_mem_lift] using h
  have hM : 0<F.denom.natDegree := by
    exact (Multiset.card_pos_iff_exists_mem.mpr ⟨0,Multiset.mem_toFinset.mp h0⟩).trans_le (card_roots' _)
  have hmult : rootMultiplicity (0:ℂ) F.denom=F.denom.natDegree := by
    have e := rootMultiplicity_sum F.denom ({0}:Finset ℂ)
      (fun a ha => Finset.mem_singleton.mpr (hroots a ha))
    simpa only [Finset.sum_singleton] using e
  change polePart none H.map=polePart (some (0:ℂ)) H.map at hpart
  rw [infinityMap_polePart_infty H,infinityMap_polePart_finite H _ h0] at hpart
  change (F.num.natDegree:ℤ)-F.denom.natDegree=rootMultiplicity (0:ℂ) F.denom at hpart
  rw [hmult] at hpart
  exact ⟨by omega,hM,hroots⟩

/-- The equal-degree normalized projective case needs no external
ramification or shape hypotheses: true poles and their order
equalities are sufficient. -/
theorem noComparableDoublePole_projective
    (F G : RatFunc ℂ) (k l : ℕ) (hl : 3≤l) (hkl : l≤k)
    (hPF : pPoles F={none,some (0:ℂ)})
    (hPG : pPoles G=pPoles F)
    (hpartF : polePart none F=polePart (some (0:ℂ)) F)
    (hpartG : polePart none G=polePart (some (0:ℂ)) G)
    (hdeg : pDegree F=pDegree G)
    (hFre : conjRat F=F) (hGre : conjRat G=G)
    (hmark : pMarks F ((comparableCentered k).image (fun v : ℝ=>(v:ℂ))) =
      pMarks G ((comparableCentered l).image (fun v : ℝ=>(v:ℂ))))
    (hgo : comparableOrderedEscape F G) : False := by
  obtain ⟨hFM,hm,hFroots⟩ := comparableDoublePole_projective_shape F hPF hpartF
  obtain ⟨hGM,hn,hGroots⟩ := comparableDoublePole_projective_shape G (hPG.trans hPF) hpartG
  have hF : F.denom.natDegree<F.num.natDegree := by omega
  have hG : G.denom.natDegree<G.num.natDegree := by omega
  have hDeg : F.num.natDegree=G.num.natDegree := by
    unfold pDegree at hdeg
    rw [max_eq_left (by exact_mod_cast hF.le),max_eq_left (by exact_mod_cast hG.le)] at hdeg
    exact_mod_cast hdeg
  let m := F.denom.natDegree
  have hmG : G.denom.natDegree=m := by dsimp only [m]; omega
  exact noComparableDoublePole_centered F G m hm k l hl hkl hFroots hGroots hFM (by omega)
    rfl hmG hFre hGre (comparableFibreShare_of_projective F G hF hG _ _ (le_of_eq hmark.symm))
    (comparableFibreShare_of_projective G F hG hF _ _ (le_of_eq hmark)) hgo

/-- Centering an original negative integer block by its half-width
recovers the centered unit-step grid, reversing the label order.
No restriction on the parity of the length is needed. -/
theorem comparableCentered_image_negative (k : ℕ) :
    ((Finset.range k).image (fun i : ℕ=> -(i:ℂ))).image
      (fun v=>v+(comparableOuter k:ℂ)) =
      (comparableCentered k).image (fun v : ℝ=>(v:ℂ)) := by
  classical
  ext v
  rw [Finset.image_image,comparableCentered,Finset.image_image]
  simp only [Finset.mem_image,Finset.mem_range,Function.comp_apply]
  constructor
  · rintro ⟨i,hi,rfl⟩
    refine ⟨k-1-i,by omega,?_⟩
    have hcast : ((k-1-i:ℕ):ℝ)=(k:ℝ)-1-(i:ℝ) := by
      rw [Nat.cast_sub (show i≤k-1 by omega),Nat.cast_sub (show 1≤k by omega),Nat.cast_one]
    rw [hcast]
    simp only [comparableOuter]
    push_cast
    ring
  · rintro ⟨i,hi,rfl⟩
    refine ⟨k-1-i,by omega,?_⟩
    have hcast : ((k-1-i:ℕ):ℂ)=(k:ℂ)-1-(i:ℂ) := by
      rw [Nat.cast_sub (show i≤k-1 by omega),Nat.cast_sub (show 1≤k by omega),Nat.cast_one]
    rw [hcast]
    simp only [comparableOuter]
    push_cast
    ring

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.comparableFibreShare_of_projective
#print axioms Conjectures.Erdos.P931.comparableDoublePole_projective_shape
#print axioms Conjectures.Erdos.P931.noComparableDoublePole_projective
#print axioms Conjectures.Erdos.P931.comparableCentered_image_negative
