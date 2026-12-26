module
public import Erdos931.Geometry.Interior.StrictInteriorCentered
public import Erdos931.Geometry.Strict.P931StrictAllWindows

public section
noncomputable section
namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931
open Conjectures.Erdos.P931.FiberNewtonTrace
open Conjectures.Erdos.P931.LowerEndpoint Conjectures.Erdos.P931.ProjectiveTransport
open Conjectures.Erdos.P931.UpperEndpoint Conjectures.Erdos.P931.TripleProjective
open OAI.NumberTheory.Vojta.Unbounded.Four P931.UpstreamRadical

/-- Full strict-interior adapter from actual negative-label projective
maps to the two-step centered interpolation geometry on the parameter
line. The actual degree and primitive generation are preserved. -/
theorem strictInterior_normalize
    (f g : RatFunc ℂ) (k l : ℕ) (hk : 3≤k) (hl : 3≤l)
    (hf : ∀ c : ℂ,f≠RatFunc.C c) (hg : ∀ c : ℂ,g≠RatFunc.C c)
    (hfre : conjRat f=f) (hgre : conjRat g=g)
    (hp : pPoles f=pPoles g)
    (hbase : ∃ base : Point ℂ,realPoint base ∧ base∈pPoles f)
    (hForders : ∀ P∈pPoles f,∀ Q∈pPoles f,polePart P f=polePart Q f)
    (hGorders : ∀ P∈pPoles g,∀ Q∈pPoles g,polePart P g=polePart Q g)
    (hgen : IntermediateField.adjoin ℂ ({f,g} : Set (RatFunc ℂ))=⊤)
    (hbudget : (pPoles f).card+
      (upperExclusive f g (strictInteriorNegativeLabels k) (strictInteriorNegativeLabels l)).card≤2)
    (hdeg : pDegree f<pDegree g)
    (hlo : ((k:ℤ)-1)*pDegree f<(l:ℤ)*pDegree g)
    (hhi : ((l:ℤ)-1)*pDegree g<(k:ℤ)*pDegree f) :
    ∃ F G : InfinityPoleMap ℂ,
      (F.M:ℤ)=pDegree f ∧ (G.M:ℤ)=pDegree g ∧ StrictInteriorGeometry F G k l := by
  classical
  let fc := strictInteriorCenter f k
  let gc := strictInteriorCenter g l
  have hn : (-2:ℂ)≠0 := by norm_num
  have hfn : ∀ c : ℂ,fc≠RatFunc.C c := affine_nonConstant _ _ hn f hf
  have hgn : ∀ c : ℂ,gc≠RatFunc.C c := affine_nonConstant _ _ hn g hg
  have hfc : conjRat fc=fc := affine_fixed _ _ (by norm_num) (by simp) f hfre
  have hgc : conjRat gc=gc := affine_fixed _ _ (by norm_num) (by simp) g hgre
  have hpf : pPoles fc=pPoles f := affine_pPoles _ _ hn f hf
  have hpg : pPoles gc=pPoles g := affine_pPoles _ _ hn g hg
  have hfcD : pDegree fc=pDegree f := affine_pDegree _ _ hn f hf
  have hgcD : pDegree gc=pDegree g := affine_pDegree _ _ hn g hg
  have hpartF (P : Point ℂ) : polePart P fc=polePart P f := affine_polePart _ _ hn f hf _
  have hpartG (P : Point ℂ) : polePart P gc=polePart P g := affine_polePart _ _ hn g hg _
  have hFord : ∀ P∈pPoles fc,∀ Q∈pPoles fc,polePart P fc=polePart Q fc := by
    intro P hP Q hQ
    rw [hpartF,hpartF]
    exact hForders P (hpf ▸ hP) Q (hpf ▸ hQ)
  have hGord : ∀ P∈pPoles gc,∀ Q∈pPoles gc,polePart P gc=polePart Q gc := by
    intro P hP Q hQ
    rw [hpartG,hpartG]
    exact hGorders P (hpg ▸ hP) Q (hpg ▸ hQ)
  have hReal (r : ℕ) : ∀ c∈comparableCenterGrid r,c.im=0 := by
    intro c hc
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
    simp [Complex.mul_im]
  have hB : (pPoles fc).card+
      (upperExclusive fc gc (comparableCenterGrid k) (comparableCenterGrid l)).card≤2 := by
    unfold upperExclusive
    have heF : pMarks fc (comparableCenterGrid k)=pMarks f (strictInteriorNegativeLabels k) :=
      strictInterior_center_mark f k hf
    have heG : pMarks gc (comparableCenterGrid l)=pMarks g (strictInteriorNegativeLabels l) :=
      strictInterior_center_mark g l hg
    rw [hpf,heF,heG]
    exact hbudget
  obtain ⟨F,G,e,hF,hG,hFre,hGre,hp',hi,hFord,hGord,hshape,_,_,_,_,hgen',hFD,hGD,_,_⟩ :=
    strictInterior_chart fc gc (comparableCenterGrid k) (comparableCenterGrid l)
      (hReal _) (hReal _) hfn hgn hfc hgc (hpf.trans (hp.trans hpg.symm))
      (by rwa [hpf]) hFord hGord (strictInterior_center_generates f g k l hgen) hB
  let F' := infinityMap F ((mem_pPoles F (by simpa only [map_zero] using hF 0) none).mp hi)
  let G' := infinityMap G ((mem_pPoles G (by simpa only [map_zero] using hG 0) none).mp (hp' ▸ hi))
  have hFM : (F'.M:ℤ)=pDegree f := by
    change (F.num.natDegree:ℤ)=pDegree f
    rw [← hfcD,← hFD,pDegree,max_eq_left]
    exact_mod_cast F'.degree_lt.le
  have hGM : (G'.M:ℤ)=pDegree g := by
    change (G.num.natDegree:ℤ)=pDegree g
    rw [← hgcD,← hGD,pDegree,max_eq_left]
    exact_mod_cast G'.degree_lt.le
  have hdeg' : F'.M<G'.M := by rw [← hFM,← hGM] at hdeg; exact_mod_cast hdeg
  have hlo' : (k-1)*F'.M<l*G'.M := by
    rw [← hFM,← hGM] at hlo
    exact_mod_cast (show (((k-1:ℕ):ℤ)*(F'.M:ℤ))<(l:ℤ)*(G'.M:ℤ) by
      simpa [Nat.cast_sub (show 1≤k by omega)] using hlo)
  have hhi' : (l-1)*G'.M<k*F'.M := by
    rw [← hFM,← hGM] at hhi
    exact_mod_cast (show (((l-1:ℕ):ℤ)*(G'.M:ℤ))<(k:ℤ)*(F'.M:ℤ) by
      simpa [Nat.cast_sub (show 1≤l by omega)] using hhi)
  exact ⟨F',G',hFM,hGM,
    strictInterior_geometry F' G' k l hFre hGre hp' hFord hGord hshape hdeg' hlo' hhi' hgen'⟩

/-- A hypothetical infinite original integer family gives actual
normalized centered interpolation maps in the strict degree window. -/
theorem infinite_integer_pairs_strict_normalized [DecidableEq K]
    (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i) (hkl : k 1 ≤ k 0)
    (S : Set (Fin 2 → ℤ)) (hS : S.Infinite)
    (hgood : ∀ x ∈ S, (∀ i, 1 ≤ x i) ∧ SharedBlockSupport k x ∧ x 0 + (k 0 : ℤ) ≤ x 1) :
    ∃ F G : InfinityPoleMap ℂ, StrictInteriorGeometry F G (k 0) (k 1) := by
  obtain ⟨g,hnc,hcoef,hp,hbase,hord,hbudget,hpos,hdeg,hratio,hlo,hhi,hgen,hesc⟩ :=
    infinite_integer_pairs_strict_all_windows k hk hkl S hS hgood
  have hfixed (i : Fin 2) : conjRat (g i)=g i := by
    obtain ⟨p,q,hp,hq⟩ := hcoef i
    exact rational_coefficients_conj_fixed _ p q hp hq
  have hreal : ∃ P : Point ℂ,realPoint P ∧ P∈pPoles (g 0) := by
    obtain ⟨P,hP,hR⟩ := hbase
    refine ⟨P,?_,hP⟩
    cases P with
    | none=>trivial
    | some c=>exact (conjAe_fixed_iff c).mp (hR c rfl)
  have hset : Set.range g=({g 0,g 1} : Set (RatFunc ℂ)) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · intro hx
      rcases Set.mem_insert_iff.mp hx with rfl|hx
      · exact ⟨0,rfl⟩
      · rw [Set.mem_singleton_iff] at hx
        exact ⟨1,hx.symm⟩
  rw [hset] at hgen
  obtain ⟨F,G,_,_,hgeom⟩ :=
    strictInterior_normalize (g 0) (g 1) (k 0) (k 1) (hk 0) (hk 1) (hnc 0) (hnc 1)
      (hfixed 0) (hfixed 1) hp hreal (hord 0) (hord 1) hgen hbudget hdeg hlo hhi
  exact ⟨F,G,hgeom⟩

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.strictInterior_normalize
#print axioms P931.UpstreamCurve.infinite_integer_pairs_strict_normalized
