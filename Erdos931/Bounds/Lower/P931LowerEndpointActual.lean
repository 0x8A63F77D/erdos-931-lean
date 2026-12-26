module
public import Erdos931.Bounds.Upper.P931UpperEndpointActual
public import Erdos931.Bounds.Lower.P931LowerEndpointCovered

public section
noncomputable section
namespace P931.UpstreamCurve
open Conjectures.Erdos.P931.ProjectiveTransport
open Conjectures.Erdos.P931.UpperEndpoint
open Conjectures.Erdos.P931.FiberNewtonTrace
open Conjectures.Erdos.P931.LowerEndpoint
open scoped Polynomial

theorem noLowerNegativeLabelsCovered
    (f g : RatFunc ℂ) (L q : ℕ) (hq : 0<q) (hc : lowerCovered L q)
    (hf : ∀ c : ℂ,f≠RatFunc.C c) (hg : ∀ c : ℂ,g≠RatFunc.C c)
    (hfre : conjRat f=f) (hgre : conjRat g=g)
    (hp : pPoles f=pPoles g)
    (hbase : ∃ base : Point ℂ,realPoint base ∧ base∈pPoles f)
    (hForders : ∀ P∈pPoles f,∀ Q∈pPoles f,polePart P f=polePart Q f)
    (hGorders : ∀ P∈pPoles g,∀ Q∈pPoles g,polePart P g=polePart Q g)
    (hbudget : (pPoles f).card+(upperExclusive f g
      ((Finset.range (L+1)).image (fun a : ℕ => -(a:ℂ)))
      ((Finset.range q).image (fun a : ℕ => -(a:ℂ)))).card≤2)
    (hRatio : ∀ P∈pPoles f,(L:ℤ)*polePart P f=(q:ℤ)*polePart P g) : False := by
  let F := affine (-1) 0 f
  let G := affine (-1) 0 g
  have hne : (-1:ℂ)≠0 := by norm_num
  have hpF : pPoles F=pPoles f := affine_pPoles _ _ hne f hf
  have hpG : pPoles G=pPoles g := affine_pPoles _ _ hne g hg
  have hpartF (P : Point ℂ) : polePart P F=polePart P f := affine_polePart _ _ hne f hf P
  have hpartG (P : Point ℂ) : polePart P G=polePart P g := affine_polePart _ _ hne g hg P
  have himage (r : ℕ) : ((Finset.range r).image (fun a : ℕ => -(a:ℂ))).image
      (fun c => (-1:ℂ)*c+0) = consecutiveLabels (K:=ℂ) r := by
    rw [Finset.image_image]
    simp [consecutiveLabels,Function.comp_def]
  have hmarkF : pMarks F (consecutiveLabels (K:=ℂ) (L+1))=
      pMarks f ((Finset.range (L+1)).image (fun a : ℕ => -(a:ℂ))) := by
    rw [← himage]
    exact affine_pMarks _ _ hne f hf _
  have hmarkG : pMarks G (consecutiveLabels (K:=ℂ) q)=
      pMarks g ((Finset.range q).image (fun a : ℕ => -(a:ℂ))) := by
    rw [← himage]
    exact affine_pMarks _ _ hne g hg _
  apply noLowerRealProjectiveCovered F G L q hq hc (affine_nonConstant _ _ hne f hf)
    (affine_nonConstant _ _ hne g hg) (affine_fixed _ _ (by simp) (by simp) f hfre)
    (affine_fixed _ _ (by simp) (by simp) g hgre) (hpF.trans (hp.trans hpG.symm))
  · simpa only [hpF] using hbase
  · intro P hP Q hQ
    rw [hpartF P,hpartF Q]
    exact hForders P (hpF ▸ hP) Q (hpF ▸ hQ)
  · intro P hP Q hQ
    rw [hpartG P,hpartG Q]
    exact hGorders P (hpG ▸ hP) Q (hpG ▸ hQ)
  · simpa only [upperExclusive,hpF,hmarkF,hmarkG] using hbudget
  · intro P hP
    rw [hpartF P,hpartG P]
    exact hRatio P (hpF ▸ hP)

theorem strict_lower_complex_projective_covered
    (g : Fin 2 → RatFunc ℂ) (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i)
    (hc : lowerCovered (k 0-1) (k 1))
    (hnc : ∀ i c, g i ≠ RatFunc.C c)
    (hcoeff : ∀ i, ∃ p q : ℚ[X], (g i).num = p.map (algebraMap ℚ ℂ) ∧
      (g i).denom = q.map (algebraMap ℚ ℂ))
    (hp : pPoles (g 0) = pPoles (g 1))
    (hbase : ∃ P ∈ pPoles (g 0), ∀ c : ℂ, P = some c → Complex.conjAe c = c)
    (hord : ∀ i P, P ∈ pPoles (g i) → ∀ Q ∈ pPoles (g i), polePart P (g i) = polePart Q (g i))
    (hbudget : (pPoles (g 0)).card +
      ((pMarks (g 0) ((Finset.range (k 0)).image (fun a : ℕ => -(a:ℂ))) \
        pMarks (g 1) ((Finset.range (k 1)).image (fun a : ℕ => -(a:ℂ)))) ∪
       (pMarks (g 1) ((Finset.range (k 1)).image (fun a : ℕ => -(a:ℂ))) \
        pMarks (g 0) ((Finset.range (k 0)).image (fun a : ℕ => -(a:ℂ))))).card ≤ 2)
    (hpos : 0 < pDegree (g 0))
    (hratio : ∀ P ∈ pPoles (g 0), (polePart P (g 1) : ℚ)/(polePart P (g 0) : ℚ) =
      (pDegree (g 1) : ℚ)/(pDegree (g 0) : ℚ))
    (hwindow : ((k 0 : ℤ)-1)*pDegree (g 0) ≤ (k 1 : ℤ)*pDegree (g 1)) :
    ((k 0 : ℤ)-1)*pDegree (g 0) < (k 1 : ℤ)*pDegree (g 1) := by
  by_contra hnot
  have hEq : ((k 0 : ℤ)-1)*pDegree (g 0) = (k 1 : ℤ)*pDegree (g 1) := by omega
  let L := k 0-1
  let q := k 1
  have hL : L+1 = k 0 := by dsimp [L]; have := hk 0; omega
  have hq : 0<q := by dsimp [q]; have := hk 1; omega
  have hfixed (i : Fin 2) : conjRat (g i) = g i := by
    obtain ⟨p,q,hp,hq⟩ := hcoeff i
    exact rational_coefficients_conj_fixed _ p q hp hq
  have hreal : ∃ P : Point ℂ, realPoint P ∧ P ∈ pPoles (g 0) := by
    obtain ⟨P,hP,hR⟩ := hbase
    refine ⟨P,?_,hP⟩
    cases P with
    | none => trivial
    | some c => exact (conjAe_fixed_iff c).mp (hR c rfl)
  apply noLowerNegativeLabelsCovered (g 0) (g 1) L q hq hc (hnc 0) (hnc 1)
    (hfixed 0) (hfixed 1) hp hreal (hord 0) (hord 1)
  · rw [upperExclusive,hL]
    exact hbudget
  · intro P hP
    have hf : g 0 ≠ 0 := by simpa only [map_zero] using hnc 0 0
    have hpart : 0 < polePart P (g 0) := by
      have H := (mem_pPoles _ hf _).mp hP
      unfold polePart
      omega
    have h1 : (polePart P (g 0) : ℚ) ≠ 0 := by exact_mod_cast hpart.ne'
    have h2 : (pDegree (g 0) : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    have hh := (div_eq_div_iff h1 h2).mp (hratio P hP)
    have he : (L:ℚ)*(pDegree (g 0):ℚ) = (q:ℚ)*(pDegree (g 1):ℚ) := by
      have he' : (L:ℤ) * pDegree (g 0) = (q:ℤ) * pDegree (g 1) := by
        have hR : (L:ℤ) = (k 0:ℤ)-1 := by omega
        rw [hR,hEq]
      exact_mod_cast he'
    have H : (L:ℚ)*(polePart P (g 0):ℚ) = (q:ℚ)*(polePart P (g 1):ℚ) := by
      apply mul_right_cancel₀ h2
      calc
        (L:ℚ)*(polePart P (g 0):ℚ)*(pDegree (g 0):ℚ) =
          ((L:ℚ)*(pDegree (g 0):ℚ))*(polePart P (g 0):ℚ) := by ring
        _ = ((q:ℚ)*(pDegree (g 1):ℚ))*(polePart P (g 0):ℚ) := by rw [he]
        _ = (q:ℚ)*((pDegree (g 1):ℚ)*(polePart P (g 0):ℚ)) := by ring
        _ = (q:ℚ)*((polePart P (g 1):ℚ)*(pDegree (g 0):ℚ)) := by rw [hh]
        _ = (q:ℚ)*(polePart P (g 1):ℚ)*(pDegree (g 0):ℚ) := by ring
    exact_mod_cast H

open OAI.NumberTheory.Vojta.Unbounded.Four P931.UpstreamRadical in
theorem infinite_integer_pairs_strict_both_covered [DecidableEq K]
    (k : Fin 2 → ℕ) (hk : ∀ i, 3 ≤ k i) (hkl : k 1 ≤ k 0) (hc : lowerCovered (k 0-1) (k 1))
    (S : Set (Fin 2 → ℤ)) (hS : S.Infinite)
    (hgood : ∀ x ∈ S, (∀ i, 1 ≤ x i) ∧ SharedBlockSupport k x ∧ x 0 ≤ x 1) :
    ∃ g : Fin 2 → RatFunc ℂ,
      (∀ i c, g i ≠ RatFunc.C c) ∧
      (∀ i, ∃ p q : ℚ[X], (g i).num = p.map (algebraMap ℚ ℂ) ∧
        (g i).denom = q.map (algebraMap ℚ ℂ)) ∧
      pPoles (g 0) = pPoles (g 1) ∧
      (∃ P ∈ pPoles (g 0), ∀ c : ℂ, P = some c → Complex.conjAe c = c) ∧
      (∀ i P, P ∈ pPoles (g i) → ∀ Q ∈ pPoles (g i), polePart P (g i) = polePart Q (g i)) ∧
      ((pPoles (g 0)).card +
        ((pMarks (g 0) ((Finset.range (k 0)).image (fun a : ℕ => -(a:ℂ))) \
          pMarks (g 1) ((Finset.range (k 1)).image (fun a : ℕ => -(a:ℂ)))) ∪
         (pMarks (g 1) ((Finset.range (k 1)).image (fun a : ℕ => -(a:ℂ))) \
          pMarks (g 0) ((Finset.range (k 0)).image (fun a : ℕ => -(a:ℂ))))).card ≤ 2) ∧
      0 < pDegree (g 0) ∧ pDegree (g 0) ≤ pDegree (g 1) ∧
      (∀ P ∈ pPoles (g 0), (polePart P (g 1) : ℚ)/(polePart P (g 0) : ℚ) =
        (pDegree (g 1) : ℚ)/(pDegree (g 0) : ℚ)) ∧
      ((k 0 : ℤ)-1)*pDegree (g 0) < (k 1 : ℤ)*pDegree (g 1) ∧
      ((k 1 : ℤ)-1)*pDegree (g 1) < (k 0 : ℤ)*pDegree (g 0) ∧
      IntermediateField.adjoin ℂ (Set.range g) = ⊤ := by
  obtain ⟨g,hnc,hcoef,hp,hbase,hord,hbudget,hpos,hdeg,hratio,hw,hu,hgen⟩ :=
    infinite_integer_pairs_strict_upper k hk hkl S hS hgood
  exact ⟨g,hnc,hcoef,hp,hbase,hord,hbudget,hpos,hdeg,hratio,
    strict_lower_complex_projective_covered g k hk hc hnc hcoef hp hbase hord hbudget hpos hratio hw,hu,hgen⟩

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.noLowerNegativeLabelsCovered
#print axioms P931.UpstreamCurve.strict_lower_complex_projective_covered

#print axioms P931.UpstreamCurve.infinite_integer_pairs_strict_both_covered
