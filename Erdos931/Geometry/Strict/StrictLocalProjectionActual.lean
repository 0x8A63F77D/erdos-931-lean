module
public import Erdos931.Geometry.Strict.StrictLocalProjectionLift

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial IntermediateField
variable {K : Type*} [Field K]

theorem strictProjectionLift_map (P : K[X][X]) (a b : K[X]) (n : ℕ)
    (hn : ∀ j,(P.coeff j).natDegree≤n) (hb : b≠0) :
    (strictProjectionLift P a b n).map (algebraMap K[X] (RatFunc K)) =
      C ((algebraMap K[X] (RatFunc K) b)^n)*
      P.map (aeval (algebraMap K[X] (RatFunc K) a/algebraMap K[X] (RatFunc K) b)).toRingHom := by
  ext j
  rw [coeff_map,strictProjectionLift_coeff,strictProjectionCoeff_eval _ _ _ _ (hn j) hb,
    coeff_C_mul,coeff_map,AlgHom.toRingHom_eq_coe,RingHom.coe_coe]

/-- Relation after clearing a rational value's denominator, with
the projected variable's argument already reversed. -/
def strictProjectionLogRelation (A B U V : K[X]) : K[X][X] :=
    C V*(A.map (C : K→+*K[X]))-C U*(B.map (C : K→+*K[X]))

theorem strictProjectionLogRelation_leading (A B U V : K[X])
    (hUV : U.natDegree=V.natDegree) (hLC : U.leadingCoeff=V.leadingCoeff)
    (hV : V≠0) (hAB : A-B≠0) :
    strictBaseLeading (strictProjectionLogRelation A B U V)=C V.leadingCoeff*(A-B) := by
  let P := strictProjectionLogRelation A B U V
  have hs : Bivariate.swap P=V.map C*C A-U.map C*C B := by
    unfold P strictProjectionLogRelation
    simp only [map_sub,map_mul,Bivariate.swap_C,Bivariate.swap_map_C]
  have hcoeff : (Bivariate.swap P).coeff V.natDegree=C V.leadingCoeff*(A-B) := by
    rw [hs,coeff_sub,coeff_mul_C,coeff_mul_C,coeff_map,coeff_map,←hUV,coeff_natDegree,
      hUV,coeff_natDegree,hLC]
    ring
  have hn : (Bivariate.swap P).coeff V.natDegree≠0 := by
    rw [hcoeff]
    exact mul_ne_zero (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hV)) hAB
  have hd : (Bivariate.swap P).natDegree=V.natDegree := by
    apply le_antisymm _ (le_natDegree_of_ne_zero hn)
    rw [hs]
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans (by simp)
    · exact natDegree_mul_le.trans (by simp [hUV])
  rw [strictBaseLeading,←coeff_natDegree,hd,hcoeff]

/-- The actual degree over an intermediate field containing F and a
rational function of 1/G, bounded by the latter's local order at zero.
Common normalized poles ensure the full reciprocal G specialization. -/
theorem strictLocalProjection_actual (F G : InfinityPoleMap K)
    (hF : ¬∃ c : K,F.map=RatFunc.C c)
    (hFd : F.map.denom=(X:K[X])^F.Q) (hGd : G.map.denom=(X:K[X])^G.Q)
    (hmode : F.Q≠0→G.Q≠0) (E : IntermediateField K (RatFunc K))
    (hFE : F.map∈E)
    (A B U V : K[X]) (hUV : U.natDegree=V.natDegree)
    (hLC : U.leadingCoeff=V.leadingCoeff) (hV : V≠0)
    (hAB : A-B≠0)
    (hBE : algebraMap K[X] (RatFunc K) U/algebraMap K[X] (RatFunc K) V∈E)
    (hrel : aeval G.map⁻¹ A=
      (algebraMap K[X] (RatFunc K) U/algebraMap K[X] (RatFunc K) V)*aeval G.map⁻¹ B)
    (n : ℕ) (horder : ¬(X:K[X])^(n+1)∣A-B) :
    (minpoly E G.map⁻¹).natDegree≤n := by
  let x := G.map⁻¹
  let P := strictTracePoleRelation F.map G.map.denom G.map.num
  let W := F.map⁻¹
  let a : E := ⟨W,E.inv_mem hFE⟩
  let ψ := algebraMap K[X] (RatFunc K)
  let φ : K[X]→+*E := (aeval a).toRingHom
  let θ := algebraMap E (RatFunc K)
  let PL := strictProjectionLift P F.map.denom F.map.num (Bivariate.swap P).natDegree
  have hF0 : F.map≠0 := fun h=>hF ⟨0,by simp [h]⟩
  have hFn : F.map.num≠0 := by intro h; have h' := F.degree_lt; simp [h] at h'
  have hGn : G.map.num≠0 := by intro h; have h' := G.degree_lt; simp [h] at h'
  have hval (hQ : F.Q≠0) : G.map.denom.coeff 0=0 ∧ G.map.num.coeff 0≠0 := by
    have hgq := hmode hQ
    refine ⟨?_,?_⟩
    · rw [hGd,coeff_X_pow]; simp [Ne.symm hgq]
    · -- Coprimality of numerator and denominator at the only finite pole.
      have hcop := G.map.isCoprime_num_denom
      intro hz
      obtain ⟨r,s,he⟩ := hcop
      have hh := congrArg (Polynomial.eval 0) he
      simp [eval_add,eval_mul,←coeff_zero_eq_eval_zero,hz,hGd,zero_pow hgq] at hh
  obtain ⟨c,hc,hspec⟩ := strictTracePoleRelation_special_zero F.map G.map.denom G.map.num
    F.M F.Q G.M rfl hFd F.degree_lt.le G.degree_lt rfl hGn hval
  have hPd : P.natDegree=F.M := by
    apply le_antisymm (strictTracePoleRelation_degree _ _ _)
    have hh := congrArg natDegree hspec
    rw [natDegree_C_mul hc,natDegree_X_pow] at hh
    exact hh.symm.trans_le natDegree_map_le
  have hPL := strictProjectionLift_degree P F.map.denom F.map.num (Bivariate.swap P).natDegree F.degree_lt hFn c hc
    (by rw [hPd]; exact hspec)
  have hPLn : PL≠0 := by intro hz; have hh := hPL.1; change PL.natDegree=P.natDegree at hh; rw [hz,natDegree_zero,hPd] at hh; have := F.M_pos; omega
  have hW : ¬∃ c : K,W=RatFunc.C c := by
    rintro ⟨z,hz⟩
    exact hF ⟨z⁻¹,by rw [←inv_inv F.map,show F.map⁻¹=W from rfl,hz,map_inv₀]⟩
  have hcomp : θ.comp φ=(aeval W).toRingHom := by
    ext z
    · simp [θ,φ]
    · simp only [RingHom.comp_apply,φ,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,aeval_X]
      rfl
  have hφ : Function.Injective φ := by
    intro y z h
    apply (transcendental_iff_injective.mp (RatFunc.transcendental_of_ne_C W hW))
    have hh := congrArg θ h
    change (θ.comp φ) y=(θ.comp φ) z at hh
    rw [hcomp] at hh
    exact hh
  let P' := P.map φ
  have hPn : P'≠0 := (Polynomial.map_ne_zero_iff hφ).mpr (by intro h; rw [h,natDegree_zero] at hPd; exact F.M_pos.ne' hPd.symm)
  have hWrat : ψ F.map.denom/ψ F.map.num=W := by
    dsimp [W,ψ]
    exact (inv_div _ _).symm.trans (congrArg Inv.inv (RatFunc.num_div_denom F.map))
  have hGrat : ψ G.map.denom/ψ G.map.num=x := by
    dsimp [x,ψ]
    exact (inv_div _ _).symm.trans (congrArg Inv.inv (RatFunc.num_div_denom G.map))
  have hP'z : aeval x P'=0 := by
    rw [show P'=P.map φ from rfl,aeval_def,eval₂_map,hcomp]
    have hh := strictTracePoleRelation_vanish F.map hF0 F.degree_lt G.map.denom G.map.num hGn
    rw [hGrat] at hh
    exact hh
  have hPLmap : PL.map ψ=C ((ψ F.map.num)^(Bivariate.swap P).natDegree)*P'.map θ := by
    rw [strictProjectionLift_map _ _ _ _ ((strictLateFour_coeffBound_iff _ _).mpr le_rfl) hFn,
      hWrat,show P'=P.map φ from rfl,Polynomial.map_map,hcomp]
  let u : E := ⟨ψ U/ψ V,hBE⟩
  let Q' := A.map (algebraMap K E)-C u*(B.map (algebraMap K E))
  let QL := strictProjectionLogRelation A B U V
  have hQlead := strictProjectionLogRelation_leading A B U V hUV hLC hV hAB
  have hQLn : QL≠0 := by
    intro hz
    change strictBaseLeading QL=_ at hQlead
    rw [hz,strictBaseLeading,map_zero,leadingCoeff_zero] at hQlead
    exact (mul_ne_zero (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hV)) hAB) hQlead.symm
  have hvψ : ψ V≠0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr hV
  have hQLmap : QL.map ψ=C (ψ V)*Q'.map θ := by
    unfold QL Q' strictProjectionLogRelation
    simp only [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_map]
    have he : ψ.comp (C : K→+*K[X])=algebraMap K (RatFunc K) := rfl
    rw [he,show θ.comp (algebraMap K E)=algebraMap K (RatFunc K) from IsScalarTower.algebraMap_eq K E (RatFunc K) |>.symm]
    change _=C (ψ V)*(_-C (ψ U/ψ V)*_)
    rw [mul_sub,←mul_assoc,←C_mul,←mul_div_assoc,mul_div_cancel_left₀ _ hvψ]
  have hQ'n : Q'≠0 := by intro hz; rw [hz,Polynomial.map_zero,mul_zero] at hQLmap; exact ((Polynomial.map_ne_zero_iff (RatFunc.algebraMap_injective K)).mpr hQLn) hQLmap
  have hQ'z : aeval x Q'=0 := by
    simp only [Q',map_sub,map_mul,aeval_def,eval₂_C,eval₂_map,←IsScalarTower.algebraMap_eq]
    exact sub_eq_zero.mpr hrel
  have horder' : ¬(X:K[X])^(n+1)∣strictBaseLeading QL := by
    rw [hQlead]
    intro h
    exact horder ((isUnit_C.mpr (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hV))).dvd_mul_left.mp h)
  have hPLz : (PL.map ψ).eval x=0 := by rw [hPLmap,eval_mul,eval_C,eval_map,←aeval_def,hP'z,mul_zero]
  have hQLz : (QL.map ψ).eval x=0 := by rw [hQLmap,eval_mul,eval_C,eval_map,←aeval_def,hQ'z,mul_zero]
  apply strictLocalProjection_minpoly E x PL QL hPLn hQLn hPLz hQLz P' Q' hPn hQ'n hP'z hQ'z (c:=c*(F.map.num.leadingCoeff)^((Bivariate.swap P).natDegree)) (n:=n)
  · rw [hPLmap]; exact dvd_mul_left _ _
  · rw [hQLmap]; exact dvd_mul_left _ _
  · exact mul_ne_zero hc (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hFn))
  · rw [show PL.natDegree=P.natDegree from hPL.1]; exact hPL.2
  · exact horder'

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictProjectionLift_map
#print axioms Conjectures.Erdos.P931.strictProjectionLogRelation_leading
#print axioms Conjectures.Erdos.P931.strictLocalProjection_actual
