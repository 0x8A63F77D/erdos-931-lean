module
public import Erdos931.Geometry.Interior.StrictInteriorPoleRatios
public import Erdos931.Integer.IntegerBipolarGeneral

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931 Conjectures.Erdos.P931.LowerEndpoint
open Conjectures.Erdos.P931.UpperEndpoint
open scoped BigOperators

def integerBipolar_realGrid (k : ℕ) : Finset ℝ :=
  (comparableCentered k).image (fun x:ℝ=>2*x)

theorem integerBipolar_realGrid_cast (k : ℕ) (hk : 1≤k) :
    (integerBipolar_realGrid k).image (fun x:ℝ=>(x:ℂ))=comparableCenterGrid k := by
  unfold integerBipolar_realGrid comparableCentered comparableCenterGrid comparableOuter
  rw [Finset.image_image,Finset.image_image]
  apply Finset.image_congr
  intro i hi
  rw [Function.comp_apply,Function.comp_apply,Complex.ofReal_mul,Complex.ofReal_ofNat,
      Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_div,Complex.ofReal_sub,
      Complex.ofReal_natCast,Complex.ofReal_one,Complex.ofReal_ofNat,
      Nat.cast_sub hk,Nat.cast_one]
  ring

theorem integerBipolar_geometry_share
    (F G : InfinityPoleMap ℂ) (k l : ℕ) (hk : 1≤k) (hl : 1≤l)
    (hgeom : StrictInteriorGeometry F G k l) (hQ : F.Q≠0) :
    comparableFibreShare F.map G.map (integerBipolar_realGrid k) (integerBipolar_realGrid l) ∧
      comparableFibreShare G.map F.map (integerBipolar_realGrid l) (integerBipolar_realGrid k) := by
  have hmark := hgeom.sharedBipolar hQ
  rw [← integerBipolar_realGrid_cast k hk,← integerBipolar_realGrid_cast l hl] at hmark
  constructor
  · intro v hv x hx
    have hm : x∈G.marks ((integerBipolar_realGrid l).image (fun x:ℝ=>(x:ℂ))) :=
      Finset.mem_biUnion.mpr ⟨(v:ℂ),Finset.mem_image.mpr ⟨v,hv,rfl⟩,Multiset.mem_toFinset.mpr hx⟩
    rw [← hmark] at hm
    obtain ⟨u,hu,hxu⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hu
    exact ⟨w,hw,Multiset.mem_toFinset.mp hxu⟩
  · intro v hv x hx
    have hm : x∈F.marks ((integerBipolar_realGrid k).image (fun x:ℝ=>(x:ℂ))) :=
      Finset.mem_biUnion.mpr ⟨(v:ℂ),Finset.mem_image.mpr ⟨v,hv,rfl⟩,Multiset.mem_toFinset.mpr hx⟩
    rw [hmark] at hm
    obtain ⟨u,hu,hxu⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hu
    exact ⟨w,hw,Multiset.mem_toFinset.mp hxu⟩

/-- The true integer-slope two-pole geometry reduces to the remaining
primitive degree-two case, with an actual polynomial square relation.
No finite checks or Sabatino input are used. -/
theorem strictInterior_integer_bipolar_degree
    (F G : InfinityPoleMap ℂ) (k l d : ℕ) (hk : 3≤k) (hl : 3≤l) (hd : 2≤d)
    (hgeom : StrictInteriorGeometry F G k l) (hQ : F.Q≠0) (hD : G.M=d*F.M) :
    ∃ P : ℂ[X], P.natDegree=2*d ∧ aeval F.map P=G.map^2 ∧
      F.M=2 ∧ F.Q=1 ∧ G.M=2*d ∧ G.Q=d := by
  classical
  let m := F.Q
  have hm : 0<m := Nat.pos_of_ne_zero hQ
  have hm0 : F.M=2*m ∧ G.M=2*G.Q := by
    rcases hgeom.sameMode with h|h
    · exact False.elim (hQ h.1)
    · exact h
  have hFM : F.map.num.natDegree=2*m := hm0.1
  have hGM : G.map.num.natDegree=2*m*d := by
    change G.M=2*m*d
    rw [hD,hm0.1]
    ring
  have hGQ : G.map.denom.natDegree=m*d := by
    change G.Q=m*d
    have hh : G.M=2*m*d := hGM
    rw [Nat.mul_assoc] at hh
    omega
  have hFr : ∀ a∈F.map.denom.roots,a=0 := by
    intro a ha
    exact Finset.mem_singleton.mp (hgeom.polesAtZero (Multiset.mem_toFinset.mpr ha))
  have hGr : ∀ a∈G.map.denom.roots,a=0 := by
    intro a ha
    exact Finset.mem_singleton.mp (hgeom.polesAtZero (hgeom.samePoles.symm ▸
      (show a∈G.poles from Multiset.mem_toFinset.mpr ha)))
  have hF0 : F.map.num≠0 := by intro h; rw [h,natDegree_zero] at hFM; omega
  have hG0 : G.map.num≠0 := by intro h; rw [h,natDegree_zero] at hGM; nlinarith
  have hFl := leadingCoeff_ne_zero.mpr hF0
  have hGl := leadingCoeff_ne_zero.mpr hG0
  have hFc := ratFunc_num_constant_ne_zero F.map hFr hm
  have hGc := ratFunc_num_constant_ne_zero G.map hGr (by rw [hGQ]; exact Nat.mul_pos hm (by omega))
  have hFlr : ((F.map.num.leadingCoeff.re:ℝ):ℂ)=F.map.num.leadingCoeff := by
    apply Complex.ext
    · simp
    · simpa using (conjFixed_leading F.map hgeom.fixedF).symm
  have hGlr : ((G.map.num.leadingCoeff.re:ℝ):ℂ)=G.map.num.leadingCoeff := by
    apply Complex.ext
    · simp
    · simpa using (conjFixed_leading G.map hgeom.fixedG).symm
  have hFcr : (((F.map.num.coeff 0).re:ℝ):ℂ)=F.map.num.coeff 0 := by
    apply Complex.ext
    · simp
    · simpa using ((conjFixed_realCoeffs F.map hgeom.fixedF).1 0).symm
  have hGcr : (((G.map.num.coeff 0).re:ℝ):ℂ)=G.map.num.coeff 0 := by
    apply Complex.ext
    · simp
    · simpa using ((conjFixed_realCoeffs G.map hgeom.fixedG).1 0).symm
  let a := G.map.num.leadingCoeff.re/F.map.num.leadingCoeff.re^d
  let b := (G.map.num.coeff 0).re/(F.map.num.coeff 0).re^d
  have haC : (a:ℂ)=G.map.num.leadingCoeff/F.map.num.leadingCoeff^d := by
    simp only [a,Complex.ofReal_div,Complex.ofReal_pow,hGlr,hFlr]
  have hbC : (b:ℂ)=G.map.num.coeff 0/(F.map.num.coeff 0)^d := by
    simp only [b,Complex.ofReal_div,Complex.ofReal_pow,hGcr,hFcr]
  have ha0 : a≠0 := Complex.ofReal_ne_zero.mp (by rw [haC]; exact div_ne_zero hGl (pow_ne_zero _ hFl))
  have hb0 : b≠0 := Complex.ofReal_ne_zero.mp (by rw [hbC]; exact div_ne_zero hGc (pow_ne_zero _ hFc))
  have ha : G.map.num.leadingCoeff=(a:ℂ)*F.map.num.leadingCoeff^d := by
    rw [haC,div_mul_cancel₀ _ (pow_ne_zero _ hFl)]
  have hb : G.map.num.coeff 0=(b:ℂ)*(F.map.num.coeff 0)^d := by
    rw [hbC,div_mul_cancel₀ _ (pow_ne_zero _ hFc)]
  let s := 2*comparableOuter l
  let t := 2*comparableInner l
  have hg : 0<s^2-t^2 := by dsimp [s,t]; nlinarith only [comparableCentered_gap_pos l hl]
  have hs : 0<s := by dsimp [s]; linarith only [comparableOuter_ge_one l hl]
  have ht : 0≤t := by dsimp [t]; linarith only [(comparableInner_bound l).1]
  have hst : t<s := by
    by_contra! hh
    exact (not_lt_of_ge ((sq_le_sq₀ hs.le ht).mpr hh)) (sub_pos.mp hg)
  have hT (v : ℝ) (hv : v∈integerBipolar_realGrid l) : t^2≤v^2 ∧ v^2≤s^2 := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨h1,h2⟩ := comparableCentered_square_bounds l hl u hu
    dsimp [s,t]
    constructor <;> nlinarith
  have hsel : s∈integerBipolar_realGrid l ∧ -s∈integerBipolar_realGrid l ∧
      t∈integerBipolar_realGrid l ∧ -t∈integerBipolar_realGrid l := by
    obtain ⟨h1,h2,h3,h4⟩ := comparableCentered_extrema l hl
    refine ⟨Finset.mem_image.mpr ⟨_,h1,rfl⟩,Finset.mem_image.mpr ⟨_,h2,by dsimp [s]; ring⟩,
      Finset.mem_image.mpr ⟨_,h3,rfl⟩,Finset.mem_image.mpr ⟨_,h4,by dsimp [t]; ring⟩⟩
  obtain ⟨hFG,hGF⟩ := integerBipolar_geometry_share F G k l (by omega) (by omega) hgeom hQ
  obtain ⟨P,hP,_,hPc,hpoint⟩ := integerBipolar_roundtrip_saturation_extrema F.map G.map m d hm (by omega)
    (integerBipolar_realGrid k) (integerBipolar_realGrid l) s t hg hT hsel
    hFr hGr hFM hGM rfl hGQ hFG hGF a b ha0 hb0 ha hb
  have hN := integerBipolar_numerator_identity_extrema F.map G.map P m d hm (by omega)
    s t hs ht hst hFr hGr hFM hGM rfl hGQ hP a ha hPc hpoint
  have he := integerBipolar_actual_identity F.map G.map P m d hP hgeom.denominatorF
    (by rw [hgeom.denominatorG]; congr 1) hN
  have hnon : ¬∃ c : ℂ,F.map=RatFunc.C c := by
    rintro ⟨c,hc⟩
    exact TripleProjective.infinityMap_nonConstant F c hc
  have hprim := integerBipolar_primitive_degree F.map G.map P hnon hgeom.primitive he
  have hM : F.M≤2 := (le_max_left _ _).trans hprim
  have hm1 : m=1 := by omega
  have hPdeg : P.natDegree=2*d := by
    apply le_antisymm hP
    by_contra! hh
    have hzero := coeff_eq_zero_of_natDegree_lt hh
    rw [hPc,Complex.ofReal_pow] at hzero
    exact (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ha0)) hzero
  have hGM' : G.M=2*m*d := hGM
  have hGQ' : G.Q=m*d := hGQ
  rw [hm1,mul_one] at hGM'
  rw [hm1,one_mul] at hGQ'
  exact ⟨P,hPdeg,he,by omega,hm1,hGM',hGQ'⟩

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.integerBipolar_realGrid_cast
#print axioms P931.UpstreamCurve.integerBipolar_geometry_share
#print axioms P931.UpstreamCurve.strictInterior_integer_bipolar_degree
