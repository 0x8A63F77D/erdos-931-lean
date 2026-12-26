module
public import Erdos931.Integer.P931IntegerBipolarGeometry

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931 Conjectures.Erdos.P931.LowerEndpoint
open scoped BigOperators

theorem integerBipolar_neg_mem_grid (k : ℕ) (hk : 1≤k) (w : ℂ)
    (hw : w∈comparableCenterGrid k) : -w∈comparableCenterGrid k := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
  refine Finset.mem_image.mpr ⟨k-1-i,Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),?_⟩
  have hie := Finset.mem_range.mp hi
  rw [Nat.cast_sub (show i≤k-1 by omega),Nat.cast_sub hk,Nat.cast_one]
  ring

theorem integerBipolar_root_exists (F : InfinityPoleMap ℂ) (z : ℂ) :
    ∃ x : ℂ,x∈(F.fiberPoly z).roots := by
  apply Multiset.card_pos_iff_exists_mem.mp
  rw [IsAlgClosed.card_roots_eq_natDegree,F.fiberPoly_degree]
  exact F.M_pos

theorem integerBipolar_value_iff_root (F : InfinityPoleMap ℂ) (x z : ℂ)
    (hd : F.map.denom.eval x≠0) :
    normalizedMapAt F.map x=z ↔ x∈(F.fiberPoly z).roots := by
  rw [normalizedMapAt,div_eq_iff hd,mem_roots (F.fiberPoly_ne_zero z)]
  simp [InfinityPoleMap.fiberPoly,IsRoot,sub_eq_zero]

/-- Evaluation of the actual square relation at a nonpolar point,
via the already verified homogeneous polynomial rather than an
unrestricted evaluation homomorphism on rational functions. -/
theorem integerBipolar_eval_relation
    (F G : RatFunc ℂ) (P : ℂ[X]) (m d : ℕ)
    (hP : P.natDegree≤2*d) (hFden : F.denom=X^m) (hGden : G.denom=X^(m*d))
    (hrel : aeval F P=G^2) (x : ℂ) (hx : x≠0) :
    P.eval (normalizedMapAt F x)=(normalizedMapAt G x)^2 := by
  have h := integerHomogenized_aeval P F m (2*d) hP hFden
  rw [hrel,show m*(2*d)=m*d*2 by ring,pow_mul] at h
  let Xr : RatFunc ℂ := RatFunc.X
  have hX : Xr≠0 := by
    change algebraMap ℂ[X] (RatFunc ℂ) X≠0
    exact (map_ne_zero_iff _ (RatFunc.algebraMap_injective ℂ)).mpr X_ne_zero
  have hG : G=algebraMap ℂ[X] (RatFunc ℂ) G.num/Xr^(m*d) := by
    calc
      G = algebraMap ℂ[X] (RatFunc ℂ) G.num / algebraMap ℂ[X] (RatFunc ℂ) G.denom := (RatFunc.num_div_denom G).symm
      _ = _ := by rw [hGden,map_pow,RatFunc.algebraMap_X]
  have hN : integerHomogenized P F.num m (2*d)=G.num^2 := by
    apply RatFunc.algebraMap_injective ℂ
    calc
      _ = G^2*(Xr^(m*d))^2 := h.symm
      _ = _ := by
        conv_lhs => rw [hG,div_pow,div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ hX))]
        rw [map_pow]
  have he := congrArg (fun U : ℂ[X]=>U.eval x) hN
  rw [integerHomogenized_eval P F.num m (2*d) hP x hx,eval_pow] at he
  rw [normalizedMapAt,normalizedMapAt,hFden,hGden,eval_pow,eval_pow,eval_X,div_pow,← pow_mul]
  apply (eq_div_iff (pow_ne_zero _ hx)).mpr
  rw [show m*d*2=m*(2*d) by ring]
  exact he

/-- Full finite inverse-image equality (I2) in the frozen proof,
for the actual primitive degree-two bipolar case.  It is obtained
without an assumed proper image theorem: the early rational map is
surjective on finite labels, and symmetry of the late grid turns
the square relation into the exact shared-root condition. -/
theorem strictInterior_integer_bipolar_inverse_image
    (F G : InfinityPoleMap ℂ) (k l d : ℕ) (hk : 3≤k) (hl : 3≤l) (hd : 2≤d)
    (hgeom : StrictInteriorGeometry F G k l) (hQ : F.Q≠0) (hD : G.M=d*F.M) :
    ∃ P : ℂ[X], P.natDegree=2*d ∧
      ∀ z : ℂ,z∈comparableCenterGrid k ↔
        P.eval z∈(comparableCenterGrid l).image (fun w:ℂ=>w^2) := by
  obtain ⟨P,hP,hrel,hFM,hFQ,hGM,hGQ⟩ :=
    strictInterior_integer_bipolar_degree F G k l d hk hl hd hgeom hQ hD
  have hFden : F.map.denom=X^1 := by rw [hgeom.denominatorF,hFQ]
  have hGden : G.map.denom=X^(1*d) := by rw [hgeom.denominatorG,hGQ,one_mul]
  have hmark := hgeom.sharedBipolar hQ
  refine ⟨P,hP,?_⟩
  intro z
  obtain ⟨x,hxF⟩ := integerBipolar_root_exists F z
  have hdF := F.fiber_eval_denom_ne_zero z x ((mem_roots (F.fiberPoly_ne_zero z)).mp hxF)
  have hx : x≠0 := by
    intro hx0
    apply hdF
    rw [hFden,hx0,pow_one,eval_X]
  have hdG : G.map.denom.eval x≠0 := by rw [hGden,eval_pow,eval_X]; exact pow_ne_zero _ hx
  have hz : normalizedMapAt F.map x=z := (integerBipolar_value_iff_root F x z hdF).mpr hxF
  have he := integerBipolar_eval_relation F.map G.map P 1 d hP.le hFden hGden hrel x hx
  rw [hz] at he
  constructor
  · intro hzmem
    have hxmem : x∈F.marks (comparableCenterGrid k) :=
      Finset.mem_biUnion.mpr ⟨z,hzmem,Multiset.mem_toFinset.mpr hxF⟩
    rw [hmark] at hxmem
    obtain ⟨w,hw,hxG⟩ := Finset.mem_biUnion.mp hxmem
    have hv : normalizedMapAt G.map x=w :=
      (integerBipolar_value_iff_root G x w hdG).mpr (Multiset.mem_toFinset.mp hxG)
    exact Finset.mem_image.mpr ⟨w,hw,by rw [he,hv]⟩
  · intro hzmem
    obtain ⟨w,hw,hwv⟩ := Finset.mem_image.mp hzmem
    have he' : (normalizedMapAt G.map x)^2=w^2 := he.symm.trans hwv.symm
    have hpm : normalizedMapAt G.map x=w ∨ normalizedMapAt G.map x= -w := sq_eq_sq_iff_eq_or_eq_neg.mp he'
    have hxmem : x∈G.marks (comparableCenterGrid l) := by
      rcases hpm with h|h
      · exact Finset.mem_biUnion.mpr ⟨w,hw,Multiset.mem_toFinset.mpr ((integerBipolar_value_iff_root G x w hdG).mp h)⟩
      · exact Finset.mem_biUnion.mpr ⟨-w,integerBipolar_neg_mem_grid l (by omega) w hw,
          Multiset.mem_toFinset.mpr ((integerBipolar_value_iff_root G x (-w) hdG).mp h)⟩
    rw [← hmark] at hxmem
    obtain ⟨u,hu,hxu⟩ := Finset.mem_biUnion.mp hxmem
    have hzu : normalizedMapAt F.map x=u :=
      (integerBipolar_value_iff_root F x u hdF).mpr (Multiset.mem_toFinset.mp hxu)
    rwa [← hzu,hz] at hu

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.integerBipolar_neg_mem_grid
#print axioms P931.UpstreamCurve.integerBipolar_root_exists
#print axioms P931.UpstreamCurve.integerBipolar_value_iff_root
#print axioms P931.UpstreamCurve.integerBipolar_eval_relation
#print axioms P931.UpstreamCurve.strictInterior_integer_bipolar_inverse_image
