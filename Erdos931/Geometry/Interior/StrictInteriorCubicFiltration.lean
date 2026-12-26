module
public import Erdos931.Geometry.Interior.StrictInteriorCubicCaps
public import Erdos931.Geometry.Interior.StrictInteriorCapFiltration

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial GeneralFirstOrder
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

abbrev strictCubicRank (K : Type*) [Field K] [DecidableEq K] (k l M D j : ℕ) :=
  Module.finrank (RatFunc (RatFunc K))
    (strictTwistedSpan (strictAPRootPoly k : K[X]) (strictCubicSpace (K:=K) k l M D j))

omit [CharZero K] [IsAlgClosed K] in
theorem strictCubicRank_active (k l M D j : ℕ)
    (h : 0<strictCubicRank K k l M D j) :
    (strictTwistedActive (strictAPRootPoly k) (strictCubicSpace (K:=K) k l M D j)).Nonempty := by
  classical
  by_contra hn
  have hz : ∀ p : strictCubicSpace (K:=K) k l M D j,strictTwistedRow (strictAPRootPoly k) p.val=0 := by
    intro p
    funext s
    by_contra hs
    exact hn ⟨s,(strictTwistedActive_mem _ _ _).mpr ⟨p,hs⟩⟩
  have hb : strictTwistedSpan (strictAPRootPoly k) (strictCubicSpace (K:=K) k l M D j)=⊥ := by
    apply le_antisymm _ bot_le
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    change strictTwistedRow (strictAPRootPoly k) p.val∈(⊥ : Submodule (RatFunc (RatFunc K)) (Fin 4→RatFunc (RatFunc K)))
    rw [hz]
    exact Submodule.zero_mem _
  unfold strictCubicRank at h
  rw [hb,finrank_bot] at h
  omega

omit [CharZero K] [IsAlgClosed K] in
theorem strictCubicRank_mono (k l M D j t : ℕ) (h : j≤t) :
    strictCubicRank K k l M D t≤strictCubicRank K k l M D j := by
  apply Submodule.finrank_mono
  apply strictTwistedSpan_mono
  exact strictAPKernel_cap_mono k l _ _ (fun i=>Nat.sub_le_sub_left h _)

omit [CharZero K] [IsAlgClosed K] in
theorem strictCubicRank_zero (k l M D j : ℕ) (h : strictCubicRank K k l M D j=0) :
    Module.finrank K (strictCubicSpace (K:=K) k l M D j)=0 := by
  have hb := Submodule.finrank_eq_zero.mp h
  have hz : strictCubicSpace (K:=K) k l M D j=⊥ := by
    apply le_antisymm _ bot_le
    intro p hp
    have hrow : strictTwistedRow (strictAPRootPoly k) p∈
      strictTwistedSpan (strictAPRootPoly k) (strictCubicSpace (K:=K) k l M D j) :=
      Submodule.subset_span ⟨⟨p,hp⟩,rfl⟩
    rw [hb] at hrow
    exact strictTwistedRow_injective _ (strictAPRootPoly_monic (K:=K) k).ne_zero _
      (by simpa using hrow)
  rw [hz,finrank_bot]

theorem strictCubicRank_growth (k l j : ℕ) (F G : InfinityPoleMap K)
    (hk : 0<k)
    (hlo : ((k:ℤ)-1)*(F.M:ℤ)<(l:ℤ)*G.M)
    (hhi : ((l:ℤ)-1)*(G.M:ℤ)<(k:ℤ)*F.M)
    (hp : F.poles=G.poles)
    (hj : (exceptional (strictAPLabels k) (strictAPLabels l) F G).card≤1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M=(G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles,(pole G a:ℤ)*F.M=(G.M:ℤ)*pole F a)
    (hgen : IntermediateField.adjoin K ({F.map,G.map}:Set (RatFunc K))=⊤)
    (hlarge : 4*(l-3)<F.M)
    (hn : 0<strictCubicRank K k l F.M G.M (j+3)) :
    strictCubicRank K k l F.M G.M (j+3)+2≤strictCubicRank K k l F.M G.M j := by
  let U := strictCubicSpace (K:=K) k l F.M G.M (j+3)
  let V := strictCubicSpace (K:=K) k l F.M G.M j
  have hUV : U≤V := strictAPKernel_cap_mono k l _ _ (fun i=>Nat.sub_le_sub_left (by omega) _)
  let σ := strictRatShiftEquiv (algebraMap K (RatFunc K) 2)
  have hn' : 0<strictCubicRank K k l F.M G.M j :=
    lt_of_lt_of_le hn (strictCubicRank_mono k l F.M G.M j (j+3) (by omega))
  have hus := strictCubicSpace_nonstable k l (j+3) F G hk hlo hhi hp hj hinf hfin hgen hlarge
    (strictCubicRank_active k l F.M G.M (j+3) hn)
  have hvs := strictCubicSpace_nonstable k l j F G hk hlo hhi hp hj hinf hfin hgen hlarge
    (strictCubicRank_active k l F.M G.M j hn')
  apply strictSigmaSpace_twoSidedGrowth σ _ _
    (strictTwistedSpan_mono (strictAPRootPoly k) U V hUV) _ _ hus hvs
  · exact strictTwistedSpan_shift_le (strictAPRootPoly k) 2 (-(k:K)-1) ((k:K)-1)
      (strictAPRootPoly_shift_pos k) U V hUV
      (fun p hp=>strictAPKernel_shift_sub_cap k l _ j _ _ _ ⟨p,hp⟩
        (strictGridShift_AP_pos k l p hp.2))
  · have hs : σ.symm=strictRatShiftEquiv (algebraMap K (RatFunc K) (-2)) := by
      ext f
      change strictRatShift (-(algebraMap K (RatFunc K) 2)) f=
        strictRatShift (algebraMap K (RatFunc K) (-2)) f
      rw [map_neg]
    rw [hs]
    exact strictTwistedSpan_shift_le (strictAPRootPoly k) (-2) ((k:K)+1) (1-(k:K))
      (strictAPRootPoly_shift_neg k) U V hUV
      (fun p hp=>strictAPKernel_shift_sub_cap k l _ j _ _ _ ⟨p,hp⟩
        (strictGridShift_AP_neg k l p hp.2))

omit [CharZero K] [IsAlgClosed K] in
theorem strictCubicSpace_loss (k l M D j : ℕ) :
    Module.finrank K (strictCubicSpace (K:=K) k l M D j) ≤
      Module.finrank K (strictCubicSpace (K:=K) k l M D (j+1))+
      (l-2)*strictCubicRank K k l M D j := by
  have he : (fun i : StrictShiftIndex 3 (l-2)=>strictCubicCap k l M D i-j-1)=
      (fun i=>strictCubicCap k l M D i-(j+1)) := by funext i; omega
  have hh := strictAPKernel_filtration_loss k l (fun i : StrictShiftIndex 3 (l-2)=>strictCubicCap k l M D i-j)
      (strictAPRootPoly k : K[X]) (strictAPRootPoly_monic (K:=K) k).ne_zero
  rw [he] at hh
  exact hh

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictCubicRank_active
#print axioms Conjectures.Erdos.P931.strictCubicRank_mono
#print axioms Conjectures.Erdos.P931.strictCubicRank_zero
#print axioms Conjectures.Erdos.P931.strictCubicRank_growth
#print axioms Conjectures.Erdos.P931.strictCubicSpace_loss
