module
public import Erdos931.Geometry.Strict.StrictOddLinearRank

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial GeneralFirstOrder
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

theorem strictOddSpace_rank (k l q j : ℕ) (hq : 3≤q) (F G : InfinityPoleMap K)
    (hF : ¬∃ c : K,F.map=RatFunc.C c) (hG : ¬∃ c : K,G.map=RatFunc.C c)
    (hp : F.poles=G.poles)
    (he : (exceptional (strictAPLabels k) (strictAPLabels l) F G).card≤1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M=(G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles,(pole G a:ℤ)*F.M=(G.M:ℤ)*pole F a)
    (hgen : IntermediateField.adjoin K ({F.map,G.map}:Set (RatFunc K))=⊤)
    (hM : 2<F.M)
    (hNo : strictOddNoProjection q F.map (strictAPRationalRatio k l F.map G.map) hF) :
    Module.finrank (RatFunc K) (strictRows_ratSpan (strictOddSpace (K:=K) k l q F.M G.M j))≤q := by
  let R := strictAPRationalRatio k l F.map G.map
  let N := strictOddSpace (K:=K) k l q F.M G.M j
  let ev := eval₂RingHom (strictFactorCoeffEval F.map hF) R
  let S : Submodule (RatFunc K) (StrictShiftIndex q 3→RatFunc K) :=
    { carrier := {p | (∀ s : Fin (q+1),p (s,1)=0) ∧
          ev (strictOddPair 0 p)+G.map^2*ev (strictOddPair 2 p)=0}
      zero_mem' := by simp [strictOddPair]
      add_mem' := by
        intro a b ha hb
        refine ⟨fun s=>by simp [ha.1 s,hb.1 s],?_⟩
        change ev (strictOddPairLin 0 (a+b))+G.map^2*ev (strictOddPairLin 2 (a+b))=0
        rw [map_add,map_add,map_add,map_add]
        have h1 := ha.2
        have h2 := hb.2
        change ev (strictOddPairLin 0 a)+G.map^2*ev (strictOddPairLin 2 a)=0 at h1
        change ev (strictOddPairLin 0 b)+G.map^2*ev (strictOddPairLin 2 b)=0 at h2
        linear_combination h1+h2
      smul_mem' := by
        intro c a ha
        refine ⟨fun s=>by simp [ha.1 s],?_⟩
        change ev (strictOddPairLin 0 (c•a))+G.map^2*ev (strictOddPairLin 2 (c•a))=0
        simp only [LinearMap.map_smul,smul_eq_C_mul,map_mul]
        have hc : ev (C c)=strictFactorCoeffEval F.map hF c := eval₂_C _ _
        rw [hc]
        have h1 := ha.2
        change ev (strictOddPairLin 0 a)+G.map^2*ev (strictOddPairLin 2 a)=0 at h1
        linear_combination (strictFactorCoeffEval F.map hF c)*h1 }
  have hspan : strictRows_ratSpan N≤S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,rfl⟩
    refine ⟨fun s=>?_,?_⟩
    · change algebraMap K[X] (RatFunc K) (p.val (s,1))=0
      rw [strictOddSpace_odd_zero k l q F.M G.M j p (s,1) rfl,map_zero]
    · exact strictOddPair_actual k l q j hq F G hF hp he hinf hfin p
  apply (Submodule.finrank_mono hspan).trans
  apply strictOddPair_rank q F.map G.map R hF (fun hz=>hG ⟨0,by simp [hz]⟩) hNo
  · apply strictOdd_primitive_sq F.map G.map hF hgen
    change 2<max F.M F.Q
    exact hM.trans_le (le_max_left _ _)
  · exact fun p=>p.property.1
  · exact fun p=>p.property.2

theorem strictOddSpace_loss (k l q j : ℕ) (hq : 3≤q) (F G : InfinityPoleMap K)
    (hF : ¬∃ c : K,F.map=RatFunc.C c) (hG : ¬∃ c : K,G.map=RatFunc.C c)
    (hp : F.poles=G.poles)
    (he : (exceptional (strictAPLabels k) (strictAPLabels l) F G).card≤1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M=(G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles,(pole G a:ℤ)*F.M=(G.M:ℤ)*pole F a)
    (hgen : IntermediateField.adjoin K ({F.map,G.map}:Set (RatFunc K))=⊤)
    (hM : 2<F.M)
    (hNo : strictOddNoProjection q F.map (strictAPRationalRatio k l F.map G.map) hF) :
    Module.finrank K (strictOddSpace (K:=K) k l q F.M G.M j)≤
        Module.finrank K (strictOddSpace (K:=K) k l q F.M G.M (j+1))+q := by
  have hr := strictOddSpace_rank k l q j hq F G hF hG hp he hinf hfin hgen hM hNo
  let d := fun i=>strictOddCap k l q F.M G.M i-j
  let N := strictOddSpace (K:=K) k l q F.M G.M j
  let T := strictOddSpace (K:=K) k l q F.M G.M (j+1)
  have hNT : T≤N := strictAPKernel_cap_mono k l _ _ (fun i=>Nat.sub_le_sub_left (by omega) _)
  have hcap : N≤strictRows_cap d := fun _ hp=>hp.1
  let : FiniteDimensional K (strictRows_cap (K:=K) d) := strictRows_cap_finite d
  let : FiniteDimensional K N := Submodule.finiteDimensional_of_le hcap
  have hL := strictRows_filtration_loss d N hcap
  have hker : LinearMap.ker ((strictRows_top d).comp N.subtype)=T.comap N.subtype := by
    ext p
    change strictRows_top d p.val=0 ↔ p.val∈T
    rw [strictRows_cap_next d p.val p.property.1]
    constructor
    · intro he
      exact ⟨fun i u hu=>he i u (by dsimp [d] at *; omega),p.property.2⟩
    · intro he i u hu
      exact he.1 i u (by dsimp [d] at *; omega)
  rw [hker, (Submodule.comapSubtypeEquivOfLe hNT).finrank_eq] at hL
  exact hL.trans (Nat.add_le_add_left hr _)

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictOddSpace_rank
#print axioms Conjectures.Erdos.P931.strictOddSpace_loss
