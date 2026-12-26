module
public import Conjectures.Erdos.P931.StrictInteriorGridDimension

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial GeneralFirstOrder
open scoped BigOperators
noncomputable section

/-- The sum of strict weight numerators, before rounding individual caps. -/
theorem strictCubicNumerator_sum (k l M D : ℕ) (hl : 2≤l) :
    (∑ i : StrictShiftIndex 3 (l-2),strictCubicNumerator k l M D i)=
    (2*(k:ℤ)-6)*((l:ℤ)-2)*M := by
  let m := l-2
  have hm : (m:ℤ)=(l:ℤ)-2 := by dsimp [m]; omega
  have hv : (∑ v : Fin m,(v.val:ℤ))*2=(m:ℤ)*((m:ℤ)-1) := by
    have h := Finset.sum_range_id_mul_two m
    rw [← Fin.sum_univ_eq_sum_range (fun v=>v)] at h
    have hh := congrArg (fun a : ℕ=>(a:ℤ)) h
    push_cast at hh
    by_cases hz : m=0
    · simp [hz]
    · have he : ((m-1:ℕ):ℤ)=(m:ℤ)-1 := by omega
      rwa [he] at hh
  change (∑ i : StrictShiftIndex 3 m,strictCubicNumerator k l M D i)=_
  change (∑ i : Fin 4 × Fin m,strictCubicNumerator k l M D i)=_
  rw [Fintype.sum_prod_type]
  let A : ℤ := (2*(k:ℤ)-3)*M-(l:ℤ)*D
  let B : ℤ := ((k:ℤ)-1)*M-((l:ℤ)-1)*D
  let V : ℤ := ∑ v : Fin m,(v.val:ℤ)
  have hs (s : Fin 4) : (∑ v : Fin m,strictCubicNumerator k l M D (s,v))=
      (m:ℤ)*A-V*D-(m:ℤ)*(s.val:ℤ)*B := by
    change (∑ v : Fin m,(A-(v.val:ℤ)*D-(s.val:ℤ)*B))=_
    rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.sum_mul]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  simp_rw [hs]
  rw [Fin.sum_univ_four]
  norm_num
  unfold A B V
  have hlm : (l:ℤ)=(m:ℤ)+2 := by omega
  rw [hlm]
  ring_nf at hv ⊢
  linear_combination (-2*(D:ℤ))*hv

/-- All actual caps, including negative numerators rounded to zero,
have total size at least the signed real-weight column budget. -/
theorem strictCubicCap_sum_lower (k l M D : ℕ) (hl : 2≤l) (hM : 0<M) :
    (2*(k:ℤ)-6)*((l:ℤ)-2)≤
      (∑ i : StrictShiftIndex 3 (l-2),(strictCubicCap k l M D i:ℤ)) := by
  have hc (i : StrictShiftIndex 3 (l-2)) :
      strictCubicNumerator k l M D i≤(strictCubicCap k l M D i:ℤ)*M := by
    apply le_of_not_gt
    intro h
    exact (lt_irrefl _) ((strictCubicCap_iff k l M D hM i _).mpr h)
  have hs := Finset.sum_le_sum (fun i (_ : i∈Finset.univ)=>hc i)
  rw [strictCubicNumerator_sum k l M D hl,← Finset.sum_mul] at hs
  exact le_of_mul_le_mul_right hs (by exact_mod_cast hM)

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K] [IsAlgClosed K]

omit [IsAlgClosed K] in
/-- The actual cubic kernel has at least the grid column-count excess. -/
theorem strictCubicSpace_lower (k l M D : ℕ) (hl : 2≤l) (hM : 0<M) :
    (2*(k:ℤ)-6)*((l:ℤ)-2)≤
      (Module.finrank K (strictCubicSpace (K:=K) k l M D 0):ℤ)+(k:ℤ)*l := by
  have hc := strictCubicCap_sum_lower k l M D hl hM
  have hdim := strictAPKernel_dimension_lower (K:=K) k l
    (fun i : StrictShiftIndex 3 (l-2)=>strictCubicCap k l M D i)
  have hdim' : (∑ i : StrictShiftIndex 3 (l-2),(strictCubicCap k l M D i:ℤ))≤
      (Module.finrank K (strictCubicSpace (K:=K) k l M D 0):ℤ)+(k:ℤ)*l := by
    simpa only [strictCubicSpace,Nat.sub_zero,Nat.cast_sum,Nat.cast_add,Nat.cast_mul] using
      (Int.ofNat_le.mpr hdim)
  exact hc.trans hdim'

/-- Conditional long-late exclusion. No Sabatino input occurs.
The only remaining external step for this range is the small-prime
proof of hlarge. -/
theorem strictCubic_longLate_exclusion (k l : ℕ) (F G : InfinityPoleMap K)
    (hk : 25≤k) (hl : 10≤l)
    (hlo : ((k:ℤ)-1)*(F.M:ℤ)<(l:ℤ)*G.M)
    (hhi : ((l:ℤ)-1)*(G.M:ℤ)<(k:ℤ)*F.M)
    (hp : F.poles=G.poles)
    (hj : (exceptional (strictAPLabels k) (strictAPLabels l) F G).card≤1)
    (hinf : ((G.M:ℤ)-G.Q)*F.M=(G.M:ℤ)*((F.M:ℤ)-F.Q))
    (hfin : ∀ a∈F.poles,(pole G a:ℤ)*F.M=(G.M:ℤ)*pole F a)
    (hgen : IntermediateField.adjoin K ({F.map,G.map}:Set (RatFunc K))=⊤)
    (hlarge : 4*(l-3)<F.M) : False := by
  have hu := strictCubicSpace_upper k l F G (by omega) hlo hhi hp hj hinf hfin hgen hlarge
  have hd := strictCubicSpace_lower (K:=K) k l F.M G.M (by omega) F.M_pos
  have hu' : (Module.finrank K (strictCubicSpace (K:=K) k l F.M G.M 0):ℤ)≤12*((l:ℤ)-2) := by
    have he : ((l-2:ℕ):ℤ)=(l:ℤ)-2 := by omega
    rw [← he]
    exact (show (Module.finrank K (strictCubicSpace (K:=K) k l F.M G.M 0):ℤ)≤12*((l-2:ℕ):ℤ) from by exact_mod_cast hu)
  have hpos : (0:ℤ)≤((l:ℤ)-4)*((k:ℤ)-25) := mul_nonneg (by omega) (by omega)
  nlinarith only [hu',hd,hpos,show (10:ℤ)≤l by omega]

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictCubicNumerator_sum
#print axioms Conjectures.Erdos.P931.strictCubicCap_sum_lower
#print axioms Conjectures.Erdos.P931.strictCubicSpace_lower
#print axioms Conjectures.Erdos.P931.strictCubic_longLate_exclusion
