module
public import Erdos931.Geometry.Disks.StrictDiskWeightedDifferential

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial GeneralFirstOrder
open scoped LaurentSeries BigOperators
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K] [DecidableEq K]

omit [IsAlgClosed K] in
/-- The fixed prime-field condition on actual marked map values and
labels implies the same fixed condition on the actual differential
residue, including wild multiplicities. -/
theorem strictDisk_weighted_residue_fixed (p : ℕ) [Fact p.Prime] [CharP K p]
    (S : Finset K) (F G : InfinityPoleMap K) (a : ℕ) (z c : K)
    (hc : c∈S) (hz : z∈G.fiberSet c) (hf : z∉F.poles)
    (hS : ∀ j∈S,j^p=j)
    (hv : ((localRatAlg z F.map).coeff 0)^p=(localRatAlg z F.map).coeff 0) :
    ((localRatAlg z (strictDiskWeightedLog S F G a)).coeff (-1))^p=
      (localRatAlg z (strictDiskWeightedLog S F G a)).coeff (-1) := by
  have he := (strictDisk_weighted_residue S F G a z c hc hz hf).2
  rw [he]
  let φ := frobenius K p
  change φ (((localRatAlg z F.map).coeff 0)^a *
      ((rootMultiplicity z (G.fiberPoly c):K)/∏ j∈S.erase c,(c-j)))=_
  rw [map_mul,map_pow,map_div₀,map_natCast,map_prod]
  change ((localRatAlg z F.map).coeff 0 ^ p)^a*
    ((rootMultiplicity z (G.fiberPoly c):K)/∏ j∈S.erase c,φ (c-j))=_
  rw [hv]
  congr 2
  apply Finset.prod_congr rfl
  intro j hj
  rw [map_sub]
  change c^p-j^p=_
  rw [hS c hc,hS j (Finset.mem_erase.mp hj).2]

/-- The actual separable reduction branch of the small-prime criterion
is impossible.  The geometric inputs are exactly common-pole
inclusion, strict relative pole orders, the prime-field marked values
(up to one direction), and a pole order of F prime to p.  The
characteristic-p argument uses the true wild derivative leading index,
not the pole degree in its place. -/
theorem strictDisk_separable_exclusion (p : ℕ) [Fact p.Prime] [CharP K p]
    (S : Finset K) (F G : InfinityPoleMap K)
    (hs : 2≤S.card) (hsp : S.card≤p)
    (hW : G.W≠0)
    (hn : ¬p∣(F.M-F.Q))
    (hpoles : F.poles⊆G.poles)
    (hS : ∀ j∈S,j^p=j)
    (hvalues : ∃ b : K,∀ z∈G.marks S,z≠b→
      ((localRatAlg z F.map).coeff 0)^p=(localRatAlg z F.map).coeff 0)
    (hlocal : ∀ z∈G.poles,(S.card:ℤ)*pole G z-(pole G z:ℤ)>
      ((p:ℤ)-1)*pole F z)
    (hinf : (S.card:ℤ)*((G.M:ℤ)-G.Q)-((G.M:ℤ)-G.Q)>
      ((p:ℤ)-1)*((F.M:ℤ)-F.Q)) : False := by
  let n := F.M-F.Q
  let d := G.M-G.Q
  let e := strictDiskPoleLeadIndex (infRatAlg G.map)
  have hF := F.degree_lt
  have hG := G.degree_lt
  change F.Q<F.M at hF
  change G.Q<G.M at hG
  have hnEq : (n:ℤ)=(F.M:ℤ)-F.Q := by dsimp [n]; exact Int.ofNat_sub hF.le
  have hdEq : (d:ℤ)=(G.M:ℤ)-G.Q := by dsimp [d]; exact Int.ofNat_sub hG.le
  have hnPos : 0<n := by omega
  have hdPos : 0<d := by omega
  have hwild := strictDisk_actual_wildLeading G hW
  change e≤(G.M:ℤ)-G.Q ∧ (e:K)≠0 ∧
    ((((G.M:ℤ)-G.Q):K)≠0→e=(G.M:ℤ)-G.Q) at hwild
  have hle : e≤(d:ℤ) := by rw [hdEq]; exact hwild.1
  have htame : (d:K)≠0→e=(d:ℤ) := by
    intro hh
    rw [hdEq]
    apply hwild.2.2
    have hc := congrArg (fun z:ℤ=>(z:K)) hdEq
    simp only [Int.cast_sub,Int.cast_natCast] at hc
    simp only [Int.cast_natCast]
    rwa [←hc]
  obtain ⟨a,ha,ha',hmod⟩ := strictDisk_choose_exponent (K:=K) p n d S.card e hn hs hsp hwild.2.1 htame
  let idx : ℤ := (S.card:ℤ)*d-e-(a:ℤ)*n
  have hpa : (a:ℤ)≤(p:ℤ)-1 := by omega
  have hmul := mul_le_mul_of_nonneg_right hpa (show (0:ℤ)≤n by omega)
  have hpos : 0 < idx := by
    rw [←hnEq,←hdEq] at hinf
    change 0 < (S.card:ℤ)*d-e-(a:ℤ)*n
    linarith only [hinf,hmul,hle]
  have hmod' : (p:ℤ)∣idx := hmod
  let m := idx.toNat
  have hm : (m:ℤ)=idx := Int.toNat_of_nonneg hpos.le
  have hmpos : 0<m := by omega
  let B := G.marks S
  let w := strictDiskWeightedLog S F G a
  have hw : w≠0 := strictDisk_omega_ne_zero S F G a hW
  have horder : (infRatAlg w).order=(m:ℤ)+1 := by
    change (infRatAlg (strictDiskWeightedLog S F G a)).order=_
    rw [strictDisk_weighted_infinity_order S F G a hW,←hnEq,←hdEq,hm]
  have hout (z : K) (hz : z∉B) : jetOrder 0 (localRatAlg z w) := by
    change jetOrder 0 (localRatAlg z (strictDiskWeightedLog S F G a))
    by_cases hpole : z∈G.poles
    · apply strictDisk_weighted_local_pole S F G a z hpole
      have hmul := mul_le_mul_of_nonneg_right hpa (show (0:ℤ)≤pole F z by omega)
      exact hmul.trans_lt (hlocal z hpole)
    · exact strictDisk_weighted_regular S F G a z (fun h=>hpole (hpoles h)) hpole hz
  have hloc (z : K) : jetOrder (-1) (localRatAlg z w) := by
    by_cases hz : z∈B
    · obtain ⟨c,hc,hzc⟩ := Finset.mem_biUnion.mp hz
      have hf : z∉F.poles := fun h=>(Finset.disjoint_left.mp (G.marks_disjoint_poles S)) hz (hpoles h)
      exact (strictDisk_weighted_residue S F G a z c hc hzc hf).1
    · exact fun j hj=>hout z hz j (by omega)
  obtain ⟨b,hb⟩ := hvalues
  have hr : ∃ b : K,∀ z∈B,z≠b→((localRatAlg z w).coeff (-1))^p=
      (localRatAlg z w).coeff (-1) := by
    refine ⟨b,?_⟩
    intro z hz hz'
    obtain ⟨c,hc,hzc⟩ := Finset.mem_biUnion.mp hz
    have hf : z∉F.poles := fun h=>(Finset.disjoint_left.mp (G.marks_disjoint_poles S)) hz (hpoles h)
    exact strictDisk_weighted_residue_fixed p S F G a z c hc hzc hf hS (hb z hz hz')
  have hnot := strictDisk_rational_residue_index p w B hw hloc hout hr m hmpos horder
  apply hnot
  exact_mod_cast ((show (p:ℤ)∣(m:ℤ) by rw [hm]; exact hmod'))

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_weighted_residue_fixed
#print axioms Conjectures.Erdos.P931.strictDisk_separable_exclusion
