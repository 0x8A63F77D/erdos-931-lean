module
public import Erdos931.Geometry.Projective.ProjectiveTransportSets
public import Erdos931.FourThree.FourThreeFibers
public import Erdos931.Geometry.Disks.StrictDiskProjectiveChart
public import Erdos931.Geometry.Disks.StrictDiskSeparableExclusion

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial ProjectiveTransport FourThree
noncomputable section
variable {K : Type*} [Field K] [DecidableEq K] [IsAlgClosed K]

/-- Coordinate-free separable exclusion for the reduced residue maps.
The distinguished pole is chosen using the actual nondivisibility of
its pole order. All finite/exterior directions are treated uniformly. -/
theorem strictDisk_projective_separable_exclusion (p : ℕ) [Fact p.Prime] [CharP K p]
    (S : Finset K) (f g : RatFunc K)
    (hf : ∀ c:K,f≠RatFunc.C c) (hg : ∀ c:K,g≠RatFunc.C c)
    (hs : 2≤S.card) (hsp : S.card≤p) (hW : wronskian g.num g.denom≠0)
    (hn : ∃ P∈pPoles f,¬(p:ℤ)∣polePart P f)
    (hpoles : pPoles f⊆pPoles g) (hS : ∀ c∈S,c^p=c)
    (hvalues : ∃ B : Point K,∀ P∈pMarks g S,P≠B→
      ∃ c : K,c^p=c ∧ 0<pOrder P (f-RatFunc.C c))
    (hlocal : ∀ P∈pPoles g,(S.card:ℤ)*polePart P g-polePart P g>
      ((p:ℤ)-1)*polePart P f) : False := by
  have hf0 : f≠0 := by simpa only [map_zero] using hf 0
  have hg0 : g≠0 := by simpa only [map_zero] using hg 0
  obtain ⟨base,hb,hn⟩:=hn
  have hb' :=hpoles hb
  let F:=strictDiskInfinityChart f hf0 base hb
  let G:=strictDiskInfinityChart g hg0 base hb'
  have hFp (z : K) (hz : z∈F.poles) : pointChange base (some z)∈pPoles f := by
    rw [←strictDiskChart_poles f hf0 base hb]
    exact Finset.mem_map.mpr ⟨some z,by simp [hz,F],rfl⟩
  have hGp (z : K) (hz : z∈G.poles) : pointChange base (some z)∈pPoles g := by
    rw [←strictDiskChart_poles g hg0 base hb']
    exact Finset.mem_map.mpr ⟨some z,by simp [hz,G],rfl⟩
  have hp : F.poles⊆G.poles := by
    intro z hz
    have h := hpoles (hFp z hz)
    rw [←strictDiskChart_poles g hg0 base hb'] at h
    obtain ⟨a,ha,he⟩:=Finset.mem_map.mp h
    have he' : a=some z:= (pointChange base).injective he
    simpa [he',G] using ha
  have hvalue : ∃ b:K,∀ z∈G.marks S,z≠b→
      ((localRatAlg z F.map).coeff 0)^p=(localRatAlg z F.map).coeff 0 := by
    obtain ⟨B,hB⟩:=hvalues
    let b:=((pointChange base).symm B).getD 0
    refine ⟨b,?_⟩
    intro z hz hzb
    have hzmark : pointChange base (some z)∈pMarks g S := by
      rw [←strictDiskChart_marks g hg base hb' S]
      exact Finset.mem_map.mpr ⟨some z,by simpa [G] using hz,rfl⟩
    have hnot : pointChange base (some z)≠B := by
      intro he
      have hh : (pointChange base).symm B=some z := by rw [←he,Equiv.symm_apply_apply]
      exact hzb (by simp [b,hh])
    obtain ⟨c,hc,hcf⟩:=hB _ hzmark hnot
    have hm : 0<rootMultiplicity z (F.fiberPoly c) := by
      rw [strictDiskChart_fiberPart f hf base hb z c]
      omega
    have heval := (rootMultiplicity_pos (F.fiberPoly_ne_zero c)).mp hm
    have hzF : z∉F.poles := by
      intro hzF
      exact (Finset.disjoint_left.mp (G.marks_disjoint_poles S)) hz (hp hzF)
    have hzFmark : z∈F.marks {c} := by
      apply Finset.mem_biUnion.mpr
      exact ⟨c,by simp,Multiset.mem_toFinset.mpr ((mem_roots (F.fiberPoly_ne_zero c)).mpr heval)⟩
    have hv := (markValue F {c} z hzF).mp hzFmark
    rw [Finset.mem_singleton] at hv
    rwa [hv]
  have hfn := F.degree_lt
  change F.Q<F.M at hfn
  have hgn := G.degree_lt
  change G.Q<G.M at hgn
  refine strictDisk_separable_exclusion p S F G hs hsp
    ((strictDiskChart_separable p g hg0 base hb').mpr hW) ?_ hp hS hvalue ?_ ?_
  · intro hh
    apply hn
    rw [←strictDiskChart_polePart_infty f hf0 base hb]
    change (p:ℤ) ∣ ((F.M:ℤ)-F.Q)
    rw [←Int.ofNat_sub hfn.le]
    exact_mod_cast hh
  · intro z hz
    have h := hlocal _ (hGp z hz)
    change (S.card:ℤ)*(rootMultiplicity z G.map.denom:ℤ)-(rootMultiplicity z G.map.denom:ℤ)>
      ((p:ℤ)-1)*(rootMultiplicity z F.map.denom:ℤ)
    dsimp only [F,G]
    rw [strictDiskChart_polePart g hg0 base hb',strictDiskChart_polePart f hf0 base hb]
    exact h
  · have h:=hlocal base hb'
    dsimp only [F,G]
    rwa [strictDiskChart_polePart_infty g hg0 base hb',strictDiskChart_polePart_infty f hf0 base hb]

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_projective_separable_exclusion
