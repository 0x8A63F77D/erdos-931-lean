module
public import Erdos931.Geometry.Disks.StrictDiskActualCharge
public import Erdos931.Geometry.Disks.StrictDiskSelectedCommon
public import Erdos931.Geometry.Disks.StrictDiskSelectedPoleCompare
public import Erdos931.Geometry.Disks.StrictDiskSelectedInseparable
public import Erdos931.Geometry.Disks.StrictDiskSelectedDirections

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial ProjectiveTransport
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
attribute [local instance] Classical.decEq

/-- Genuine local selected-boundary charge from original maps and
actual global disk data. The common unit reduction is constructed,
every projective pole comparison is derived from global comparison,
the late reduction is forced inseparable, and the selected
direction witness then follows from its actual fibers. -/
theorem strictDisk_selected_witness_actual
    (O : ValuationSubring K) (p k l cp : ℕ)
    [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p]
    (hp : 3≤p) (hpk : p<k) (hl : 3≤l)
    (F G : InfinityPoleMap K) (E : Finset K) (hEp : F.poles⊆E)
    (hpoles : F.poles=G.poles) (hEcard : E.card+1≤2)
    (hshared : ∀ a∉E,a∈F.marks (strictDiskLabelSet O (strictDiskCenteredLabels O k)) ↔
      a∈G.marks (strictDiskLabelSet O (strictDiskCenteredLabels O l)))
    (hclasses : strictThreeSmallClasses k p cp) (hcp : cp<l)
    (hmargin : (min l p-1)*G.M>(p-1)*F.M)
    (A : Finset K)
    (hP : ∀ a∈F.map.num.roots,a∈A) (hQ : ∀ a∈F.map.denom.roots,a∈A)
    (hU : ∀ a∈G.map.num.roots,a∈A) (hV : ∀ a∈G.map.denom.roots,a∈A)
    (hFP : ∀ j∈strictDiskCenteredLabels O k,∀ a∈(F.fiberPoly (j:K)).roots,a∈A)
    (hGP : ∀ j∈strictDiskCenteredLabels O l,∀ a∈(G.fiberPoly (j:K)).roots,a∈A)
    (ρ : ℕ→O.ValueGroup) (n : ℕ)
    (H : StrictDiskGlobalData O A ρ n F.map.num F.map.denom G.map.num G.map.denom F.M G.M)
    (v : ℕ×Finset K) (hv : v∈strictDiskSelected O A ρ n p F.map.num F.map.denom) :
    StrictDiskLocalChargeWitness O A ρ p F G
      (strictDiskLabelSet O (strictDiskCenteredLabels O k))
      (strictDiskLabelSet O (strictDiskCenteredLabels O l)) v := by
  classical
  let R := IsLocalRing.ResidueField O
  let _ : IsAlgClosed R := strictDisk_residue_algClosed O
  rcases v with ⟨i,C⟩
  obtain ⟨hi,hC,hFunit,hpos,hprime⟩:=
    strictDisk_selected_facts O A ρ n p F.map.num F.map.denom i C hv
  have hPn : F.map.num≠0 := by
    intro hz
    have hh := F.degree_lt
    rw [hz,natDegree_zero] at hh
    omega
  have hUn : G.map.num≠0 := by
    intro hz
    have hh := G.degree_lt
    rw [hz,natDegree_zero] at hh
    omega
  have hReject := strictDisk_earlyBoundaryReject_actual O p k l cp hp F G E hEp hEcard hshared hclasses hcp
  obtain ⟨x,hx,τ,hτ,hτv,cF,cG,hcF,hcG,F₀,F₁,G₀,G₁,hF₀,hF₁,hG₀,hG₁,hFr₀,hFr₁,hGr₀,hGr₁,f,g,hf,hg,hfd,hgd⟩:=
    strictDisk_selected_common O A C ρ n p i F.map.num F.map.denom G.map.num G.map.denom
      F.M G.M G.M_pos H hPn F.map.denom_ne_zero hUn G.map.denom_ne_zero hP hQ hU hV hv hReject
  have hdf : 0<max f.num.natDegree f.denom.natDegree := hfd.symm ▸ hpos
  have hprime' : ¬p∣max f.num.natDegree f.denom.natDegree := hfd.symm ▸ hprime
  have hGlo := hReject x τ cF hτ hcF F₀ F₁ hF₀ hF₁ hFr₀ hFr₁ f hf hdf hprime'
  have hGlo' : strictDiskLevelValue O (ρ (i+1)) C G.map.num G.map.denom≤1 := by
    rw [strictDisk_levelValue_center O A C _ hC x hx G.map.num G.map.denom,←hτv]
    exact hGlo
  have hGunit := strictDisk_selected_late_unit O A C ρ n p i F.map.num F.map.denom G.map.num G.map.denom
    F.M G.M G.M_pos H hP hQ hv hGlo'
  have hpc := strictDisk_selected_poles_compare O A C ρ n i F.map.num F.map.denom G.map.num G.map.denom
    F.M G.M G.M_pos H (by omega) hC hFunit hGunit hP hQ hU hV
    x τ cF cG hτ hτv hx hcF hcG F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ hFr₀ hFr₁ hGr₀ hGr₁ f g hf hg
  have hf0 : f≠0 := by rw [hf];exact div_ne_zero (RatFunc.algebraMap_ne_zero hFr₀) (RatFunc.algebraMap_ne_zero hFr₁)
  have hg0 : g≠0 := by rw [hg];exact div_ne_zero (RatFunc.algebraMap_ne_zero hGr₀) (RatFunc.algebraMap_ne_zero hGr₁)
  have hprimeZ : ¬(p:ℤ)∣pDegree f := by
    rw [show pDegree f=(max f.num.natDegree f.denom.natDegree:ℕ) from by simp [pDegree]]
    exact_mod_cast hprime'
  obtain ⟨Z,hZ,_⟩:=strictDisk_primeDegree_pole p f hf0 hprimeZ
  have hZg := (hpc Z hZ).1
  have hZpos : 0<polePart Z g := by
    have hh := (mem_pPoles g hg0 Z).mp hZg
    unfold polePart
    omega
  have hdgZ : 0<pDegree g := by
    rw [pDegree_eq_sum g hg0]
    exact hZpos.trans_le (Finset.single_le_sum (f:=fun P=>polePart P g)
      (fun _ _=>le_max_left _ _) hZg)
  have hdg : 0<max g.num.natDegree g.denom.natDegree := by
    rw [show pDegree g=(max g.num.natDegree g.denom.natDegree:ℕ) from by simp [pDegree]] at hdgZ
    exact_mod_cast hdgZ
  have hpcAll (Z : Point R) : (G.M:ℤ)*polePart Z f≤(F.M:ℤ)*polePart Z g := by
    by_cases hZ : Z∈pPoles f
    · exact (hpc Z hZ).2
    · have hneg : 0≤pOrder Z f := by
        by_contra! hh
        exact hZ ((mem_pPoles f hf0 Z).mpr hh)
      unfold polePart
      rw [max_eq_left (by omega : -pOrder Z f≤0),mul_zero]
      exact mul_nonneg (by positivity) (le_max_left _ _)
  have hEg : G.poles⊆E := by rwa [←hpoles]
  obtain ⟨hwf,hwg⟩:=strictDisk_selected_inseparable O p hp F G k l hl E hEg hpoles
    (by omega) hshared x τ cF cG hτ hcF hcG F₀ F₁ G₀ G₁ hF₀ hF₁ hG₀ hG₁ f g hf hg
    hdf hdg hprime' hFr₁ hGr₀ hGr₁ hmargin hpcAll
  have hS : ((strictDiskCenteredLabels O k).image (IsLocalRing.residue O)).card=p := by
    change (strictDiskResidualLabels O k).card=p
    rw [strictDisk_residualLabels_card O p hp k,min_eq_right hpk.le]
  exact strictDisk_selected_directions_actual O p hp A C F G
    (strictDiskCenteredLabels O k) (strictDiskCenteredLabels O l) E hEp hEg hEcard hshared
    hFP hQ hGP hV hS x τ cF cG hτ hcF hcG (ρ i)
    (by rw [hτv];exact H.grid.strict i (by omega))
    (by rwa [hτv]) hx (by rw [hτv];exact H.grid.gap i (by omega))
    F₀ F₁ G₀ G₁ hF₀ hF₁ hFr₀ hFr₁ hG₀ hG₁ hGr₁ f g hf hg
    (strictDiskVertexDegree O A ρ F.map.num F.map.denom (i,C)) hfd.symm hpos hdg hwf hwg

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_selected_witness_actual
