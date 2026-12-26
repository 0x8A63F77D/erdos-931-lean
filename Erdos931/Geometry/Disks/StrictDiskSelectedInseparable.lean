module
public import Erdos931.Geometry.Disks.StrictDiskLocalValueException
public import Erdos931.Geometry.Disks.StrictDiskProjectivePrimeDegree
public import Erdos931.Geometry.Disks.StrictDiskProjectiveSeparable

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial ProjectiveTransport
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K]
attribute [local instance] Classical.decEq

/-- At a common genuine unit boundary, with prime-to-p early
reduced degree, the normalized projective pole ratio and original
shared marks force the late reduction inseparable. This packages
the actual weighted differential contradiction with the local
prime-field exception lemma. -/
theorem strictDisk_selected_inseparable (O : ValuationSubring K) (p : ℕ)
    [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p] (hp : 3≤p)
    (F G : InfinityPoleMap K) (k l : ℕ) (hl : 3≤l)
    (E : Finset K) (hE : G.poles⊆E) (hpoles : F.poles=G.poles) (hEcard : E.card≤1)
    (hshared : ∀ a∉E,a∈F.marks (strictDiskLabelSet O (strictDiskCenteredLabels O k)) ↔
      a∈G.marks (strictDiskLabelSet O (strictDiskCenteredLabels O l)))
    (x τ cF cG : K) (hτ : τ≠0) (hcF : cF≠0) (hcG : cG≠0)
    (UF VF UG VG : O[X])
    (hUF : UF.map O.subtype=Polynomial.C cF*(F.map.num.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hVF : VF.map O.subtype=Polynomial.C cF*(F.map.denom.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hUG : UG.map O.subtype=Polynomial.C cG*(G.map.num.comp (Polynomial.C τ*X+Polynomial.C x)))
    (hVG : VG.map O.subtype=Polynomial.C cG*(G.map.denom.comp (Polynomial.C τ*X+Polynomial.C x)))
    (f g : RatFunc (IsLocalRing.ResidueField O))
    (hf : f=algebraMap _ _ (UF.map (IsLocalRing.residue O)) / algebraMap _ _ (VF.map (IsLocalRing.residue O)))
    (hg : g=algebraMap _ _ (UG.map (IsLocalRing.residue O)) / algebraMap _ _ (VG.map (IsLocalRing.residue O)))
    (hdf : 0<max f.num.natDegree f.denom.natDegree)
    (hdg : 0<max g.num.natDegree g.denom.natDegree)
    (hprime : ¬p∣max f.num.natDegree f.denom.natDegree)
    (hVFr : VF.map (IsLocalRing.residue O)≠0) (hUGr : UG.map (IsLocalRing.residue O)≠0)
    (hVGr : VG.map (IsLocalRing.residue O)≠0)
    (hmargin : (min l p-1)*G.M>(p-1)*F.M)
    (hpc : ∀ P : Point (IsLocalRing.ResidueField O),
      (G.M:ℤ)*polePart P f≤(F.M:ℤ)*polePart P g) :
    wronskian f.num f.denom≠0 ∧ wronskian g.num g.denom=0 := by
  let R := IsLocalRing.ResidueField O
  let _ : DecidableEq R := Classical.decEq R
  let _ : IsAlgClosed R := strictDisk_residue_algClosed O
  have hfn := strictDisk_nonconstant_of_pos_degree f hdf
  have hgn := strictDisk_nonconstant_of_pos_degree g hdg
  have hf0 : f≠0 := by simpa using hfn 0
  have hg0 : g≠0 := by simpa using hgn 0
  have hprimeZ : ¬(p:ℤ)∣pDegree f := by
    rw [show pDegree f=(max f.num.natDegree f.denom.natDegree:ℕ) from by simp [pDegree]]
    exact_mod_cast hprime
  have hsepf := strictDisk_primeDegree_separable p f hf0 hprimeZ
  refine ⟨hsepf,?_⟩
  by_contra hwg
  have hpole : pPoles f⊆pPoles g := by
    intro P hP
    have hneg := (mem_pPoles f hf0 P).mp hP
    have hpos : 0<polePart P f := by
      unfold polePart
      omega
    have hm := hpc P
    have hD : (0:ℤ)<G.M := by exact_mod_cast G.M_pos
    have hM : (0:ℤ)<F.M := by exact_mod_cast F.M_pos
    have hprod := (mul_pos hD hpos).trans_le hm
    have hpg : 0<polePart P g := pos_of_mul_pos_right hprod hM.le
    apply (mem_pPoles g hg0 P).mpr
    unfold polePart at hpg
    omega
  let S := strictDiskResidualLabels O l
  have hSc : S.card=min l p := strictDisk_residualLabels_card O p hp l
  have hS : ∀ c∈S,c^p=c := strictDisk_residualLabel_fixed O p l
  have hvalues := strictDisk_local_primefield_values O p F G k l E hE hpoles hEcard hshared
    x τ cF cG hτ hcF hcG UF VF UG VG hUF hVF hUG hVG f g hf hg hdf hdg hVFr hUGr hVGr
  have hMarginZ : ((S.card:ℤ)-1)*(G.M:ℤ)>((p:ℤ)-1)*(F.M:ℤ) := by
    rw [hSc]
    have hmin : 1≤min l p := by omega
    have hpc : 1≤p := by omega
    have h₁ : ((min l p-1:ℕ):ℤ)=((min l p:ℕ):ℤ)-1 := Int.ofNat_sub hmin
    have h₂ : ((p-1:ℕ):ℤ)=(p:ℤ)-1 := Int.ofNat_sub hpc
    rw [←h₁,←h₂]
    exact_mod_cast hmargin
  have hlocal : ∀ P∈pPoles g,(S.card:ℤ)*polePart P g-polePart P g>
        ((p:ℤ)-1)*polePart P f := by
    intro P hP
    have hneg := (mem_pPoles g hg0 P).mp hP
    have hpos : 0<polePart P g := by unfold polePart;omega
    have hD : (0:ℤ)<G.M := by exact_mod_cast G.M_pos
    have hmul := mul_lt_mul_of_pos_right hMarginZ hpos
    have hmul' := mul_le_mul_of_nonneg_left (hpc P) (show (0:ℤ)≤(p:ℤ)-1 by omega)
    have hh : 0<(G.M:ℤ)*((S.card:ℤ)*polePart P g-polePart P g-
        ((p:ℤ)-1)*polePart P f) := by nlinarith only [hmul,hmul']
    have hh' := pos_of_mul_pos_right hh hD.le
    linarith
  exact strictDisk_projective_separable_exclusion p S f g hfn hgn
    (by rw [hSc];omega) (by rw [hSc];omega) hwg
    (strictDisk_primeDegree_pole p f hf0 hprimeZ) hpole hS hvalues hlocal

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_selected_inseparable
