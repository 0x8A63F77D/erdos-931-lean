module
public import Erdos931.Geometry.Disks.P931StrictDiskAnchorAdapter
public import Erdos931.Geometry.Disks.StrictDiskActualCharge

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931
open Conjectures.Erdos.P931.GeneralFirstOrder

/-- Genuine normalized maps supply all global disk geometry, given
only the local marked-fiber rejection at a late unit boundary. -/
theorem strictInterior_disk_global_data
    (F G : InfinityPoleMap ℂ) (k l p : ℕ) (O : ValuationSubring ℂ)
    [CharP (IsLocalRing.ResidueField O) p] (hp : p.Prime)
    (hgeom : StrictInteriorGeometry F G k l)
    (H : StrictDiskLateBoundaryReject O F.map.num F.map.denom G.map.num G.map.denom) :
    let A := strictDiskOriginalAnchors O F G (strictDiskCenteredLabels O k) (strictDiskCenteredLabels O l)
    ∃ ρ : ℕ→O.ValueGroup,∃ n : ℕ,
      StrictDiskGlobalData O A ρ n F.map.num F.map.denom G.map.num G.map.denom F.M G.M := by
  let S := strictDiskCenteredLabels O k
  let T := strictDiskCenteredLabels O l
  let A := strictDiskOriginalAnchors O F G S T
  obtain ⟨hP,hQ,hU,hV,_,_⟩ := strictDisk_originalAnchors_contains O F G S T
  have hA := strictDisk_originalAnchors_nonempty O F G S T
  obtain ⟨hb,hb1⟩ := disk_mixedChar_positive_small O p hp
  exact strictDisk_actual_global_data O A hA (O.valuation (p:ℂ)) hb hb1
    F.map.num F.map.denom G.map.num G.map.denom (strictDisk_map_num_nonzero F) F.map.denom_ne_zero
    (strictDisk_map_num_nonzero G) G.map.denom_ne_zero F.map.isCoprime_num_denom G.map.isCoprime_num_denom
    (hgeom.disk_commonPole F G k l) hP hQ hU hV F.M G.M F.degree_lt G.degree_lt
    (hgeom.disk_finiteSlope_prop F G k l) (hgeom.disk_infinitySlope_prop F G k l) H

/-- Actual scalar prime inequality once the local selected-boundary
charge has been proved. The exceptional count, degree sums and grid
are no longer independent hypotheses. -/
theorem strictInterior_disk_charge
    (F G : InfinityPoleMap ℂ) (k l p : ℕ) (O : ValuationSubring ℂ)
    [CharP (IsLocalRing.ResidueField O) p] (hp : p.Prime)
    (hgeom : StrictInteriorGeometry F G k l)
    (H : StrictDiskLateBoundaryReject O F.map.num F.map.denom G.map.num G.map.denom)
    (hlocal : let S := strictDiskCenteredLabels O k
      let T := strictDiskCenteredLabels O l
      let A := strictDiskOriginalAnchors O F G S T
      ∀ (ρ : ℕ→O.ValueGroup) (n : ℕ),
        StrictDiskGlobalData O A ρ n F.map.num F.map.denom G.map.num G.map.denom F.M G.M →
        ∀ v∈strictDiskSelected O A ρ n p F.map.num F.map.denom,
          StrictDiskLocalChargeWitness O A ρ p F G (strictDiskLabelSet O S) (strictDiskLabelSet O T) v) :
    (p*(p-1)-k)*(F.M%p)≤G.M := by
  let S := strictDiskCenteredLabels O k
  let T := strictDiskCenteredLabels O l
  let A := strictDiskOriginalAnchors O F G S T
  obtain ⟨ρ,n,hG⟩ := strictInterior_disk_global_data F G k l p O hp hgeom H
  obtain ⟨_,hQ,_,_,_,_⟩ := strictDisk_originalAnchors_contains O F G S T
  have hb : F.b=G.b := by simp [InfinityPoleMap.b,hgeom.samePoles]
  have hcard := hgeom.disk_exclusive_card F G k l O
  have hx : ((G.marks (strictDiskLabelSet O T)) \ (F.marks (strictDiskLabelSet O S))).card+G.b≤2 := by
    have hle := Finset.card_le_card (Finset.subset_union_right :
      (G.marks (strictDiskLabelSet O T) \ F.marks (strictDiskLabelSet O S))⊆
      (F.marks (strictDiskLabelSet O S) \ G.marks (strictDiskLabelSet O T)) ∪
      (G.marks (strictDiskLabelSet O T) \ F.marks (strictDiskLabelSet O S)))
    change ((F.marks (strictDiskLabelSet O S) \ G.marks (strictDiskLabelSet O T)) ∪
      (G.marks (strictDiskLabelSet O T) \ F.marks (strictDiskLabelSet O S))).card+F.b≤2 at hcard
    omega
  have he := strictDisk_actual_charge O A ρ n p F G (strictDiskLabelSet O S)
    (strictDiskLabelSet O T) hG hQ (hlocal ρ n hG) hx
  rw [strictDisk_label_card,strictDisk_centeredLabels_card] at he
  exact he

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.strictInterior_disk_global_data
#print axioms P931.UpstreamCurve.strictInterior_disk_charge
