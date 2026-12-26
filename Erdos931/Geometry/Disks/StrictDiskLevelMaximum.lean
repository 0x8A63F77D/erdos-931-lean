module
public import Erdos931.Geometry.Disks.StrictDiskLevelHarmonic

@[expose] public section

namespace Conjectures.Erdos.P931
noncomputable section
variable {K : Type*} [Field K]

/-- The actual finite layered cluster tree is globally connected
through its top vertex. A strict global maximum flat along every
incident radial edge reaches every vertex and hence any low node.
No assumption on real logs or rank-one valuation is involved. -/
theorem strictDisk_level_maximum (O : ValuationSubring K) (A : Finset K)
    (ρ : ℕ→O.ValueGroup) (n : ℕ)
    (hmono : ∀ i<n,ρ i≤ρ (i+1))
    (htop : strictDiskLevel O A (ρ n)={A})
    (v : ℕ→Finset K→O.ValueGroup) (Cv : O.ValueGroup)
    (hlow : ∃ i≤n,∃ B∈strictDiskLevel O A (ρ i),v i B≤Cv)
    (hflat : ∀ i≤n,∀ B∈strictDiskLevel O A (ρ i),Cv<v i B→
      (∀ j≤n,∀ C∈strictDiskLevel O A (ρ j),v j C≤v i B)→
      (i < n →v (i+1) (strictDiskParentAt O A (ρ (i+1)) B)=v i B) ∧
      (0 < i →∀ C∈strictDiskLevelChildren O A B (ρ (i-1)),v (i-1) C=v i B)) :
    ∀ i≤n,∀ B∈strictDiskLevel O A (ρ i),v i B≤Cv := by
  classical
  intro a ha B hB
  let S := (Finset.range (n+1)).biUnion (fun i=>
    (strictDiskLevel O A (ρ i)).image (fun C=>(i,C)))
  have hmem (i : ℕ) (C : Finset K) : (i,C)∈S ↔ i≤n ∧ C∈strictDiskLevel O A (ρ i) := by
    constructor
    · intro h
      obtain ⟨j,hj,h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨D,hD,e⟩ := Finset.mem_image.mp h
      cases e
      exact ⟨by have := Finset.mem_range.mp hj; omega,hD⟩
    · intro h
      exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (by omega),Finset.mem_image.mpr ⟨C,h.2,rfl⟩⟩
  have hs : S.Nonempty := ⟨(a,B),(hmem a B).mpr ⟨ha,hB⟩⟩
  obtain ⟨⟨i,C⟩,hiC,hmax⟩ := Finset.exists_max_image S (fun z=>v z.1 z.2) hs
  have hi := (hmem i C).mp hiC
  have hmax' (j : ℕ) (hj : j≤n) (D : Finset K) (hD : D∈strictDiskLevel O A (ρ j)) :
      v j D≤v i C := hmax (j,D) ((hmem j D).mpr ⟨hj,hD⟩)
  by_contra! hbad
  have hhigh : Cv<v i C := hbad.trans_le (hmax' a ha B hB)
  have hflat' (j : ℕ) (hj : j≤n) (D : Finset K)
      (hD : D∈strictDiskLevel O A (ρ j)) (hval : v j D=v i C) :
      (j < n →v (j+1) (strictDiskParentAt O A (ρ (j+1)) D)=v i C) ∧
      (0 < j →∀ E∈strictDiskLevelChildren O A D (ρ (j-1)),v (j-1) E=v i C) := by
    have h := hflat j hj D hD (hval.symm ▸ hhigh) (by rw [hval]; exact hmax')
    exact ⟨fun hj=> (h.1 hj).trans hval,fun hj E hE=>(h.2 hj E hE).trans hval⟩
  have hup (d : ℕ) : i+d≤n → ∃ D∈strictDiskLevel O A (ρ (i+d)),v (i+d) D=v i C := by
    induction d with
    | zero => intro _; exact ⟨C,by simpa using hi.2,rfl⟩
    | succ d ih =>
      intro hd
      obtain ⟨D,hD,he⟩ := ih (by omega)
      have hj : i+d<n := by omega
      let E := strictDiskParentAt O A (ρ (i+d+1)) D
      have hE : E∈strictDiskLevel O A (ρ (i+d+1)) :=
        (strictDisk_parentAt O A D _ _ (hmono _ hj) hD).1
      have hval : v (i+d+1) E=v i C := (hflat' (i+d) (by omega) D hD he).1 hj
      exact ⟨E,hE,hval⟩
  obtain ⟨top,htop',hvaltop⟩ := hup (n-i) (by omega)
  have he : i+(n-i)=n := by omega
  rw [he,htop] at htop'
  have htopA : top=A := Finset.mem_singleton.mp htop'
  rw [he,htopA] at hvaltop
  have hdown (d : ℕ) : d≤n → ∀ D∈strictDiskLevel O A (ρ (n-d)),v (n-d) D=v i C := by
    induction d with
    | zero =>
      intro _ D hD
      rw [Nat.sub_zero,htop,Finset.mem_singleton] at hD
      simpa [hD] using hvaltop
    | succ d ih =>
      intro hd D hD
      let j := n-(d+1)
      have hj : j<n := by dsimp [j]; omega
      have he : j+1=n-d := by dsimp [j]; omega
      let E := strictDiskParentAt O A (ρ (j+1)) D
      have hEp := strictDisk_parentAt O A D (ρ j) (ρ (j+1)) (hmono j hj) hD
      have hE : E∈strictDiskLevel O A (ρ (j+1)) := hEp.1
      have hEv : v (j+1) E=v i C := by
        rw [he]
        exact ih (by omega) E (by simpa only [he] using hE)
      have hchild : D∈strictDiskLevelChildren O A E (ρ j) :=
        Finset.mem_filter.mpr ⟨hD,hEp.2⟩
      have hh := (hflat' (j+1) (by omega) E hE hEv).2 (by omega)
      exact hh D (by simpa only [Nat.add_sub_cancel_right] using hchild)
  obtain ⟨j,hj,D,hD,hval⟩ := hlow
  have hh : n-(n-j)=j := by omega
  have hEq := hdown (n-j) (by omega) D (by simpa only [hh] using hD)
  rw [hh] at hEq
  exact hhigh.not_ge (hEq ▸ hval)

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictDisk_level_maximum
