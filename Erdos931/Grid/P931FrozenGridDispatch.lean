module
public import Erdos931.Grid.P931FrozenGridWitness
public import Erdos931.Geometry.Strict.P931StrictFirstOrderWitness
public import Erdos931.Grid.FrozenGridCoverage

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Polynomial Finset Conjectures.Erdos.P931
open Conjectures.Erdos.P931.GeneralFirstOrder

/-- All 250 nonspecial length pairs and their 292 frozen intervals and
noninteger singleton seams are covered by the verified arithmetic
partition. Only the one witness for the realized cell is used. -/
theorem strictInterior_frozenGrid_exclusion (F G : InfinityPoleMap ℂ)
    (k l : ℕ) (hl : 3≤l) (hlk : l≤k) (hk24 : k≤24)
    (hspecial : l≠3 ∨ 6≤k)
    (hgeom : StrictInteriorGeometry F G k l)
    (hnint : ((G.M:ℚ)/(F.M:ℚ)).den≠1)
    (hcert : ∀ c∈frozenGridCells k l,FrozenGridWitness c) : False := by
  let z : ℚ := (G.M:ℚ)/(F.M:ℚ)
  have hM : 0 < (F.M:ℚ) := by exact_mod_cast F.M_pos
  have hL : 0 < (l:ℚ) := by exact_mod_cast (show 0<l by omega)
  have hL1 : 0 < (l:ℚ)-1 := by
    have ht : (3:ℚ)≤l := by exact_mod_cast hl
    linarith
  have h1 : 1<z := by
    dsimp [z]
    rw [lt_div_iff₀ hM,one_mul]
    exact_mod_cast hgeom.strictDegree
  have hlow : ((k:ℚ)-1)/(l:ℚ)<z := by
    dsimp [z]
    apply (div_lt_div_iff₀ hL hM).2
    have h : (((k-1:ℕ):ℚ)*(F.M:ℚ))<(l:ℚ)*(G.M:ℚ) := by exact_mod_cast hgeom.lowerWindow
    rw [Nat.cast_sub (show 1≤k by omega),Nat.cast_one] at h
    simpa [mul_comm] using h
  have hhi : z<(k:ℚ)/((l:ℚ)-1) := by
    dsimp [z]
    apply (div_lt_div_iff₀ hM hL1).2
    have h : (((l-1:ℕ):ℚ)*(G.M:ℚ))<(k:ℚ)*(F.M:ℚ) := by exact_mod_cast hgeom.upperWindow
    rw [Nat.cast_sub (show 1≤l by omega),Nat.cast_one] at h
    simpa [mul_comm] using h
  have hk4 : 4≤k := by omega
  obtain ⟨c,hmem,hck,hcl,hz⟩ := frozenGridCoverage k l hk4 hk24 hl hlk hspecial
    z (max_lt h1 hlow) hhi hnint
  obtain ⟨N,cols,top,hw,ht⟩ := hcert c hmem
  rw [hck,hcl] at hw ht
  exact strictInterior_firstOrder_of_witness F G k l c.A c.B c.left c.right
    (by omega) hl hgeom cols top hw ht hz

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.strictInterior_frozenGrid_exclusion
