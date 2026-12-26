module
public import Erdos931.Geometry.Comparable.ComparableDoublePoleRealWindows

public section
noncomputable section
namespace Conjectures.Erdos.P931
open scoped BigOperators

@[expose] def comparableOuter (k : ℕ) : ℝ := ((k:ℝ)-1)/2
@[expose] def comparableInner (k : ℕ) : ℝ := if k%2=0 then 1/2 else 0
@[expose] def comparableCentered (k : ℕ) : Finset ℝ :=
  (Finset.range k).image (fun i : ℕ => (i:ℝ)-comparableOuter k)

theorem comparableCentered_square_bounds (k : ℕ) (_hk : 3≤k) (u : ℝ)
    (hu : u∈comparableCentered k) :
    comparableInner k^2≤u^2 ∧ u^2≤comparableOuter k^2 := by
  classical
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
  have hi' : i<k := Finset.mem_range.mp hi
  have hic : (i:ℝ)+1≤(k:ℝ) := by exact_mod_cast (show i+1≤k by omega)
  have hin : (0:ℝ) ≤ (i:ℝ) := by positivity
  have hupper : ((i:ℝ)-comparableOuter k)^2≤comparableOuter k^2 := by
    apply sq_le_sq'
    · linarith only [hin]
    · dsimp [comparableOuter]
      linarith only [hic]
  refine ⟨?_,hupper⟩
  by_cases he : k%2=0
  · rw [comparableInner,ite_eq_left he]
    have hcases : 2*i+2≤k ∨ k≤2*i := by omega
    rcases hcases with hl|hr
    · have h := (show (2:ℝ)*(i:ℝ)+2≤(k:ℝ) by exact_mod_cast hl)
      have hneg : (i:ℝ)-comparableOuter k≤ -((1:ℝ)/2) := by dsimp [comparableOuter]; linarith
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (by positivity : 0≤(1:ℝ)/2),abs_of_nonpos (by linarith : (i:ℝ)-comparableOuter k ≤ 0)]
      linarith
    · have h := (show (k:ℝ)≤(2:ℝ)*(i:ℝ) by exact_mod_cast hr)
      have hpos : (1:ℝ)/2≤(i:ℝ)-comparableOuter k := by dsimp [comparableOuter]; linarith
      exact sq_le_sq₀ (by positivity) (by linarith) |>.mpr hpos
  · rw [comparableInner,ite_eq_right he,zero_pow (by decide)]
    positivity

theorem comparableCentered_extrema (k : ℕ) (hk : 3≤k) :
    comparableOuter k∈comparableCentered k ∧ -comparableOuter k∈comparableCentered k ∧
      comparableInner k∈comparableCentered k ∧ -comparableInner k∈comparableCentered k := by
  classical
  have hin (i : ℕ) (hi : i<k) : (i:ℝ)-comparableOuter k∈comparableCentered k :=
    Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  have hout : ((k-1:ℕ):ℝ)-comparableOuter k=comparableOuter k := by
    rw [Nat.cast_sub (show 1≤k by omega),Nat.cast_one]
    dsimp [comparableOuter]
    ring
  refine ⟨hout ▸ hin (k-1) (by omega),by simpa only [Nat.cast_zero,zero_sub] using hin 0 (by omega),?_⟩
  have hm : 0<k/2 := by omega
  by_cases he : k%2=0
  · have h2 : (2:ℝ)*((k/2:ℕ):ℝ)=(k:ℝ) := by exact_mod_cast (show 2*(k/2)=k by omega)
    have hpos : ((k/2:ℕ):ℝ)-comparableOuter k=comparableInner k := by
      simp only [comparableOuter,comparableInner,ite_eq_left he]
      linarith only [h2]
    have hneg : ((k/2-1:ℕ):ℝ)-comparableOuter k= -comparableInner k := by
      rw [Nat.cast_sub (show 1≤k/2 by omega),Nat.cast_one]
      simp only [comparableOuter,comparableInner,ite_eq_left he]
      linarith only [h2]
    exact ⟨hpos ▸ hin (k/2) (by omega),hneg ▸ hin (k/2-1) (by omega)⟩
  · have h2 : (2:ℝ)*((k/2:ℕ):ℝ)+1=(k:ℝ) := by exact_mod_cast (show 2*(k/2)+1=k by omega)
    have hpos : ((k/2:ℕ):ℝ)-comparableOuter k=0 := by
      dsimp [comparableOuter]; linarith only [h2]
    have hz : (0:ℝ)∈comparableCentered k := hpos ▸ hin (k/2) (by omega)
    rw [comparableInner,ite_eq_right he,neg_zero]
    exact ⟨hz,hz⟩

theorem comparableInner_bound (k : ℕ) :
    0≤comparableInner k ∧ comparableInner k^2≤(1:ℝ)/4 := by
  unfold comparableInner
  split
  · norm_num
  · norm_num

theorem comparableOuter_ge_one (k : ℕ) (hk : 3≤k) : 1≤comparableOuter k := by
  have hc : (3:ℝ)≤(k:ℝ) := by exact_mod_cast hk
  dsimp [comparableOuter]
  linarith

/-- The squared-radius gap is strictly positive and strictly increases
with the length. The possible inner half-step cannot cancel even
one step of growth of the outer radius. -/
theorem comparableCentered_gap_pos (k : ℕ) (hk : 3≤k) :
    0<comparableOuter k^2-comparableInner k^2 := by
  have h := comparableOuter_ge_one k hk
  have hs := (sq_le_sq₀ (by norm_num : (0:ℝ)≤1) (by linarith : 0≤comparableOuter k)).mpr h
  nlinarith only [hs,(comparableInner_bound k).2]

theorem comparableCentered_gap_strict (k l : ℕ) (hl : 3≤l) (hkl : l<k) :
    comparableOuter l^2-comparableInner l^2 < comparableOuter k^2-comparableInner k^2 := by
  have h := comparableOuter_ge_one l hl
  have hc : (l:ℝ)+1≤(k:ℝ) := by exact_mod_cast (show l+1≤k by omega)
  have hstep : comparableOuter l+1/2≤comparableOuter k := by dsimp [comparableOuter]; linarith only [hc]
  have hs := (sq_le_sq₀ (by linarith : 0≤comparableOuter l+1/2)
    (by linarith : 0≤comparableOuter k)).mpr hstep
  nlinarith only [hs,h,(comparableInner_bound k).2,sq_nonneg (comparableInner l)]

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.comparableCentered_square_bounds
#print axioms Conjectures.Erdos.P931.comparableCentered_extrema
#print axioms Conjectures.Erdos.P931.comparableCentered_gap_pos
#print axioms Conjectures.Erdos.P931.comparableCentered_gap_strict
