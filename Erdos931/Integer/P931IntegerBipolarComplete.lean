module
public import Erdos931.Integer.P931IntegerBipolarReal
public import Erdos931.Grid.IntegerBipolarGridObstruction

@[expose] public section

noncomputable section
namespace P931.UpstreamCurve
open Polynomial Conjectures.Erdos.P931
open scoped BigOperators

theorem integerBipolar_realGrid_AP (k : ℕ) :
    integerBipolar_realGrid k=(Finset.range k).image (fun i:ℕ=>2*(i:ℝ)-((k:ℝ)-1)) := by
  unfold integerBipolar_realGrid comparableCentered comparableOuter
  rw [Finset.image_image]
  apply Finset.image_congr
  intro i hi
  dsimp [Function.comp_def]
  ring

/-- The actual step-two centered grid has no missing points. -/
theorem integerBipolar_realGrid_adjacent (k : ℕ) (x : ℝ) (hx : x∈integerBipolar_realGrid k)
    (y : ℝ) (hy : y∈integerBipolar_realGrid k) (hlt : x<y)
    (hadj : ∀ z∈integerBipolar_realGrid k,¬(x<z ∧ z<y)) : y=x+2 := by
  rw [integerBipolar_realGrid_AP] at hx hy
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hy
  have hij : i<j := by
    have hh : (i:ℝ)<(j:ℝ) := by linarith
    exact_mod_cast hh
  by_cases he : j=i+1
  · rw [he,Nat.cast_add,Nat.cast_one]
    ring
  · have hj' := Finset.mem_range.mp hj
    let z := 2*((i+1:ℕ):ℝ)-((k:ℝ)-1)
    have hz : z∈integerBipolar_realGrid k := by
      rw [integerBipolar_realGrid_AP]
      exact Finset.mem_image.mpr ⟨i+1,Finset.mem_range.mpr (by omega),rfl⟩
    have hcs : ((i+1:ℕ):ℝ)<(j:ℝ) := by exact_mod_cast (show i+1<j by omega)
    exact False.elim (hadj z hz ⟨by dsimp [z]; rw [Nat.cast_add,Nat.cast_one]; linarith,by dsimp [z]; linarith⟩)

theorem integerBipolar_realSquares_card (l : ℕ) (hl : 3≤l) :
    2≤(integerBipolar_realSquares l).card := by
  let s := 2*comparableOuter l
  let t := 2*comparableInner l
  obtain ⟨h1,_,h2,_⟩ := comparableCentered_extrema l hl
  have hs : s∈integerBipolar_realGrid l := Finset.mem_image.mpr ⟨_,h1,rfl⟩
  have ht : t∈integerBipolar_realGrid l := Finset.mem_image.mpr ⟨_,h2,rfl⟩
  have hne : s^2≠t^2 := by
    dsimp [s,t]
    nlinarith only [comparableCentered_gap_pos l hl]
  have hsub : ({s^2,t^2}:Finset ℝ)⊆integerBipolar_realSquares l := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact Finset.mem_image.mpr ⟨s,hs,rfl⟩
    · exact Finset.mem_image.mpr ⟨t,ht,rfl⟩
  simpa [hne] using Finset.card_le_card hsub

/-- Full actual strict-interior double-pole integer-slope exclusion.
The roundtrip trace, primitive field degree and consecutive-grid
obstruction are internal; no finite certificate or Sabatino is
assumed. -/
theorem noStrictInteriorIntegerBipolar
    (F G : InfinityPoleMap ℂ) (k l d : ℕ) (hk : 3≤k) (hl : 3≤l)
    (hd : 2≤d) (hgeom : StrictInteriorGeometry F G k l)
    (hQ : F.Q≠0) (hD : G.M=d*F.M) : False := by
  obtain ⟨P,hP,hI⟩ := strictInterior_integer_bipolar_inverse_image F G k l d hk hl hd hgeom hQ hD
  have hu := hgeom.upperWindow
  rw [hD,← Nat.mul_assoc] at hu
  have hk' := Nat.lt_of_mul_lt_mul_right hu
  have hsize : 2*d<k := (Nat.mul_le_mul_right d (show 2≤l-1 by omega)).trans_lt hk'
  obtain ⟨R,hR,_,hRI,hSplit⟩ := integerBipolar_real_descent P k l d (by omega) (by omega) (by omega)
    hsize hP hI
  exact integerBipolar_no_full_inverse R d hd hR (integerBipolar_realGrid k) (integerBipolar_realSquares l)
    (integerBipolar_realSquares_card l hl) 2 (by norm_num) (integerBipolar_realGrid_adjacent k) hRI hSplit

end P931.UpstreamCurve
#print axioms P931.UpstreamCurve.integerBipolar_realGrid_AP
#print axioms P931.UpstreamCurve.integerBipolar_realGrid_adjacent
#print axioms P931.UpstreamCurve.integerBipolar_realSquares_card
#print axioms P931.UpstreamCurve.noStrictInteriorIntegerBipolar
