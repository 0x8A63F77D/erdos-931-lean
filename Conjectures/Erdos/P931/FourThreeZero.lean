module
public import Conjectures.Erdos.P931.FourThreeUnits
public import Conjectures.Erdos.P931.FourThreeTaylor
public import Conjectures.Erdos.P931.FourThreeXSum

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
open Exclusive
variable {K : Type*} [Field K] [CharZero K]

theorem sharedActual {i j : K} (hi : H i = 0) (hj : L j = 0)
    (he : 4*i^3-20*i ≠ 0) (hl : 3*j^2-4 ≠ 0)
    (g x y : ℕ) (hg : 0 < g) (hx : 0 < x) (hy : 0 < y)
    {X Y : LS K} (hX : jetOrder ((g:ℤ)*x) X) (hY : jetOrder ((g:ℤ)*y) Y)
    (cx : X.coeff ((g:ℤ)*x) ≠ 0) (cy : Y.coeff ((g:ℤ)*y) ≠ 0)
    (n A B : ℕ) (s : Finset Index) (w : Index → K)
    (hs : ∀ l ∈ s, l.c+3*l.f ≤ n)
    (ht : ∀ l ∈ s, l.c+2*l.f+(A+l.r)*x+(B+l.d)*y < n → w l = 0) :
    let F := seriesConstant i + X
    let G := seriesConstant j + Y
    let o := LaurentSeries.derivative K F / H F
    let p := LaurentSeries.derivative K G / L G
    let η := 4*i^3-20*i
    let μ := 3*j^2-4
    let a := R o p - seriesConstant ((y:K)*η/(x*μ))
    let b := S o p - seriesConstant (η/x) * a
    jetOrder (-(A:ℤ)*(g*x)-B*(g*y)) (o^n * shifted s w X Y a b) := by
  obtain ⟨ho,oa⟩ := markH hi he (by positivity) hX cx
  obtain ⟨hp,pb⟩ := markL hj hl (by positivity) hY cy
  push_cast at oa pb
  exact sharedSum _ _ X Y _ _ he hl g x y hg hx hy ho hp oa pb hX hY n A B s w hs ht

theorem normalizedRoots (i j : K) :
    (H i = 0 ↔ i = -3 ∨ i = -1 ∨ i = 1 ∨ i = 3) ∧
    (L j = 0 ↔ j = -2 ∨ j = 0 ∨ j = 2) ∧
    (H i = 0 → 4*i^3-20*i ≠ 0) ∧ (L j = 0 → 3*j^2-4 ≠ 0) := by
  have h : H i = 0 ↔ i = -3 ∨ i = -1 ∨ i = 1 ∨ i = 3 := by
    rw [show H i = (i-(-3))*(i-(-1))*(i-1)*(i-3) by unfold H; ring]
    simp only [mul_eq_zero,sub_eq_zero,or_assoc]
  have l : L j = 0 ↔ j = -2 ∨ j = 0 ∨ j = 2 := by
    rw [show L j = (j-(-2))*j*(j-2) by unfold L; ring]
    simp only [mul_eq_zero,sub_eq_zero,or_assoc]
  refine ⟨h,l,?_,?_⟩
  · intro a
    rcases h.mp a with rfl | rfl | rfl | rfl <;> norm_num
  intro a
  rcases l.mp a with rfl | rfl | rfl <;> norm_num

theorem sharedPolynomial {ι : Type*} {i j : K} (hi : H i = 0) (hj : L j = 0)
    (g x y : ℕ) (hg : 0 < g) (hx : 0 < x) (hy : 0 < y)
    {X Y : LS K} (hX : jetOrder ((g:ℤ)*x) X) (hY : jetOrder ((g:ℤ)*y) Y)
    (cx : X.coeff ((g:ℤ)*x) ≠ 0) (cy : Y.coeff ((g:ℤ)*y) ≠ 0)
    (n A B : ℕ) (s : Finset ι) (w : ι → K) (c : ι → Col n)
    (ht : ∀ l ∈ support s c, l.c+2*l.f+(A+l.r)*x+(B+l.d)*y < n →
      taylor s w c i j ((y:K)*(4*i^3-20*i)/(x*(3*j^2-4))) ((4*i^3-20*i)/x) l = 0) :
    let F := seriesConstant i + X
    let G := seriesConstant j + Y
    let o := LaurentSeries.derivative K F / H F
    let p := LaurentSeries.derivative K G / L G
    jetOrder (-(A:ℤ)*(g*x)-B*(g*y)) (o^n *
      ∑ u ∈ s, seriesConstant (w u) * mono (c u) F G (R o p) (S o p)) := by
  obtain ⟨_,_,he,hl⟩ := normalizedRoots i j
  have h := sharedActual hi hj (he hi) (hl hj) g x y hg hx hy hX hY cx cy n A B
    (support s c) _ (supportBound s c) ht
  have co (v : K) : algebraMap K (LS K) v = seriesConstant v := by
    rw [LaurentSeries.algebraMap_apply]
    rfl
  dsimp only at h ⊢
  rw [← collect] at h
  simp only [co,add_sub_cancel] at h
  exact h

theorem finiteShared {ι : Type*} {i j : K} (hi : H i = 0) (hj : L j = 0)
    (g x y : ℕ) (hg : 0 < g) (hx : 0 < x) (hy : 0 < y)
    {X Y : LS K} (hX : jetOrder ((g:ℤ)*x) X) (hY : jetOrder ((g:ℤ)*y) Y)
    (cx : X.coeff ((g:ℤ)*x) ≠ 0) (cy : Y.coeff ((g:ℤ)*y) ≠ 0)
    (n A B : ℕ) (s : Finset ι) (w : ι → K) (c : ι → Col n)
    (ht : ∀ l ∈ support s c, l.c+2*l.f+(A+l.r)*x+(B+l.d)*y < n →
      taylor s w c i j ((y:K)*(4*i^3-20*i)/(x*(3*j^2-4))) ((4*i^3-20*i)/x) l = 0)
    (u : K) (F G : RatFunc K) (nz : coefficient F G s w c ≠ 0)
    (hf : localRatAlg u F = seriesConstant i + X)
    (hg' : localRatAlg u G = seriesConstant j + Y) :
    -(A:ℤ)*(g*x)-B*(g*y) ≤ finiteOrder (coefficient F G s w c) u := by
  apply finiteBound u nz
  rw [transport,hf,hg']
  exact sharedPolynomial hi hj g x y hg hx hy hX hY cx cy n A B s w c ht

#print axioms finiteShared
#print axioms sharedPolynomial
#print axioms normalizedRoots
#print axioms sharedActual
end Conjectures.Erdos.P931.FourThree
