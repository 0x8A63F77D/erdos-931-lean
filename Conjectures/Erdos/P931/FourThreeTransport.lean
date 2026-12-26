module
public import Conjectures.Erdos.P931.FourThreeTerms

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
open Exclusive
variable {K : Type*} [Field K] {n : ℕ} {ι : Type*}

def H {F : Type*} [Field F] (x : F) := x^4-10*x^2+9
def L {F : Type*} [Field F] (y : F) := y^3-4*y

def coefficient (F G : RatFunc K) (s : Finset ι) (w : ι → K) (c : ι → Col n) :=
  let o := rationalDerivative F / H F
  let p := rationalDerivative G / L G
  let Z := p/o
  let W := 1/o * rationalDerivative Z
  o^n * ∑ i ∈ s, algebraMap K (RatFunc K) (w i) *
    (F^(c i).u * G^(c i).v * Z^(c i).s * W^(c i).t)

theorem transport (a : K) (F G : RatFunc K) (s : Finset ι) (w : ι → K) (c : ι → Col n) :
    let X := localRatAlg a F
    let Y := localRatAlg a G
    let o := LaurentSeries.derivative K X / H X
    let p := LaurentSeries.derivative K Y / L Y
    localRatAlg a (coefficient F G s w c) =
      o^n * ∑ i ∈ s, seriesConstant (w i) * mono (c i) X Y (R o p) (S o p) := by
  have e (v : K) : localRatAlg a (algebraMap K (RatFunc K) v) = seriesConstant v := by
    rw [AlgHom.commutes,LaurentSeries.algebraMap_apply]
    rfl
  simp only [coefficient,H,L,mono,R,S,map_mul,map_pow,map_div₀,map_sum,map_add,
    map_sub,map_ofNat,map_one,localRatDerivative_commutes,e]

theorem finiteBound (a : K) {f : RatFunc K} (hf : f ≠ 0) {j : ℤ}
    (h : jetOrder j (localRatAlg a f)) : j ≤ finiteOrder f a := by
  have nz : localRatAlg a f ≠ 0 := (map_ne_zero_iff _ (localRatAlg_injective a)).mpr hf
  have e := order_of_jetOrder h nz
  rw [localRatAlg_eq,ratLocalSeries_order a f hf] at e
  exact e

theorem finiteRegular (a : K) (F G : RatFunc K) (s : Finset ι) (w : ι → K)
    (c : ι → Col n) (hn : 0 < n) (nz : coefficient F G s w c ≠ 0)
    (hf : jetOrder 0 (localRatAlg a F)) (hg : jetOrder 0 (localRatAlg a G)) :
    let X := localRatAlg a F
    let Y := localRatAlg a G
    let o := LaurentSeries.derivative K X / H X
    let p := LaurentSeries.derivative K Y / L Y
    (jetOrder 0 o → jetOrder 0 p → 0 ≤ finiteOrder (coefficient F G s w c) a) ∧
    (Mark o p → -(n:ℤ) ≤ finiteOrder (coefficient F G s w c) a) := by
  intro X Y o p
  have step (j : ℤ) (h : ∀ u ∈ s, jetOrder j (o^n * mono (c u) X Y (R o p) (S o p))) :
      j ≤ finiteOrder (coefficient F G s w c) a := by
    apply finiteBound a nz
    rw [transport]
    rw [Finset.mul_sum]
    apply sumOrder
    intro u hu
    rw [mul_left_comm]
    simpa only [zero_add] using jetOrder_mul (seriesConstant_order (w u)) (h u hu)
  exact ⟨fun u v => step _ fun i _ => (finiteOrders hn (c i) hf hg).1 u v,
    fun m => step _ fun i _ => (finiteOrders hn (c i) hf hg).2 m⟩

#print axioms finiteRegular
#print axioms transport
#print axioms finiteBound
end Conjectures.Erdos.P931.FourThree
