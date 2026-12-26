module
public import Conjectures.Erdos.P931.FourThreeExpansion
public import Conjectures.Erdos.P931.FourThreeTerms
public import Conjectures.Erdos.P931.FourThreeTaylor

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
variable {K : Type*} [Field K] {n : ℕ}
open Finset

deriving instance DecidableEq for Index

def indices (c : Col n) :=
  range (c.u+1) ×ˢ range (c.v+1) ×ˢ range (c.t+1) ×ˢ range (c.s+1)

def key (c : Col n) (p : ℕ × ℕ × ℕ × ℕ) : Index :=
  ⟨p.1,p.2.1,p.2.2.2+(c.t-p.2.2.1),p.2.2.1⟩

def value (i j z h : K) (c : Col n) (p : ℕ × ℕ × ℕ × ℕ) :=
  bin c.u p.1 i * bin c.v p.2.1 j * bin c.s p.2.2.2 z * bin c.t p.2.2.1 h

def basis (X Y a b : K) (l : Index) := X^l.r * Y^l.d * a^l.c * b^l.f

theorem collectColumn (i j z h X Y a b : K) (c : Col n)
    (s : Finset Index) (hs : ∀ p ∈ indices c, key c p ∈ s) :
    (i+X)^c.u * (j+Y)^c.v * (z+a)^c.s * (h*a+b)^c.t =
      ∑ l ∈ s, (∑ p ∈ indices c with key c p = l, value i j z h c p) *
        basis X Y a b l := by
  rw [expandColumn]
  have e := sum_fiberwise_of_maps_to hs
    (fun p => value i j z h c p * basis X Y a b (key c p))
  rw [← show (∑ p ∈ indices c, value i j z h c p * basis X Y a b (key c p)) =
    ∑ r ∈ range (c.u+1), ∑ d ∈ range (c.v+1), ∑ f ∈ range (c.t+1), ∑ t ∈ range (c.s+1),
      (bin c.u r i * bin c.v d j * bin c.s t z * bin c.t f h) *
        (X^r * Y^d * a^(t+(c.t-f)) * b^f) by
      simp only [indices,sum_product,value,basis,key], ← e]
  apply sum_congr rfl
  intro l _
  rw [sum_mul]
  apply sum_congr rfl
  intro p hp
  rw [(mem_filter.mp hp).2]

variable {ι : Type*}
def support (s : Finset ι) (c : ι → Col n) :=
  s.biUnion fun u => (indices (c u)).image (key (c u))

theorem supportBound (s : Finset ι) (c : ι → Col n) (l : Index)
    (hl : l ∈ support s c) : l.c+3*l.f ≤ n := by
  obtain ⟨u,_,h⟩ := mem_biUnion.mp hl
  obtain ⟨p,hp,rfl⟩ := mem_image.mp h
  simp only [indices,mem_product,mem_range] at hp
  exact shiftedSupport (c u).bound hp.2.2.1 hp.2.2.2

def taylor (s : Finset ι) (w : ι → K) (c : ι → Col n) (i j z h : K) (l : Index) :=
  ∑ u ∈ s, w u * ∑ p ∈ indices (c u) with key (c u) p = l, value i j z h (c u) p

theorem collect (s : Finset ι) (w : ι → K) (c : ι → Col n) (i j z h : K)
    (X Y a b : LS K) :
    let C := algebraMap K (LS K)
    (∑ u ∈ s, C (w u) * mono (c u) (C i+X) (C j+Y) (C z+a) (C h*a+b)) =
      shifted (support s c) (taylor s w c i j z h) X Y a b := by
  let C := algebraMap K (LS K)
  have co (v : K) : seriesConstant v = C v := by
    unfold C
    rw [LaurentSeries.algebraMap_apply]
    rfl
  dsimp only
  unfold shifted
  simp only [co,taylor,map_sum,map_mul,sum_mul]
  rw [sum_comm (s := support s c)]
  apply sum_congr rfl
  intro u hu
  have hs (p) (hp : p ∈ indices (c u)) : key (c u) p ∈ support s c :=
    mem_biUnion.mpr ⟨u,hu,mem_image_of_mem _ hp⟩
  unfold mono
  rw [collectColumn _ _ _ _ _ _ _ _ _ _ hs, mul_sum]
  apply sum_congr rfl
  intro l _
  simp only [C,basis,value,bin,map_mul,map_pow,map_natCast,mul_assoc]

#print axioms supportBound
#print axioms collect
#print axioms collectColumn
end Conjectures.Erdos.P931.FourThree
