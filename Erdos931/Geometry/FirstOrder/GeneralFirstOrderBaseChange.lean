module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderProjective

@[expose] public section

/-!
# Exact rational witnesses apply over any characteristic-zero field

The full Taylor system is an actual polynomial evaluation. A successful
rational witness transfers through a field homomorphism, with no
assumption about modular lifting and no opaque row semantics.
-/
namespace Conjectures.Erdos.P931.GeneralFirstOrder
open ProjectiveTransport
noncomputable section
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
variable {ι : Type*} {n : ℕ}

omit [DecidableEq K] [DecidableEq L] in
theorem bin_map (φ : K →+* L) (u r : ℕ) (a : K) :
    bin u r (φ a) = φ (bin u r a) := by
  simp only [bin,map_mul,map_natCast,map_pow]

omit [DecidableEq K] [DecidableEq L] in
theorem taylor_map (φ : K →+* L) (s : Finset ι) (w : ι → K) (c : ι → Col n)
    (i j z : K) (p : Index) :
    taylor s (fun a => φ (w a)) c (φ i) (φ j) (φ z) p =
      φ (taylor s w c i j z p) := by
  simp only [taylor,rowTerm,bin_map,map_sum,map_mul]

theorem labelWeight_map (φ : K →+* L) (I : Finset K) (i : K) :
    labelWeight (I.image φ) (φ i) = φ (labelWeight I i) := by
  let e : K ↪ L := ⟨φ,φ.injective⟩
  have he : (I.image φ).erase (φ i) = (I.erase i).map e := by
    ext a
    simp only [Finset.mem_erase,Finset.mem_image,Finset.mem_map]
    constructor
    · rintro ⟨h,⟨b,hb,rfl⟩⟩
      exact ⟨b,⟨fun h' => h (congrArg φ h'),hb⟩,rfl⟩
    · rintro ⟨b,⟨h,hb⟩,rfl⟩
      exact ⟨fun h' => h (φ.injective h'),⟨b,hb,rfl⟩⟩
  unfold labelWeight
  rw [he,Finset.prod_map,map_prod]
  apply Finset.prod_congr rfl
  intro b _
  exact (map_sub φ i b).symm

theorem centre_map (φ : K →+* L) (I J : Finset K) (i j : K) (x y : ℕ) :
    centre (I.image φ) (J.image φ) (φ i) (φ j) x y =
      φ (centre I J i j x y) := by
  simp only [centre,labelWeight_map,map_div₀,map_mul,map_natCast]

theorem TaylorOK_map (φ : K →+* L) (I J : Finset K) (A B : ℕ)
    (s : Finset ι) (w : ι → K) (c : ι → Col n)
    (ht : TaylorOK I J A B s w c) :
    TaylorOK (I.image φ) (J.image φ) A B s (fun a => φ (w a)) c := by
  intro i hi j hj x y hx hy hc p hp h
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hj
  rw [centre_map,taylor_map,ht a ha b hb x y hx hy hc p hp h,map_zero]


theorem centeredLabels_map (φ : K →+* L) (k : ℕ) :
    (centeredLabels (K := K) k).image φ = centeredLabels (K := L) k := by
  unfold centeredLabels
  rw [Finset.image_image]
  apply Finset.image_congr
  intro i _
  simp only [Function.comp_apply,map_sub,map_add,map_mul,map_natCast,map_one,map_ofNat]

theorem centeredTaylorOK_map (φ : K →+* L) (k l A B : ℕ)
    (s : Finset ι) (w : ι → K) (c : ι → Col n) (top : Col n)
    (ht : TaylorOK (centeredLabels k) (centeredLabels l) A B (withTop s) (plus 1 w) (plus top c)) :
    TaylorOK (centeredLabels k) (centeredLabels l) A B (withTop s) (plus 1 (fun a => φ (w a))) (plus top c) := by
  have h := TaylorOK_map φ _ _ A B (withTop s) (plus 1 w) (plus top c) ht
  rw [centeredLabels_map,centeredLabels_map] at h
  have e : (fun i => φ (plus 1 w i)) = plus 1 (fun a => φ (w a)) := by
    funext i
    cases i <;> simp [plus]
  rw [e] at h
  exact h

#print axioms TaylorOK_map
#print axioms centeredTaylorOK_map
end
end Conjectures.Erdos.P931.GeneralFirstOrder

