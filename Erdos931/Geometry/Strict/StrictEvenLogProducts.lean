module
public import Erdos931.Geometry.Strict.StrictLocalLogAPOrder
public import Erdos931.Geometry.Strict.StrictOddLogProducts

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

def strictEvenLogLength (i : Fin 2) : ℕ := 6+2*i.val

def strictEvenLogExponent (j : Fin 3) : ℤ := ![0,1,-1] j

def strictEvenLogPos (i : Fin 2) (j : Fin 3) : List K :=
  ![![(List.replicate 5 (-3:K) ++ List.replicate 10 (1:K) ++ List.replicate 1 (5:K)),
  (List.replicate 1 (-5:K) ++ List.replicate 2 (-1:K) ++ List.replicate 2 (1:K) ++ List.replicate 1 (5:K)),
  (List.replicate 3 (-5:K) ++ List.replicate 150 (-1:K) ++ List.replicate 150 (1:K) ++ List.replicate 3 (5:K))],
  ![(List.replicate 7 (-5:K) ++ List.replicate 35 (-1:K) ++ List.replicate 21 (3:K) ++ List.replicate 1 (7:K)),
  (List.replicate 1 (-7:K) ++ List.replicate 9 (-3:K) ++ List.replicate 9 (3:K) ++ List.replicate 1 (7:K)),
  (List.replicate 5 (-7:K) ++ List.replicate 245 (-3:K) ++ List.replicate 245 (3:K) ++ List.replicate 5 (7:K) ++ List.replicate 2048 (0:K))]] i j

def strictEvenLogNeg (i : Fin 2) (j : Fin 3) : List K :=
  ![![(List.replicate 1 (-5:K) ++ List.replicate 10 (-1:K) ++ List.replicate 5 (3:K)),
  (List.replicate 3 (-3:K) ++ List.replicate 3 (3:K)),
  (List.replicate 25 (-3:K) ++ List.replicate 25 (3:K) ++ List.replicate 256 (0:K))],
  ![(List.replicate 1 (-7:K) ++ List.replicate 21 (-3:K) ++ List.replicate 35 (1:K) ++ List.replicate 7 (5:K)),
  (List.replicate 5 (-5:K) ++ List.replicate 5 (-1:K) ++ List.replicate 5 (1:K) ++ List.replicate 5 (5:K)),
  (List.replicate 49 (-5:K) ++ List.replicate 1225 (-1:K) ++ List.replicate 1225 (1:K) ++ List.replicate 49 (5:K))]] i j

def strictEvenLogScale (i : Fin 2) (j : Fin 3) : K := ![![3840, 768, 57600], ![645120, 92160, 22579200]] i j

omit [CharZero K] in
theorem strictEvenLog_length (i : Fin 2) (j : Fin 3) :
    (strictEvenLogPos (K:=K) i j).length=(strictEvenLogNeg (K:=K) i j).length := by
  fin_cases i <;> fin_cases j
  · change (List.replicate 5 (-3:K) ++ List.replicate 10 (1:K) ++ List.replicate 1 (5:K)).length=(List.replicate 1 (-5:K) ++ List.replicate 10 (-1:K) ++ List.replicate 5 (3:K)).length
    simp only [List.length_append,List.length_replicate]
  · change (List.replicate 1 (-5:K) ++ List.replicate 2 (-1:K) ++ List.replicate 2 (1:K) ++ List.replicate 1 (5:K)).length=(List.replicate 3 (-3:K) ++ List.replicate 3 (3:K)).length
    simp only [List.length_append,List.length_replicate]
  · change (List.replicate 3 (-5:K) ++ List.replicate 150 (-1:K) ++ List.replicate 150 (1:K) ++ List.replicate 3 (5:K)).length=(List.replicate 25 (-3:K) ++ List.replicate 25 (3:K) ++ List.replicate 256 (0:K)).length
    simp only [List.length_append,List.length_replicate]
  · change (List.replicate 7 (-5:K) ++ List.replicate 35 (-1:K) ++ List.replicate 21 (3:K) ++ List.replicate 1 (7:K)).length=(List.replicate 1 (-7:K) ++ List.replicate 21 (-3:K) ++ List.replicate 35 (1:K) ++ List.replicate 7 (5:K)).length
    simp only [List.length_append,List.length_replicate]
  · change (List.replicate 1 (-7:K) ++ List.replicate 9 (-3:K) ++ List.replicate 9 (3:K) ++ List.replicate 1 (7:K)).length=(List.replicate 5 (-5:K) ++ List.replicate 5 (-1:K) ++ List.replicate 5 (1:K) ++ List.replicate 5 (5:K)).length
    simp only [List.length_append,List.length_replicate]
  · change (List.replicate 5 (-7:K) ++ List.replicate 245 (-3:K) ++ List.replicate 245 (3:K) ++ List.replicate 5 (7:K) ++ List.replicate 2048 (0:K)).length=(List.replicate 49 (-5:K) ++ List.replicate 1225 (-1:K) ++ List.replicate 1225 (1:K) ++ List.replicate 49 (5:K)).length
    simp only [List.length_append,List.length_replicate]

theorem strictEvenLog_scale_nonzero (i : Fin 2) (j : Fin 3) :
    strictEvenLogScale (K:=K) i j≠0 := by
  fin_cases i <;> fin_cases j <;> norm_num [strictEvenLogScale]

theorem strictEvenLogRootPoly_factor6 :
    (strictAPRootPoly 6 : K[X])=(X+C 5)*(X+C 3)*(X+C 1)*(X-C 1)*(X-C 3)*(X-C 5) := by
  simp [strictAPRootPoly,Finset.prod_range_succ,strictAPLabel,C_ofNat]
  ring

theorem strictEvenLogRootPoly_factor8 :
    (strictAPRootPoly 8 : K[X])=(X+C 7)*(X+C 5)*(X+C 3)*(X+C 1)*(X-C 1)*(X-C 3)*(X-C 5)*(X-C 7) := by
  simp [strictAPRootPoly,Finset.prod_range_succ,strictAPLabel,C_ofNat]
  ring

theorem strictEvenLogSum_identity (i : Fin 2) (j : Fin 3) (g : RatFunc K)
    (hg : ¬∃ c : K,g=RatFunc.C c) :
    strictLogSum g (strictEvenLogPos i j)-strictLogSum g (strictEvenLogNeg i j)=
      algebraMap K (RatFunc K) (strictEvenLogScale i j)*g^(strictEvenLogExponent j)/
        aeval g (strictAPRootPoly (K:=K) (strictEvenLogLength i)) := by
  have hn (a : K) : g-algebraMap K (RatFunc K) a≠0 := sub_ne_zero.mpr (fun h=>hg ⟨a,h⟩)
  have hC3 : RatFunc.C (3:K)=(3:RatFunc K) := map_natCast (algebraMap K (RatFunc K)) 3
  have hC5 : RatFunc.C (5:K)=(5:RatFunc K) := map_natCast (algebraMap K (RatFunc K)) 5
  have hC7 : RatFunc.C (7:K)=(7:RatFunc K) := map_natCast (algebraMap K (RatFunc K)) 7
  have h0 : g≠0 := by simpa using hn 0
  have h1 : g-1≠0 := by simpa using hn 1
  have hm1 : g+1≠0 := by simpa using hn (-1)
  have h3 : g-3≠0 := by simpa [hC3] using hn 3
  have hm3 : g+3≠0 := by simpa [hC3] using hn (-3)
  have h5 : g-5≠0 := by simpa [hC5] using hn 5
  have hm5 : g+5≠0 := by simpa [hC5] using hn (-5)
  have h7 : g-7≠0 := by simpa [hC7] using hn 7
  have hm7 : g+7≠0 := by simpa [hC7] using hn (-7)
  fin_cases i <;> fin_cases j
  · change strictLogSum g (List.replicate 5 (-3:K) ++ List.replicate 10 (1:K) ++ List.replicate 1 (5:K))-strictLogSum g (List.replicate 1 (-5:K) ++ List.replicate 10 (-1:K) ++ List.replicate 5 (3:K))=
      algebraMap K (RatFunc K) (3840:K)*g^(0:ℤ)/aeval g (strictAPRootPoly (K:=K) 6)
    rw [strictEvenLogRootPoly_factor6]
    simp only [strictOddLogSum_append,strictOddLogSum_replicate,map_neg,sub_neg_eq_add,
      map_mul,map_add,map_sub,aeval_X,aeval_C,map_one]
    norm_num
    rw [show RatFunc.C (3840:K)=(3840:RatFunc K) from map_natCast (algebraMap K (RatFunc K)) 3840]
    simp only [hC3,hC5]
    field_simp [h0,h1,h3,h5,h7,hm1,hm3,hm5,hm7]
    ring
  · change strictLogSum g (List.replicate 1 (-5:K) ++ List.replicate 2 (-1:K) ++ List.replicate 2 (1:K) ++ List.replicate 1 (5:K))-strictLogSum g (List.replicate 3 (-3:K) ++ List.replicate 3 (3:K))=
      algebraMap K (RatFunc K) (768:K)*g^(1:ℤ)/aeval g (strictAPRootPoly (K:=K) 6)
    rw [strictEvenLogRootPoly_factor6]
    simp only [strictOddLogSum_append,strictOddLogSum_replicate,map_neg,sub_neg_eq_add,
      map_mul,map_add,map_sub,aeval_X,aeval_C,map_one]
    norm_num
    rw [show RatFunc.C (768:K)=(768:RatFunc K) from map_natCast (algebraMap K (RatFunc K)) 768]
    simp only [hC3,hC5]
    field_simp [h0,h1,h3,h5,h7,hm1,hm3,hm5,hm7]
    ring
  · change strictLogSum g (List.replicate 3 (-5:K) ++ List.replicate 150 (-1:K) ++ List.replicate 150 (1:K) ++ List.replicate 3 (5:K))-strictLogSum g (List.replicate 25 (-3:K) ++ List.replicate 25 (3:K) ++ List.replicate 256 (0:K))=
      algebraMap K (RatFunc K) (57600:K)*g^(-1:ℤ)/aeval g (strictAPRootPoly (K:=K) 6)
    rw [strictEvenLogRootPoly_factor6]
    simp only [strictOddLogSum_append,strictOddLogSum_replicate,map_neg,map_zero,sub_zero,sub_neg_eq_add,
      map_mul,map_add,map_sub,aeval_X,aeval_C,map_one]
    norm_num
    rw [show RatFunc.C (57600:K)=(57600:RatFunc K) from map_natCast (algebraMap K (RatFunc K)) 57600]
    simp only [hC3,hC5]
    field_simp [h0,h1,h3,h5,h7,hm1,hm3,hm5,hm7]
    ring
  · change strictLogSum g (List.replicate 7 (-5:K) ++ List.replicate 35 (-1:K) ++ List.replicate 21 (3:K) ++ List.replicate 1 (7:K))-strictLogSum g (List.replicate 1 (-7:K) ++ List.replicate 21 (-3:K) ++ List.replicate 35 (1:K) ++ List.replicate 7 (5:K))=
      algebraMap K (RatFunc K) (645120:K)*g^(0:ℤ)/aeval g (strictAPRootPoly (K:=K) 8)
    rw [strictEvenLogRootPoly_factor8]
    simp only [strictOddLogSum_append,strictOddLogSum_replicate,map_neg,sub_neg_eq_add,
      map_mul,map_add,map_sub,aeval_X,aeval_C,map_one]
    norm_num
    rw [show RatFunc.C (645120:K)=(645120:RatFunc K) from map_natCast (algebraMap K (RatFunc K)) 645120]
    simp only [hC3,hC5,hC7]
    field_simp [h0,h1,h3,h5,h7,hm1,hm3,hm5,hm7]
    ring
  · change strictLogSum g (List.replicate 1 (-7:K) ++ List.replicate 9 (-3:K) ++ List.replicate 9 (3:K) ++ List.replicate 1 (7:K))-strictLogSum g (List.replicate 5 (-5:K) ++ List.replicate 5 (-1:K) ++ List.replicate 5 (1:K) ++ List.replicate 5 (5:K))=
      algebraMap K (RatFunc K) (92160:K)*g^(1:ℤ)/aeval g (strictAPRootPoly (K:=K) 8)
    rw [strictEvenLogRootPoly_factor8]
    simp only [strictOddLogSum_append,strictOddLogSum_replicate,map_neg,sub_neg_eq_add,
      map_mul,map_add,map_sub,aeval_X,aeval_C,map_one]
    norm_num
    rw [show RatFunc.C (92160:K)=(92160:RatFunc K) from map_natCast (algebraMap K (RatFunc K)) 92160]
    simp only [hC3,hC5,hC7]
    field_simp [h0,h1,h3,h5,h7,hm1,hm3,hm5,hm7]
    ring
  · change strictLogSum g (List.replicate 5 (-7:K) ++ List.replicate 245 (-3:K) ++ List.replicate 245 (3:K) ++ List.replicate 5 (7:K) ++ List.replicate 2048 (0:K))-strictLogSum g (List.replicate 49 (-5:K) ++ List.replicate 1225 (-1:K) ++ List.replicate 1225 (1:K) ++ List.replicate 49 (5:K))=
      algebraMap K (RatFunc K) (22579200:K)*g^(-1:ℤ)/aeval g (strictAPRootPoly (K:=K) 8)
    rw [strictEvenLogRootPoly_factor8]
    simp only [strictOddLogSum_append,strictOddLogSum_replicate,map_neg,map_zero,sub_zero,sub_neg_eq_add,
      map_mul,map_add,map_sub,aeval_X,aeval_C,map_one]
    norm_num
    rw [show RatFunc.C (22579200:K)=(22579200:RatFunc K) from map_natCast (algebraMap K (RatFunc K)) 22579200]
    simp only [hC3,hC5,hC7]
    field_simp [h0,h1,h3,h5,h7,hm1,hm3,hm5,hm7]
    ring

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictEvenLogSum_identity
