module
public import Erdos931.Geometry.Late.StrictLateFourLogDerivative
public import Erdos931.Geometry.Strict.StrictOddLinearDimension

@[expose] public section

namespace Conjectures.Erdos.P931
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

/-- Signed binomial residue products for centered lengths 5,7,9.
Encoding by repeated lists preserves exact multiplicative trace
interfaces without imposing an abstract logarithm argument. -/
def strictOddLogPos (j : Fin 3) : List K :=
  ![[-4]++List.replicate 6 0++[4],
    [-6]++List.replicate 15 (-2)++List.replicate 15 2++[6],
    [-8]++List.replicate 28 (-4)++List.replicate 70 0++List.replicate 28 4++[8]] j

def strictOddLogNeg (j : Fin 3) : List K :=
  ![List.replicate 4 (-2)++List.replicate 4 2,
    List.replicate 6 (-4)++List.replicate 20 0++List.replicate 6 4,
    List.replicate 8 (-6)++List.replicate 56 (-2)++List.replicate 56 2++List.replicate 8 6] j

def strictOddLogScale (j : Fin 3) : K := ![384,46080,10321920] j

def strictOddLogLength (j : Fin 3) : ℕ := ![5,7,9] j

theorem strictOddLog_length (j : Fin 3) :
    (strictOddLogPos (K:=K) j).length=(strictOddLogNeg (K:=K) j).length := by
  fin_cases j <;> norm_num [strictOddLogPos,strictOddLogNeg]

theorem strictOddLog_positive_length (j : Fin 3) : strictOddLogLength j=5∨strictOddLogLength j=7∨strictOddLogLength j=9 := by
  fin_cases j <;> decide

variable [CharZero K]

omit [CharZero K] in
theorem strictOddLogSum_append (g : RatFunc K) (s t : List K) :
    strictLogSum g (s++t)=strictLogSum g s+strictLogSum g t := by
  simp [strictLogSum,List.sum_append]

omit [CharZero K] in
theorem strictOddLogSum_replicate (g : RatFunc K) (n : ℕ) (a : K) :
    strictLogSum g (List.replicate n a)=(n:RatFunc K)*(g-algebraMap K (RatFunc K) a)⁻¹ := by
  simp [strictLogSum,List.map_replicate,List.sum_replicate,nsmul_eq_mul]

omit [CharZero K] in
theorem strictOddLogSum_single (g : RatFunc K) (a : K) :
    strictLogSum g [a]=(g-algebraMap K (RatFunc K) a)⁻¹ := by simp [strictLogSum]

omit [CharZero K] in
theorem strictOddRootPoly_one : (strictAPRootPoly 1 : K[X])=X := by
  simp [strictAPRootPoly,strictAPLabel]

omit [CharZero K] in
theorem strictOddRootEval_pair (g : RatFunc K) (h : ℕ) :
    aeval g (strictAPRootPoly (K:=K) (2*(h+1)+1))=
      (g^2-(2*((h+1:ℕ):RatFunc K))^2)*aeval g (strictAPRootPoly (K:=K) (2*h+1)) := by
  rw [strictOddRootPoly_recur,map_mul,map_sub,map_pow,aeval_X,aeval_C,map_pow,map_mul,map_ofNat,map_natCast]

theorem strictOddLogSum_identity_5 (g : RatFunc K) (hg : ¬∃ c : K,g=RatFunc.C c) :
    strictLogSum g (strictOddLogPos 0)-strictLogSum g (strictOddLogNeg 0)=
      algebraMap K (RatFunc K) (strictOddLogScale 0)/
        aeval g (strictAPRootPoly (K:=K) (strictOddLogLength 0)) := by
  have hn (a : K) : g-algebraMap K (RatFunc K) a≠0 := sub_ne_zero.mpr (fun h=>hg ⟨a,h⟩)
  have h0 : g≠0 := by simpa using hn 0
  have hC2 : (algebraMap K (RatFunc K)) (2:K)=(2:RatFunc K) := map_natCast (algebraMap K (RatFunc K)) 2
  have h2 : g-2≠0 := by have he := hn 2; rw [hC2] at he; exact he
  have hm2 : g+2≠0 := by have he := hn (-2); rw [map_neg,hC2,sub_neg_eq_add] at he; exact he
  have hC4 : (algebraMap K (RatFunc K)) (4:K)=(4:RatFunc K) := map_natCast (algebraMap K (RatFunc K)) 4
  have h4 : g-4≠0 := by have he := hn 4; rw [hC4] at he; exact he
  have hm4 : g+4≠0 := by have he := hn (-4); rw [map_neg,hC4,sub_neg_eq_add] at he; exact he
  have hroot : aeval g (strictAPRootPoly (K:=K) 5)=((g-4)*(g+4))*((g-2)*(g+2))*g := by
    rw [strictOddRootEval_pair g 1, strictOddRootEval_pair g 0,strictOddRootPoly_one,aeval_X]
    norm_num
    ring
  change strictLogSum g ([-4]++List.replicate 6 0++[4])-strictLogSum g (List.replicate 4 (-2)++List.replicate 4 2)=
    algebraMap K (RatFunc K) (384:K)/aeval g (strictAPRootPoly 5)
  simp only [strictOddLogSum_append,strictOddLogSum_replicate,strictOddLogSum_single,map_neg,map_zero,sub_zero,sub_neg_eq_add,hC2,hC4]
  rw [hroot,show (algebraMap K (RatFunc K)) (384:K)=(384:RatFunc K) from map_natCast (algebraMap K (RatFunc K)) 384]
  field_simp [h0,h2,hm2,h4,hm4]
  ring

theorem strictOddLogSum_identity_7 (g : RatFunc K) (hg : ¬∃ c : K,g=RatFunc.C c) :
    strictLogSum g (strictOddLogPos 1)-strictLogSum g (strictOddLogNeg 1)=
      algebraMap K (RatFunc K) (strictOddLogScale 1)/
        aeval g (strictAPRootPoly (K:=K) (strictOddLogLength 1)) := by
  have hn (a : K) : g-algebraMap K (RatFunc K) a≠0 := sub_ne_zero.mpr (fun h=>hg ⟨a,h⟩)
  have h0 : g≠0 := by simpa using hn 0
  have hC2 : (algebraMap K (RatFunc K)) (2:K)=(2:RatFunc K) := map_natCast (algebraMap K (RatFunc K)) 2
  have h2 : g-2≠0 := by have he := hn 2; rw [hC2] at he; exact he
  have hm2 : g+2≠0 := by have he := hn (-2); rw [map_neg,hC2,sub_neg_eq_add] at he; exact he
  have hC4 : (algebraMap K (RatFunc K)) (4:K)=(4:RatFunc K) := map_natCast (algebraMap K (RatFunc K)) 4
  have h4 : g-4≠0 := by have he := hn 4; rw [hC4] at he; exact he
  have hm4 : g+4≠0 := by have he := hn (-4); rw [map_neg,hC4,sub_neg_eq_add] at he; exact he
  have hC6 : (algebraMap K (RatFunc K)) (6:K)=(6:RatFunc K) := map_natCast (algebraMap K (RatFunc K)) 6
  have h6 : g-6≠0 := by have he := hn 6; rw [hC6] at he; exact he
  have hm6 : g+6≠0 := by have he := hn (-6); rw [map_neg,hC6,sub_neg_eq_add] at he; exact he
  have hroot : aeval g (strictAPRootPoly (K:=K) 7)=((g-6)*(g+6))*((g-4)*(g+4))*((g-2)*(g+2))*g := by
    rw [strictOddRootEval_pair g 2, strictOddRootEval_pair g 1, strictOddRootEval_pair g 0,strictOddRootPoly_one,aeval_X]
    norm_num
    ring
  change strictLogSum g ([-6]++List.replicate 15 (-2)++List.replicate 15 2++[6])-strictLogSum g (List.replicate 6 (-4)++List.replicate 20 0++List.replicate 6 4)=
    algebraMap K (RatFunc K) (46080:K)/aeval g (strictAPRootPoly 7)
  simp only [strictOddLogSum_append,strictOddLogSum_replicate,strictOddLogSum_single,map_neg,map_zero,sub_zero,sub_neg_eq_add,hC2,hC4,hC6]
  rw [hroot,show (algebraMap K (RatFunc K)) (46080:K)=(46080:RatFunc K) from map_natCast (algebraMap K (RatFunc K)) 46080]
  field_simp [h0,h2,hm2,h4,hm4,h6,hm6]
  ring

theorem strictOddLogSum_identity_9 (g : RatFunc K) (hg : ¬∃ c : K,g=RatFunc.C c) :
    strictLogSum g (strictOddLogPos 2)-strictLogSum g (strictOddLogNeg 2)=
      algebraMap K (RatFunc K) (strictOddLogScale 2)/
        aeval g (strictAPRootPoly (K:=K) (strictOddLogLength 2)) := by
  have hn (a : K) : g-algebraMap K (RatFunc K) a≠0 := sub_ne_zero.mpr (fun h=>hg ⟨a,h⟩)
  have h0 : g≠0 := by simpa using hn 0
  have hC2 : (algebraMap K (RatFunc K)) (2:K)=(2:RatFunc K) := map_natCast (algebraMap K (RatFunc K)) 2
  have h2 : g-2≠0 := by have he := hn 2; rw [hC2] at he; exact he
  have hm2 : g+2≠0 := by have he := hn (-2); rw [map_neg,hC2,sub_neg_eq_add] at he; exact he
  have hC4 : (algebraMap K (RatFunc K)) (4:K)=(4:RatFunc K) := map_natCast (algebraMap K (RatFunc K)) 4
  have h4 : g-4≠0 := by have he := hn 4; rw [hC4] at he; exact he
  have hm4 : g+4≠0 := by have he := hn (-4); rw [map_neg,hC4,sub_neg_eq_add] at he; exact he
  have hC6 : (algebraMap K (RatFunc K)) (6:K)=(6:RatFunc K) := map_natCast (algebraMap K (RatFunc K)) 6
  have h6 : g-6≠0 := by have he := hn 6; rw [hC6] at he; exact he
  have hm6 : g+6≠0 := by have he := hn (-6); rw [map_neg,hC6,sub_neg_eq_add] at he; exact he
  have hC8 : (algebraMap K (RatFunc K)) (8:K)=(8:RatFunc K) := map_natCast (algebraMap K (RatFunc K)) 8
  have h8 : g-8≠0 := by have he := hn 8; rw [hC8] at he; exact he
  have hm8 : g+8≠0 := by have he := hn (-8); rw [map_neg,hC8,sub_neg_eq_add] at he; exact he
  have hroot : aeval g (strictAPRootPoly (K:=K) 9)=((g-8)*(g+8))*((g-6)*(g+6))*((g-4)*(g+4))*((g-2)*(g+2))*g := by
    rw [strictOddRootEval_pair g 3, strictOddRootEval_pair g 2, strictOddRootEval_pair g 1, strictOddRootEval_pair g 0,strictOddRootPoly_one,aeval_X]
    norm_num
    ring
  change strictLogSum g ([-8]++List.replicate 28 (-4)++List.replicate 70 0++List.replicate 28 4++[8])-strictLogSum g (List.replicate 8 (-6)++List.replicate 56 (-2)++List.replicate 56 2++List.replicate 8 6)=
    algebraMap K (RatFunc K) (10321920:K)/aeval g (strictAPRootPoly 9)
  simp only [strictOddLogSum_append,strictOddLogSum_replicate,strictOddLogSum_single,map_neg,map_zero,sub_zero,sub_neg_eq_add,hC2,hC4,hC6,hC8]
  rw [hroot,show (algebraMap K (RatFunc K)) (10321920:K)=(10321920:RatFunc K) from map_natCast (algebraMap K (RatFunc K)) 10321920]
  field_simp [h0,h2,hm2,h4,hm4,h6,hm6,h8,hm8]
  ring

theorem strictOddLogSum_identity (j : Fin 3) (g : RatFunc K)
    (hg : ¬∃ c : K,g=RatFunc.C c) :
    strictLogSum g (strictOddLogPos j)-strictLogSum g (strictOddLogNeg j)=
      algebraMap K (RatFunc K) (strictOddLogScale j)/
        aeval g (strictAPRootPoly (K:=K) (strictOddLogLength j)) := by
  fin_cases j
  · exact strictOddLogSum_identity_5 g hg
  · exact strictOddLogSum_identity_7 g hg
  · exact strictOddLogSum_identity_9 g hg

theorem strictOddLog_derivative (δ : Derivation K (RatFunc K) (RatFunc K))
    (j : Fin 3) (g : RatFunc K) (hg : ¬∃ c : K,g=RatFunc.C c) :
    δ (strictLogValue g (strictOddLogPos j)/strictLogValue g (strictOddLogNeg j))=
      (strictLogValue g (strictOddLogPos j)/strictLogValue g (strictOddLogNeg j))*
        (algebraMap K (RatFunc K) (strictOddLogScale j)/
          aeval g (strictAPRootPoly (K:=K) (strictOddLogLength j)))*δ g := by
  rw [← strictOddLogSum_identity j g hg,δ.leibniz_div,strictLogValue_derivative δ g hg,strictLogValue_derivative δ g hg]
  simp only [smul_eq_mul]
  field_simp [strictLogValue_ne_zero g hg (strictOddLogNeg j)]

end
end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictOddLog_length
#print axioms Conjectures.Erdos.P931.strictOddLogSum_identity
#print axioms Conjectures.Erdos.P931.strictOddLog_derivative
