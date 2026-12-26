module
public import Erdos931.Geometry.Late.StrictLateFourLogProducts

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
variable {K : Type*} [Field K] [CharZero K]

def strictLogValue (g : RatFunc K) (s : List K) : RatFunc K :=
  (s.map fun a=>g-algebraMap K (RatFunc K) a).prod

def strictLogSum (g : RatFunc K) (s : List K) : RatFunc K :=
  (s.map fun a=>(g-algebraMap K (RatFunc K) a)⁻¹).sum

omit [CharZero K] in
omit [CharZero K] in
theorem strictLogValue_ne_zero (g : RatFunc K) (hg : ¬∃ c : K,g=RatFunc.C c) (s : List K) :
    strictLogValue g s≠0 := by
  unfold strictLogValue
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.map_cons,List.prod_cons]
    exact mul_ne_zero (sub_ne_zero.mpr (fun h=>hg ⟨a,h⟩)) ih

omit [CharZero K] in
theorem strictLogValue_derivative (δ : Derivation K (RatFunc K) (RatFunc K))
    (g : RatFunc K) (hg : ¬∃ c : K,g=RatFunc.C c) (s : List K) :
    δ (strictLogValue g s)=strictLogValue g s*strictLogSum g s*δ g := by
  induction s with
  | nil => simp [strictLogValue,strictLogSum]
  | cons a s ih =>
    change δ ((g-algebraMap K (RatFunc K) a)*strictLogValue g s)=
      (g-algebraMap K (RatFunc K) a)*strictLogValue g s*
        ((g-algebraMap K (RatFunc K) a)⁻¹+strictLogSum g s)*δ g
    rw [δ.leibniz,smul_eq_mul,smul_eq_mul,ih,map_sub,δ.map_algebraMap,sub_zero]
    field_simp [sub_ne_zero.mpr (fun h=>hg ⟨a,h⟩)]
    ring

def strictLateFourLogWeight (j : Fin 3) (g : RatFunc K) : RatFunc K := ![1,g,g⁻¹] j

def strictLateFourLogScale (j : Fin 3) : K := ![48,16,144] j

theorem strictLateFourRootPoly_factor :
    (strictAPRootPoly 4 : K[X])=(X+C 3)*(X+C 1)*(X-C 1)*(X-C 3) := by
  simp [strictAPRootPoly,Finset.prod_range_succ,strictAPLabel,C_ofNat]
  ring

theorem strictLateFourLogSum_identity (j : Fin 3) (g : RatFunc K)
    (hg : ¬∃ c : K,g=RatFunc.C c) :
    strictLogSum g (strictLateFourLogPos j)-strictLogSum g (strictLateFourLogNeg j)=
      algebraMap K (RatFunc K) (strictLateFourLogScale j)*strictLateFourLogWeight j g/
        aeval g (strictAPRootPoly (K:=K) 4) := by
  have hn (a : K) : g-algebraMap K (RatFunc K) a≠0 := sub_ne_zero.mpr (fun h=>hg ⟨a,h⟩)
  have hC3 : RatFunc.C (3:K)=(3:RatFunc K) := map_natCast (algebraMap K (RatFunc K)) 3
  have hC16 : RatFunc.C (16:K)=(16:RatFunc K) := map_natCast (algebraMap K (RatFunc K)) 16
  have hC48 : RatFunc.C (48:K)=(48:RatFunc K) := map_natCast (algebraMap K (RatFunc K)) 48
  have hC144 : RatFunc.C (144:K)=(144:RatFunc K) := map_natCast (algebraMap K (RatFunc K)) 144
  have h0 : g≠0 := by simpa using hn 0
  have h1 : g-1≠0 := by simpa using hn 1
  have h3 : g-3≠0 := by simpa [hC3] using hn 3
  have hm1 : g+1≠0 := by simpa using hn (-1)
  have hm3 : g+3≠0 := by simpa [hC3] using hn (-3)
  rw [strictLateFourRootPoly_factor]
  simp only [map_mul,map_add,map_sub,aeval_X,aeval_C]
  fin_cases j <;> norm_num [strictLogSum,strictLateFourLogPos,strictLateFourLogNeg,
    strictLateFourLogScale,strictLateFourLogWeight,List.map_replicate,List.sum_replicate,List.map_append,List.sum_append] <;>
    simp only [hC3,hC16,hC48,hC144] <;>
    field_simp [h0,h1,h3,hm1,hm3] <;> ring

/-- The explicit rational logarithm argument U on the actual field
satisfies δU=U*(c*g^j/L(g))*δg. -/
theorem strictLateFourLog_derivative (δ : Derivation K (RatFunc K) (RatFunc K))
    (j : Fin 3) (g : RatFunc K) (hg : ¬∃ c : K,g=RatFunc.C c) :
    δ (strictLogValue g (strictLateFourLogPos j)/strictLogValue g (strictLateFourLogNeg j))=
      (strictLogValue g (strictLateFourLogPos j)/strictLogValue g (strictLateFourLogNeg j))*
        (algebraMap K (RatFunc K) (strictLateFourLogScale j)*strictLateFourLogWeight j g/
          aeval g (strictAPRootPoly (K:=K) 4))*δ g := by
  rw [← strictLateFourLogSum_identity j g hg,δ.leibniz_div,strictLogValue_derivative δ g hg,strictLogValue_derivative δ g hg]
  simp only [smul_eq_mul]
  field_simp [strictLogValue_ne_zero g hg (strictLateFourLogNeg j)]

omit [CharZero K] in
theorem strictLateFourLog_product_ratio (j : Fin 3) (G : RatFunc K) :
    algebraMap K[X] (RatFunc K) (strictTraceProduct G (strictLateFourLogPos j))/
        algebraMap K[X] (RatFunc K) (strictTraceProduct G (strictLateFourLogNeg j))=
      strictLogValue G (strictLateFourLogPos j)/strictLogValue G (strictLateFourLogNeg j) := by
  rw [strictTraceProduct_map,strictTraceProduct_map,strictLateFourLog_length]
  rw [mul_div_mul_left _ _ (pow_ne_zero _ ((map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr G.denom_ne_zero))]
  rfl

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictLogValue_ne_zero
#print axioms Conjectures.Erdos.P931.strictLogValue_derivative
#print axioms Conjectures.Erdos.P931.strictLateFourLogSum_identity
#print axioms Conjectures.Erdos.P931.strictLateFourLog_derivative
#print axioms Conjectures.Erdos.P931.strictLateFourLog_product_ratio
