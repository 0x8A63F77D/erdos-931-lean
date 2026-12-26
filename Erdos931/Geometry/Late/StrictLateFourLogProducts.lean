module
public import Erdos931.Geometry.Strict.StrictTraceDescent
public import Erdos931.Bounds.Lower.LowerEndpointBipolarMap
public import Erdos931.Geometry.Strict.StrictPeriodicRelationDegree

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial GeneralFirstOrder
variable {K : Type*} [Field K]

/-- Product of the actual fiber polynomials, without any normalization
or factor cancellation. -/
def strictTraceProduct (G : RatFunc K) (s : List K) : K[X] :=
  (s.map fun a=>G.num-C a*G.denom).prod

theorem strictTraceProduct_degree (G : RatFunc K)
    (hG : G.denom.natDegree<G.num.natDegree) (s : List K) :
    (strictTraceProduct G s).natDegree=s.length*G.num.natDegree ∧
      (strictTraceProduct G s).leadingCoeff=G.num.leadingCoeff^s.length := by
  have hN : G.num≠0 := by intro h; rw [h,natDegree_zero] at hG; omega
  have hn (a : K) : (C a*G.denom).natDegree<G.num.natDegree :=
    (natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact hG.le)).lt_of_ne (by
      intro he
      have hh := natDegree_mul_le (p:=C a) (q:=G.denom)
      rw [he,natDegree_C,zero_add] at hh
      omega)
  have hline (a : K) : (G.num-C a*G.denom).natDegree=G.num.natDegree ∧
      (G.num-C a*G.denom).leadingCoeff=G.num.leadingCoeff := by
    refine ⟨natDegree_sub_eq_left_of_natDegree_lt (hn a),?_⟩
    rw [leadingCoeff,natDegree_sub_eq_left_of_natDegree_lt (hn a),coeff_sub,coeff_eq_zero_of_natDegree_lt (hn a),sub_zero,coeff_natDegree]
  induction s with
  | nil => simp [strictTraceProduct]
  | cons a s ih =>
    have h1 : G.num-C a*G.denom≠0 := by
      intro h
      have hh := (hline a).1
      rw [h,natDegree_zero] at hh
      omega
    have h2 : strictTraceProduct G s≠0 := by
      intro hz
      have hh := ih.2
      rw [hz,leadingCoeff_zero] at hh
      exact pow_ne_zero _ (leadingCoeff_ne_zero.mpr hN) hh.symm
    change ((G.num-C a*G.denom)*strictTraceProduct G s).natDegree=(s.length+1)*G.num.natDegree ∧
      ((G.num-C a*G.denom)*strictTraceProduct G s).leadingCoeff=G.num.leadingCoeff^(s.length+1)
    rw [natDegree_mul h1 h2,(hline a).1,ih.1,leadingCoeff_mul,(hline a).2,ih.2,pow_succ]
    constructor <;> ring

theorem strictTraceProduct_coeff_zero (G : RatFunc K) (h : G.denom.coeff 0=0) (s : List K) :
    (strictTraceProduct G s).coeff 0=G.num.coeff 0^s.length := by
  induction s with
  | nil => simp [strictTraceProduct]
  | cons a s ih =>
    change ((G.num-C a*G.denom)*strictTraceProduct G s).coeff 0=_
    rw [mul_coeff_zero,ih,coeff_sub,coeff_C_mul,h,mul_zero,sub_zero,List.length_cons,pow_succ,mul_comm]

theorem strictTraceProduct_map (G : RatFunc K) (s : List K) :
    algebraMap K[X] (RatFunc K) (strictTraceProduct G s)=
      (algebraMap K[X] (RatFunc K) G.denom)^s.length*
        (s.map fun a=>G-algebraMap K (RatFunc K) a).prod := by
  have hline (a : K) : algebraMap K[X] (RatFunc K) (G.num-C a*G.denom)=
      algebraMap K[X] (RatFunc K) G.denom*(G-algebraMap K (RatFunc K) a) := by
    rw [map_sub,map_mul,RatFunc.algebraMap_C]
    have h := (div_eq_iff ((map_ne_zero_iff _ (RatFunc.algebraMap_injective K)).mpr G.denom_ne_zero)).mp (RatFunc.num_div_denom G)
    rw [h]
    change G*algebraMap K[X] (RatFunc K) G.denom-algebraMap K (RatFunc K) a*algebraMap K[X] (RatFunc K) G.denom=_
    ring
  induction s with
  | nil => simp [strictTraceProduct]
  | cons a s ih =>
    change algebraMap K[X] (RatFunc K) ((G.num-C a*G.denom)*strictTraceProduct G s)=_
    rw [map_mul,hline,ih,List.length_cons,List.map_cons,List.prod_cons,pow_succ]
    ring

/-- Three integer residue patterns, indexed by j=0, 1, -1.
The resulting full rational degrees are 4,2,18; these suffice for
the late-four degree contradiction without a local-degree refinement. -/
def strictLateFourLogPos (j : Fin 3) : List K :=
  ![[-1,-1,-1,3],[-3,3], List.replicate 16 0 ++ [-3,3]] j

def strictLateFourLogNeg (j : Fin 3) : List K :=
  ![[-3,1,1,1],[-1,1], List.replicate 9 (-1) ++ List.replicate 9 1] j

theorem strictLateFourLog_length (j : Fin 3) :
    (strictLateFourLogPos (K:=K) j).length=(strictLateFourLogNeg (K:=K) j).length := by
  fin_cases j <;> rfl

theorem strictLateFourLog_length_bound (j : Fin 3) :
    (strictLateFourLogPos (K:=K) j).length≤18 := by
  fin_cases j <;> norm_num [strictLateFourLogPos]

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.strictTraceProduct_degree
#print axioms Conjectures.Erdos.P931.strictTraceProduct_coeff_zero
#print axioms Conjectures.Erdos.P931.strictTraceProduct_map
#print axioms Conjectures.Erdos.P931.strictLateFourLog_length
#print axioms Conjectures.Erdos.P931.strictLateFourLog_length_bound
