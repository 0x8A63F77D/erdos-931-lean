module
public import Erdos931.Geometry.Comparable.ComparableTraceMass

public section
noncomputable section
namespace Conjectures.Erdos.P931
open Polynomial
open scoped BigOperators

/-- From the unique incomplete extreme label, the remaining k−1
complete early labels have width k−2. -/
theorem comparable_inverse_slope_lower (p g : ℂ[X]) (k : ℕ)
    (hp : 0<p.natDegree) (hdeg : g.natDegree=p.natDegree) (hk : 3≤k)
    (hb : (comparableIntervalMarks p k \ comparableIntervalMarks g k).card≤1)
    (hhole : ¬comparableComplete p g k 0 ∨ ¬comparableComplete p g k (k-1))
    (c : ℝ) (hc : 1<c) (hcE : g.leadingCoeff/p.leadingCoeff=(c:ℂ)) :
    ((k:ℝ)-2)/((k:ℝ)-1)≤c⁻¹ := by
  have hc' : (g.leadingCoeff/p.leadingCoeff).re=c := by rw [hcE,Complex.ofReal_re]
  have hw : c*((k:ℝ)-2)≤(k:ℝ)-1 := by
    rcases hhole with h0|h1
    · have h := comparable_only_one_incomplete p g hp k k 0 (by omega) hb h0
      have e := comparable_complete_label_width p g hp hdeg k 1 (k-1)
        (h 1 (by omega) (by omega)) (h (k-1) (by omega) (by omega))
      rw [hc',Nat.cast_one,Nat.cast_sub (by omega : 1≤k),Nat.cast_one] at e
      convert e using 1; ring
    · have h := comparable_only_one_incomplete p g hp k k (k-1) (by omega) hb h1
      have e := comparable_complete_label_width p g hp hdeg k 0 (k-2)
        (h 0 (by omega) (by omega)) (h (k-2) (by omega) (by omega))
      simpa [hc',Nat.cast_sub (by omega : 2≤k)] using e
  have hf : 0<(k:ℝ)-1 := by
    have h : (1:ℝ)<k := by exact_mod_cast (show 1<k by omega)
    linarith
  apply (div_le_iff₀ hf).mpr
  calc
    (k:ℝ)-2 = c⁻¹*(c*((k:ℝ)-2)) := by field_simp
    _ ≤ c⁻¹*((k:ℝ)-1) := mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr (by linarith))

/-- The first five terms already exceed 3 for every admissible
inverse slope in the k≥5 branch. -/
theorem comparable_geometric_five_gt (k : ℕ) (hk : 5≤k) (s : ℝ)
    (hs : ((k:ℝ)-2)/((k:ℝ)-1)≤s) :
    3<∑ r : Fin k,s^r.val := by
  have hk' : (5:ℝ)≤k := by exact_mod_cast hk
  have hd : 0<(k:ℝ)-1 := by linarith
  have h34 : (3:ℝ)/4≤s := (show (3:ℝ)/4≤((k:ℝ)-2)/((k:ℝ)-1) from
    (le_div_iff₀ hd).mpr (by linarith)).trans hs
  have hp : 0≤s := by linarith
  rw [Fin.sum_univ_eq_sum_range (fun r : ℕ=>s^r)]
  have hsum : ∑ r∈Finset.range 5,(3/4:ℝ)^r≤∑ r∈Finset.range 5,s^r :=
    Finset.sum_le_sum (fun r _=>pow_le_pow_left₀ (by norm_num) h34 _)
  have hsub : (∑ r∈Finset.range 5,s^r)≤∑ r∈Finset.range k,s^r :=
    Finset.sum_le_sum_of_subset_of_nonneg ((fun j hj=>Finset.mem_range.mpr ((Finset.mem_range.mp hj).trans_le hk))) (fun _ _ _=>pow_nonneg hp _)
  have hbase : (3:ℝ)<∑ r∈Finset.range 5,(3/4:ℝ)^r := by norm_num [Finset.sum_range_succ]
  exact hbase.trans_le (hsum.trans hsub)

/-- Full single-pole k≥5 exceptional branch exclusion by the actual
diagonal mass, with no finite enumeration of map degree. -/
theorem comparable_singlePole_long_no_extra (p g : ℂ[X]) (k : ℕ)
    (hp : 0<p.natDegree) (hdeg : g.natDegree=p.natDegree) (hk : 5≤k)
    (hsub : comparableIntervalMarks g k⊆comparableIntervalMarks p k)
    (hb : (comparableIntervalMarks p k \ comparableIntervalMarks g k).card≤1)
    (hhole : ¬comparableComplete p g k 0 ∨ ¬comparableComplete p g k (k-1))
    (c : ℝ) (hc : 1<c) (hcE : g.leadingCoeff/p.leadingCoeff=(c:ℂ)) : False := by
  classical
  have hg : 0<g.natDegree := by omega
  let I := (Finset.range k).image (fun j : ℕ=>(j:ℂ))
  obtain ⟨a,ha,hshare⟩ := comparable_uncentered_unique_exclusive p g hp hg k (by omega) hsub hb hhole
  have hI : 0<I.card := by dsimp only [I]; rw [Finset.card_image_of_injective _ Nat.cast_injective,Finset.card_range]; omega
  have hu := comparable_diagonal_mass_lt I p g a hp hdeg.symm hI ha hshare
  have hs : p.leadingCoeff/g.leadingCoeff=(↑(c⁻¹):ℂ) := by
    calc
      _ = (g.leadingCoeff/p.leadingCoeff)⁻¹ := inv_div _ _ |>.symm
      _ = _ := by rw [hcE]; simp
  have ht := comparable_diagonal_trace_formula p g k hp hg (by omega) hdeg.symm hsub c⁻¹ hs
  have hl := comparable_inverse_slope_lower p g k hp hdeg (by omega) hb hhole c hc hcE
  have hgt := comparable_geometric_five_gt k hk c⁻¹ hl
  have huR : (comparableDiagonalMass I p g:ℝ)<3*(p.natDegree:ℝ) := by exact_mod_cast hu
  have hm : 0<(p.natDegree:ℝ) := by exact_mod_cast hp
  have H := mul_lt_mul_of_pos_left hgt hm
  change (comparableDiagonalMass I p g:ℝ)=_ at ht
  rw [hdeg] at ht
  rw [← ht] at H
  linarith

end Conjectures.Erdos.P931
#print axioms Conjectures.Erdos.P931.comparable_inverse_slope_lower
#print axioms Conjectures.Erdos.P931.comparable_geometric_five_gt
#print axioms Conjectures.Erdos.P931.comparable_singlePole_long_no_extra
