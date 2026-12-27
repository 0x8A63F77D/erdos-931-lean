module
public import Erdos931.Integer.Parameters.K5L3D2.IntegerBernsteinK5L3D2BaseRowData

@[expose] public section

namespace Conjectures.Erdos.P931.IntegerBernsteinK5L3D2
open Matrix GeneralFirstOrder IntegerHomogeneousRows IntegerCommonProjective
open IntegerProjectiveRepresentatives IntegerProjectiveLeadingTest IntegerKernelLift
open IntegerOrdinarySmallChecks IntegerFastChecks IntegerMultiChecks IntegerBernsteinChecks
open scoped BigOperators
noncomputable section

local instance : Fact (Nat.Prime 1009) := ⟨Conjectures.Erdos.P931.IntegerKernelLift.prime1009⟩

private theorem deMeta_ok : deMeta.all (fun m => decide (m.t < 5)) = true := by decide +kernel
private theorem deMeta_len : deMeta.length = 468 := by decide +kernel
private theorem b5Meta_ok : b5Meta.all (fun p => decide (p.1 < 14 ∧ p.2.1 < 11 ∧ p.2.2 < 5)) = true := by decide +kernel
private theorem b5Meta_len : b5Meta.length = 302 := by decide +kernel
private theorem supp_meta_ok : (List.range 280).all (fun k => let p := b5Meta.getD k (0,0,0); decide (20 < 2 * p.2.1 + 4 * p.2.2)) = true := by decide +kernel
private theorem free_meta_ok : (List.range 22).all (fun f => let p := b5Meta.getD (280 + f) (0,0,0); let fc := freeL.getD f 0; let col := colsList.getD fc ⟨0,0,0,Nat.zero_le 13⟩; Nat.beq col.s p.1 && Nat.beq col.u (2 * p.2.1) && Nat.beq col.v (2 * p.2.2)) = true := by decide +kernel
private theorem de_comb_c0 : (List.range 120).all (fun r =>
  let m := deMeta.getD r ⟨0,0,0,[]⟩; let cb := deCombs.getD r []
  cb.all (fun p => let bs := specsList.getD p.1 ⟨0,0,0,0,0,0,0⟩; decide (p.1 < 468) && Nat.beq bs.i m.i && Nat.beq bs.r m.r_u && Nat.beq bs.t m.t) &&
  (List.range 14).all (fun s => Nat.beq ((cb.map fun p => p.2 * bScaledZModFast (specsList.getD p.1 ⟨0,0,0,0,0,0,0⟩) s).sum % 1009) (m.zrow.getD s 0 % 1009))) = true := by decide +kernel
private theorem de_comb_c1 : (List.range 120).all (fun off => let r := 120 + off
  let m := deMeta.getD r ⟨0,0,0,[]⟩; let cb := deCombs.getD r []
  cb.all (fun p => let bs := specsList.getD p.1 ⟨0,0,0,0,0,0,0⟩; decide (p.1 < 468) && Nat.beq bs.i m.i && Nat.beq bs.r m.r_u && Nat.beq bs.t m.t) &&
  (List.range 14).all (fun s => Nat.beq ((cb.map fun p => p.2 * bScaledZModFast (specsList.getD p.1 ⟨0,0,0,0,0,0,0⟩) s).sum % 1009) (m.zrow.getD s 0 % 1009))) = true := by decide +kernel
private theorem de_comb_c2 : (List.range 120).all (fun off => let r := 240 + off
  let m := deMeta.getD r ⟨0,0,0,[]⟩; let cb := deCombs.getD r []
  cb.all (fun p => let bs := specsList.getD p.1 ⟨0,0,0,0,0,0,0⟩; decide (p.1 < 468) && Nat.beq bs.i m.i && Nat.beq bs.r m.r_u && Nat.beq bs.t m.t) &&
  (List.range 14).all (fun s => Nat.beq ((cb.map fun p => p.2 * bScaledZModFast (specsList.getD p.1 ⟨0,0,0,0,0,0,0⟩) s).sum % 1009) (m.zrow.getD s 0 % 1009))) = true := by decide +kernel
private theorem de_comb_c3 : (List.range 108).all (fun off => let r := 360 + off
  let m := deMeta.getD r ⟨0,0,0,[]⟩; let cb := deCombs.getD r []
  cb.all (fun p => let bs := specsList.getD p.1 ⟨0,0,0,0,0,0,0⟩; decide (p.1 < 468) && Nat.beq bs.i m.i && Nat.beq bs.r m.r_u && Nat.beq bs.t m.t) &&
  (List.range 14).all (fun s => Nat.beq ((cb.map fun p => p.2 * bScaledZModFast (specsList.getD p.1 ⟨0,0,0,0,0,0,0⟩) s).sum % 1009) (m.zrow.getD s 0 % 1009))) = true := by decide +kernel
private theorem de_comb_ok (r : ℕ) (hr : r < 468) :
    let m := deMeta.getD r ⟨0,0,0,[]⟩; let cb := deCombs.getD r []
    (cb.all (fun p => let bs := specsList.getD p.1 ⟨0,0,0,0,0,0,0⟩; decide (p.1 < 468) && Nat.beq bs.i m.i && Nat.beq bs.r m.r_u && Nat.beq bs.t m.t) &&
     (List.range 14).all (fun s => Nat.beq ((cb.map fun p => p.2 * bScaledZMod (specsList.getD p.1 ⟨0,0,0,0,0,0,0⟩) s).sum % 1009) (m.zrow.getD s 0 % 1009))) = true := by
  have hf : (let m := deMeta.getD r ⟨0,0,0,[]⟩; let cb := deCombs.getD r [];
      cb.all (fun p => let bs := specsList.getD p.1 ⟨0,0,0,0,0,0,0⟩; decide (p.1 < 468) && Nat.beq bs.i m.i && Nat.beq bs.r m.r_u && Nat.beq bs.t m.t) &&
      (List.range 14).all (fun s => Nat.beq ((cb.map fun p => p.2 * bScaledZModFast (specsList.getD p.1 ⟨0,0,0,0,0,0,0⟩) s).sum % 1009) (m.zrow.getD s 0 % 1009))) = true := by
    by_cases h1 : r < 240
    · by_cases h0 : r < 120
      · exact List.all_eq_true.mp de_comb_c0 r (List.mem_range.mpr h0)
      · have h := List.all_eq_true.mp de_comb_c1 (r - 120) (List.mem_range.mpr (by omega)); simpa only [show 120 + (r - 120) = r by omega] using h
    · by_cases h2 : r < 360
      · have h := List.all_eq_true.mp de_comb_c2 (r - 240) (List.mem_range.mpr (by omega)); simpa only [show 240 + (r - 240) = r by omega] using h
      · have h := List.all_eq_true.mp de_comb_c3 (r - 360) (List.mem_range.mpr (by omega)); simpa only [show 360 + (r - 360) = r by omega] using h
  have ⟨hf1, hf2⟩ := (Bool.and_eq_true _ _).mp hf
  refine (Bool.and_eq_true _ _).mpr ⟨hf1, ?_⟩
  apply List.all_eq_true.mpr; intro s hs
  have hmap : ((deCombs.getD r []).map fun p => p.2 * bScaledZMod (specsList.getD p.1 ⟨0,0,0,0,0,0,0⟩) s) =
      ((deCombs.getD r []).map fun p => p.2 * bScaledZModFast (specsList.getD p.1 ⟨0,0,0,0,0,0,0⟩) s) := by
    apply List.map_congr_left; intro p hp
    have hpk := List.all_eq_true.mp hf1 p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpk
    have hlt : p.1 < 468 := hpk.1.1.1
    have hmem : specsList.getD p.1 ⟨0,0,0,0,0,0,0⟩ ∈ specsList := by rw [List.getD_eq_getElem _ _ (by rw [specsList_len]; exact hlt)]; exact List.getElem_mem _
    rw [bScaledZModFast_eq _ (specs_valid _ hmem) s]
  have hh := List.all_eq_true.mp hf2 s hs
  rwa [hmap]

theorem origMRow_props (r : ℕ) (hr : r < 770) : (origMRow r).length ≤ 256 ∧ ∀ p ∈ origMRow r, p.1 < 770 := by
  unfold origMRow
  by_cases h : r < 468
  · rw [ite_eq_left h]
    have hmem : deMeta.getD r ⟨0,0,0,[]⟩ ∈ deMeta := by rw [List.getD_eq_getElem _ _ (by rw [deMeta_len]; exact h)]; exact List.getElem_mem _
    have ht : (deMeta.getD r ⟨0,0,0,[]⟩).t < 5 := of_decide_eq_true (List.all_eq_true.mp deMeta_ok _ hmem)
    unfold makeDERow
    constructor
    · have hlen : ((List.range 14).flatMap fun s => let zs := (deMeta.getD r ⟨0,0,0,[]⟩).zrow.getD s 0 % 1009; if Nat.beq zs 0 then [] else (List.range 11).filterMap fun ui => let v := (tayMod5 (2 * ui) (deMeta.getD r ⟨0,0,0,[]⟩).i (deMeta.getD r ⟨0,0,0,[]⟩).r_u * zs) % 1009; if Nat.beq v 0 then none else some (liftIdx (deMeta.getD r ⟨0,0,0,[]⟩).t s ui, v)).length ≤ ((List.range 14).map fun _ => 11).sum := by
        rw [List.length_flatMap]; apply List.sum_le_sum; intro s _
        dsimp only; split_ifs
        · simp
        · exact (List.length_filterMap_le _ _).trans (by simp)
      exact hlen.trans (by decide)
    · intro p hp
      obtain ⟨s, hs, hp⟩ := List.mem_flatMap.mp hp
      have hs14 : s < 14 := List.mem_range.mp hs
      dsimp only at hp; split_ifs at hp
      · cases hp
      obtain ⟨ui, hui, hopt⟩ := List.mem_filterMap.mp hp
      have hu11 : ui < 11 := List.mem_range.mp hui
      simp at hopt; rw [← hopt.2]; exact liftIdx_lt ht hs14 hu11
  · rw [ite_eq_right h]
    have hmem : b5Meta.getD (r - 468) (0,0,0) ∈ b5Meta := by rw [List.getD_eq_getElem _ _ (by rw [b5Meta_len]; omega)]; exact List.getElem_mem _
    have hbp := of_decide_eq_true (List.all_eq_true.mp b5Meta_ok _ hmem)
    set p0 := b5Meta.getD (r - 468) (0,0,0)
    have hs14 : p0.1 < 14 := hbp.1
    have hu11 : p0.2.1 < 11 := hbp.2.1
    have hq5 : p0.2.2 < 5 := hbp.2.2
    unfold makeB5InvRow
    constructor
    · exact (List.length_filterMap_le _ _).trans (by rw [List.length_range]; omega)
    · intro p hp
      obtain ⟨t, htm, hopt⟩ := List.mem_filterMap.mp hp
      have ht5 : t < 5 := by have := List.mem_range.mp htm; omega
      by_cases hv : Nat.beq (b5InvMod p0.2.2 t) 0 = true
      · dsimp only at hopt; rw [hv] at hopt; cases hopt
      · dsimp only at hopt; rw [Bool.eq_false_iff.mpr hv] at hopt
        have heq : (liftIdx t p0.1 p0.2.1, b5InvMod p0.2.2 t) = p := Option.some.inj hopt
        rw [← heq]; exact liftIdx_lt ht5 hs14 hu11

theorem matM_mulVec_bernLift_zero (x : Fin 490 → ZMod 1009)
    (hx : reduceMat 1009 rowMatrix *ᵥ x = 0)
    (hfree : ∀ f : Fin 22, x (pivot (Sum.inr f)) = 0) : matM *ᵥ bernLift cols x = 0 := by
  ext r; change (∑ c : Fin 770, (evalSparseSum (origMRow r.val) c.val : ZMod 1009) * bernLift cols x c) = 0
  unfold origMRow
  by_cases h : r.val < 468
  · rw [ite_eq_left h]; dsimp only
    have hmem : deMeta.getD r.val ⟨0,0,0,[]⟩ ∈ deMeta := by rw [List.getD_eq_getElem _ _ (by rw [deMeta_len]; exact h)]; exact List.getElem_mem _
    have ht : (deMeta.getD r.val ⟨0,0,0,[]⟩).t < 5 := of_decide_eq_true (List.all_eq_true.mp deMeta_ok _ hmem)
    have hsum : (∑ c : Fin 770, (evalSparseSum (makeDERow (deMeta.getD r.val ⟨0,0,0,[]⟩).i (deMeta.getD r.val ⟨0,0,0,[]⟩).r_u (deMeta.getD r.val ⟨0,0,0,[]⟩).t (deMeta.getD r.val ⟨0,0,0,[]⟩).zrow) c.val : ZMod 1009) * bernLift cols x c) =
        ∑ s : Fin 14, ∑ ui : Fin 11, (tayMod5 (2 * ui.val) (deMeta.getD r.val ⟨0,0,0,[]⟩).i (deMeta.getD r.val ⟨0,0,0,[]⟩).r_u : ZMod 1009) * ((deMeta.getD r.val ⟨0,0,0,[]⟩).zrow.getD s.val 0 : ZMod 1009) * bernLift cols x ⟨liftIdx (deMeta.getD r.val ⟨0,0,0,[]⟩).t s.val ui.val, liftIdx_lt ht s.isLt ui.isLt⟩ := by
      simp_rw [evalSparseList_makeDERow _ _ _ ht]
      set t0 := (deMeta.getD r.val ⟨0,0,0,[]⟩).t
      let f (c : Fin 770) := (tayMod5 (2 * ((c.val % 154) % 11)) (deMeta.getD r.val ⟨0,0,0,[]⟩).i (deMeta.getD r.val ⟨0,0,0,[]⟩).r_u : ZMod 1009) * ((deMeta.getD r.val ⟨0,0,0,[]⟩).zrow.getD ((c.val % 154) / 11) 0 : ZMod 1009) * bernLift cols x c
      have hrew : (∑ c : Fin 770, (if c.val / 154 = t0 then (tayMod5 (2 * ((c.val % 154) % 11)) (deMeta.getD r.val ⟨0,0,0,[]⟩).i (deMeta.getD r.val ⟨0,0,0,[]⟩).r_u : ZMod 1009) * ((deMeta.getD r.val ⟨0,0,0,[]⟩).zrow.getD ((c.val % 154) / 11) 0 : ZMod 1009) else 0) * bernLift cols x c) = ∑ c : Fin 770, if c.val / 154 = t0 then f c else 0 := by
        apply Finset.sum_congr rfl; intro c _; split_ifs <;> simp [f]
      rw [hrew, ← Finset.sum_filter]
      have hprod : (∑ p : Fin 14 × Fin 11, f ⟨liftIdx t0 p.1.val p.2.val, liftIdx_lt ht p.1.isLt p.2.isLt⟩) = ∑ s : Fin 14, ∑ ui : Fin 11, f ⟨liftIdx t0 s.val ui.val, liftIdx_lt ht s.isLt ui.isLt⟩ := Fintype.sum_prod_type (fun p : Fin 14 × Fin 11 => f ⟨liftIdx t0 p.1.val p.2.val, liftIdx_lt ht p.1.isLt p.2.isLt⟩)
      have hnb : (∑ c ∈ Finset.univ.filter (fun c : Fin 770 => c.val / 154 = t0), f c) = ∑ p : Fin 14 × Fin 11, f ⟨liftIdx t0 p.1.val p.2.val, liftIdx_lt ht p.1.isLt p.2.isLt⟩ := by
        apply Finset.sum_bij (fun c _ => (⟨(c.val % 154) / 11, by omega⟩, ⟨(c.val % 154) % 11, by omega⟩))
        · intro c _; exact Finset.mem_univ _
        · intro c1 h1 c2 h2 he
          have h1t : c1.val / 154 = t0 := (Finset.mem_filter.mp h1).2
          have h2t : c2.val / 154 = t0 := (Finset.mem_filter.mp h2).2
          have hs := congrArg (fun p : Fin 14 × Fin 11 => p.1.val) he
          have hu := congrArg (fun p : Fin 14 × Fin 11 => p.2.val) he
          apply Fin.ext; dsimp at hs hu; omega
        · intro p _
          have hp1 := p.1.isLt; have hp2 := p.2.isLt
          refine ⟨⟨liftIdx t0 p.1.val p.2.val, liftIdx_lt ht hp1 hp2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [liftIdx]; omega⟩, ?_⟩
          apply Prod.ext <;> apply Fin.ext <;> dsimp only [liftIdx] <;> omega
        · intro c hc
          have hct : c.val / 154 = t0 := (Finset.mem_filter.mp hc).2
          have hceq : c = ⟨liftIdx t0 ((c.val % 154) / 11) ((c.val % 154) % 11), liftIdx_lt ht (by omega) (by omega)⟩ := by apply Fin.ext; dsimp only [liftIdx]; omega
          exact congrArg f hceq
      rw [hnb, hprod]; apply Finset.sum_congr rfl; intro s _; apply Finset.sum_congr rfl; intro ui _
      have hsL := s.isLt; have huL := ui.isLt
      have hd : (liftIdx t0 s.val ui.val % 154) / 11 = s.val ∧ (liftIdx t0 s.val ui.val % 154) % 11 = ui.val := by dsimp only [liftIdx]; omega
      simp only [f, hd.1, hd.2]; rfl
    have hck := (Bool.and_eq_true _ _).mp (de_comb_ok r.val h)
    rw [hsum]; exact deRow_zero_of_group_comb cols cols_par cols_ub rowMatrix specsList (fun _ _ => rfl) specs_t_lt specs_den_ne x hx _ _ _ ht _ _ hck.1 hck.2
  · rw [ite_eq_right h]; dsimp only
    have hmem : b5Meta.getD (r.val - 468) (0,0,0) ∈ b5Meta := by rw [List.getD_eq_getElem _ _ (by rw [b5Meta_len]; omega)]; exact List.getElem_mem _
    have hbp := of_decide_eq_true (List.all_eq_true.mp b5Meta_ok _ hmem)
    set s := (b5Meta.getD (r.val - 468) (0,0,0)).1
    set ui := (b5Meta.getD (r.val - 468) (0,0,0)).2.1
    set q := (b5Meta.getD (r.val - 468) (0,0,0)).2.2
    have hs14 : s < 14 := hbp.1; have hu11 : ui < 11 := hbp.2.1; have hq5 : q < 5 := hbp.2.2
    have hsum : (∑ c : Fin 770, (evalSparseSum (makeB5InvRow s ui q) c.val : ZMod 1009) * bernLift cols x c) = ∑ t : Fin 5, (b5InvMod q t.val : ZMod 1009) * bernLift cols x ⟨liftIdx t.val s ui, liftIdx_lt t.isLt hs14 hu11⟩ := by
      simp_rw [evalSparseList_makeB5InvRow s ui q hs14 hu11 hq5]
      have hrew : (∑ c : Fin 770, (if (c.val % 154) / 11 = s ∧ (c.val % 154) % 11 = ui then (b5InvMod q (c.val / 154) : ZMod 1009) else 0) * bernLift cols x c) = ∑ c : Fin 770, if (c.val % 154) / 11 = s ∧ (c.val % 154) % 11 = ui then (b5InvMod q (c.val / 154) : ZMod 1009) * bernLift cols x c else 0 := by
        apply Finset.sum_congr rfl; intro c _; simp only [ite_mul, zero_mul]
      rw [hrew, ← Finset.sum_filter]
      apply Finset.sum_bij (fun c _ => (⟨c.val / 154, by omega⟩ : Fin 5))
      · intro c _; exact Finset.mem_univ _
      · intro c1 h1 c2 h2 he
        have h1p := (Finset.mem_filter.mp h1).2
        have h2p := (Finset.mem_filter.mp h2).2
        have ht := congrArg Fin.val he; apply Fin.ext; dsimp at ht; omega
      · intro t _
        have htL := t.isLt
        exact ⟨⟨liftIdx t.val s ui, liftIdx_lt htL hs14 hu11⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [liftIdx]; omega⟩, Fin.ext (by dsimp only [liftIdx]; omega)⟩
      · intro c hc
        have hcp := (Finset.mem_filter.mp hc).2
        have hceq : c = ⟨liftIdx (c.val / 154) s ui, liftIdx_lt (by omega) hs14 hu11⟩ := by apply Fin.ext; dsimp only [liftIdx]; omega
        have hd : liftIdx (c.val / 154) s ui / 154 = c.val / 154 := by dsimp only [liftIdx]; omega
        conv_lhs => rw [hceq]
        rw [hd]
    rw [hsum, b5Inv_bernLift cols cols_par x s q ui hs14 hq5 hu11]
    by_cases hs : r.val - 468 < 280
    · have hgt : 20 < 2 * ui + 4 * q := of_decide_eq_true (List.all_eq_true.mp supp_meta_ok (r.val - 468) (List.mem_range.mpr hs))
      apply Finset.sum_eq_zero; intro j _; rw [ite_eq_right]; intro ⟨_, hv, hu⟩; have := cols_uv_le j; omega
    · let f : Fin 22 := ⟨r.val - 468 - 280, by omega⟩
      have hidx_eq : 280 + f.val = r.val - 468 := by dsimp [f]; omega
      have hf := List.all_eq_true.mp free_meta_ok f.val (List.mem_range.mpr f.isLt)
      simp only [Bool.and_eq_true, Nat.beq_eq, hidx_eq] at hf
      have hfl_len : freeL.length = 22 := by decide +kernel
      have hfc_lt : freeL.getD f.val 0 < 490 := by
        have hall : freeL.all (fun x => decide (x < 490)) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp hall _ (by rw [List.getD_eq_getElem _ _ (by rw [hfl_len]; exact f.isLt)]; exact List.getElem_mem _))
      have hp_eq := pivot_free_val f
      have hcolp : cols (pivot (Sum.inr f)) = colsList.getD (freeL.getD f.val 0) ⟨0,0,0,Nat.zero_le 13⟩ := by
        unfold cols; rw [hp_eq]
      apply Finset.sum_eq_zero; intro j _
      split_ifs with hcond
      · have hj : j = pivot (Sum.inr f) := by
          apply cols_eq_of_uvs j (pivot (Sum.inr f))
          · rw [hcolp, hf.1.2, hcond.2.2]
          · rw [hcolp, hf.2, hcond.2.1]
          · rw [hcolp, hf.1.1, hcond.1]
        rw [hj, hfree f]
      · rfl

end
end Conjectures.Erdos.P931.IntegerBernsteinK5L3D2
