module
public import Erdos931.Geometry.FirstOrder.GeneralFirstOrderGeneratedK14L13A1D1B7D6Data

@[expose] public section

/-! Mechanically generated actual system 14+13: 1 to 7/6, 42 rows, 54 lower columns, deficit 0, 182 full raw Taylor rows.
Local exact checks: the original `needs` list is partitioned into 31 exhaustive chunks (sizes [6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 2]) and each chunk is kernel checked; fastCover_append merges them back to the original cover. The exact augmented reduction and modular matrix binding are checked row by row; all remaining packed fields, chosen columns, pole weights and full needs count are explicit. Every original constraint and witness is retained. -/
namespace Conjectures.Erdos.P931.GeneralFirstOrder.K14L13A1D1B7D6
open ProjectiveTransport Finset
noncomputable section

def coverChunk0 : List Need := (needs 14 13 3 1 1).take 6

def coverChunk1 : List Need := ((needs 14 13 3 1 1).drop 6).take 6

def coverChunk2 : List Need := ((needs 14 13 3 1 1).drop 12).take 6

def coverChunk3 : List Need := ((needs 14 13 3 1 1).drop 18).take 6

def coverChunk4 : List Need := ((needs 14 13 3 1 1).drop 24).take 6

def coverChunk5 : List Need := ((needs 14 13 3 1 1).drop 30).take 6

def coverChunk6 : List Need := ((needs 14 13 3 1 1).drop 36).take 6

def coverChunk7 : List Need := ((needs 14 13 3 1 1).drop 42).take 6

def coverChunk8 : List Need := ((needs 14 13 3 1 1).drop 48).take 6

def coverChunk9 : List Need := ((needs 14 13 3 1 1).drop 54).take 6

def coverChunk10 : List Need := ((needs 14 13 3 1 1).drop 60).take 6

def coverChunk11 : List Need := ((needs 14 13 3 1 1).drop 66).take 6

def coverChunk12 : List Need := ((needs 14 13 3 1 1).drop 72).take 6

def coverChunk13 : List Need := ((needs 14 13 3 1 1).drop 78).take 6

def coverChunk14 : List Need := ((needs 14 13 3 1 1).drop 84).take 6

def coverChunk15 : List Need := ((needs 14 13 3 1 1).drop 90).take 6

def coverChunk16 : List Need := ((needs 14 13 3 1 1).drop 96).take 6

def coverChunk17 : List Need := ((needs 14 13 3 1 1).drop 102).take 6

def coverChunk18 : List Need := ((needs 14 13 3 1 1).drop 108).take 6

def coverChunk19 : List Need := ((needs 14 13 3 1 1).drop 114).take 6

def coverChunk20 : List Need := ((needs 14 13 3 1 1).drop 120).take 6

def coverChunk21 : List Need := ((needs 14 13 3 1 1).drop 126).take 6

def coverChunk22 : List Need := ((needs 14 13 3 1 1).drop 132).take 6

def coverChunk23 : List Need := ((needs 14 13 3 1 1).drop 138).take 6

def coverChunk24 : List Need := ((needs 14 13 3 1 1).drop 144).take 6

def coverChunk25 : List Need := ((needs 14 13 3 1 1).drop 150).take 6

def coverChunk26 : List Need := ((needs 14 13 3 1 1).drop 156).take 6

def coverChunk27 : List Need := ((needs 14 13 3 1 1).drop 162).take 6

def coverChunk28 : List Need := ((needs 14 13 3 1 1).drop 168).take 6

def coverChunk29 : List Need := ((needs 14 13 3 1 1).drop 174).take 6

def coverChunk30 : List Need := (needs 14 13 3 1 1).drop 180

theorem coverChunk0_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk0 = true := by decide +kernel

theorem coverChunk1_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk1 = true := by decide +kernel

theorem coverChunk2_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk2 = true := by decide +kernel

theorem coverChunk3_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk3 = true := by decide +kernel

theorem coverChunk4_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk4 = true := by decide +kernel

theorem coverChunk5_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk5 = true := by decide +kernel

theorem coverChunk6_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk6 = true := by decide +kernel

theorem coverChunk7_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk7 = true := by decide +kernel

theorem coverChunk8_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk8 = true := by decide +kernel

theorem coverChunk9_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk9 = true := by decide +kernel

theorem coverChunk10_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk10 = true := by decide +kernel

theorem coverChunk11_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk11 = true := by decide +kernel

theorem coverChunk12_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk12 = true := by decide +kernel

theorem coverChunk13_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk13 = true := by decide +kernel

theorem coverChunk14_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk14 = true := by decide +kernel

theorem coverChunk15_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk15 = true := by decide +kernel

theorem coverChunk16_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk16 = true := by decide +kernel

theorem coverChunk17_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk17 = true := by decide +kernel

theorem coverChunk18_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk18 = true := by decide +kernel

theorem coverChunk19_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk19 = true := by decide +kernel

theorem coverChunk20_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk20 = true := by decide +kernel

theorem coverChunk21_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk21 = true := by decide +kernel

theorem coverChunk22_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk22 = true := by decide +kernel

theorem coverChunk23_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk23 = true := by decide +kernel

theorem coverChunk24_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk24 = true := by decide +kernel

theorem coverChunk25_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk25 = true := by decide +kernel

theorem coverChunk26_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk26 = true := by decide +kernel

theorem coverChunk27_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk27 = true := by decide +kernel

theorem coverChunk28_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk28 = true := by decide +kernel

theorem coverChunk29_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk29 = true := by decide +kernel

theorem coverChunk30_ok : fastCoverCheckRows 14 13 cols top U v cache coverChunk30 = true := by decide +kernel

theorem coverParts : needs 14 13 3 1 1 = coverChunk0 ++ coverChunk1 ++ coverChunk2 ++ coverChunk3 ++ coverChunk4 ++ coverChunk5 ++ coverChunk6 ++ coverChunk7 ++ coverChunk8 ++ coverChunk9 ++ coverChunk10 ++ coverChunk11 ++ coverChunk12 ++ coverChunk13 ++ coverChunk14 ++ coverChunk15 ++ coverChunk16 ++ coverChunk17 ++ coverChunk18 ++ coverChunk19 ++ coverChunk20 ++ coverChunk21 ++ coverChunk22 ++ coverChunk23 ++ coverChunk24 ++ coverChunk25 ++ coverChunk26 ++ coverChunk27 ++ coverChunk28 ++ coverChunk29 ++ coverChunk30 := by decide +kernel

theorem cover : fastCoverCheckRows 14 13 cols top U v cache (needs 14 13 3 1 1)=true := by
  rw [coverParts]
  exact fastCover_append 14 13 cols top U v cache _ _ (fastCover_append 14 13 cols top U v cache _ _ (fastCover_append 14 13 cols top U v cache _ _ (fastCover_append 14 13 cols top U v cache _ _ (fastCover_append 14 13 cols top U v cache _ _ (fastCover_append 14 13 cols top U v cache _ _ (fastCover_append 14 13 cols top U v cache _ _ (fastCover_append 14 13 cols top U v cache _ _ (fastCover_append 14 13 cols top U v cache _ _ (fastCover_append 14 13 cols top U v cache _ _ (fastCover_append 14 13 cols top U v cache _ _ (fastCover_append 14 13 cols top U v cache _ _ (fastCover_append 14 13 cols top U v cache _ _ (fastCover_append 14 13 cols top U v cache _ _ (fastCover_append 14 13 cols top U v cache _ _ (fastCover_append 14 13 cols top U v cache _ _ (fastCover_append 14 13 cols top U v cache _ _ (fastCover_append 14 13 cols top U v cache _ _ (fastCover_append 14 13 cols top U v cache _ _ (fastCover_append 14 13 cols top U v cache _ _ (fastCover_append 14 13 cols top U v cache _ _ (fastCover_append 14 13 cols top U v cache _ _ (fastCover_append 14 13 cols top U v cache _ _ (fastCover_append 14 13 cols top U v cache _ _ (fastCover_append 14 13 cols top U v cache _ _ (fastCover_append 14 13 cols top U v cache _ _ (fastCover_append 14 13 cols top U v cache _ _ (fastCover_append 14 13 cols top U v cache _ _ (fastCover_append 14 13 cols top U v cache _ _ (fastCover_append 14 13 cols top U v cache _ _ (coverChunk0_ok) coverChunk1_ok) coverChunk2_ok) coverChunk3_ok) coverChunk4_ok) coverChunk5_ok) coverChunk6_ok) coverChunk7_ok) coverChunk8_ok) coverChunk9_ok) coverChunk10_ok) coverChunk11_ok) coverChunk12_ok) coverChunk13_ok) coverChunk14_ok) coverChunk15_ok) coverChunk16_ok) coverChunk17_ok) coverChunk18_ok) coverChunk19_ok) coverChunk20_ok) coverChunk21_ok) coverChunk22_ok) coverChunk23_ok) coverChunk24_ok) coverChunk25_ok) coverChunk26_ok) coverChunk27_ok) coverChunk28_ok) coverChunk29_ok) coverChunk30_ok

theorem reductionRow (i : Fin 42) : reductionRowCheck U v keep red i = true := by
  fin_cases i <;> decide +kernel

theorem reduction : reductionCheck U v keep red=true := by
  unfold reductionCheck
  rw [List.all_eq_true]
  intro b hb
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hb
  rw [← hi]
  exact reductionRow i

theorem packed_ilen : I_rows.length = 42 := by decide +kernel
theorem packed_mlen : M_rows.length = 42 := by decide +kernel
theorem packed_iwidth : I_rows.all (fun r => decide (r.length ≤ 42)) = true := by decide +kernel
theorem packed_ibound : I_rows.all (fun r => r.all fun a => decide (a < 1009)) = true := by decide +kernel
theorem packed_mbound : M_rows.all (fun r => r.all fun a => decide (a < 1009)) = true := by decide +kernel
theorem packed_nooverflow : 42 * (1009 - 1) * (1009 - 1) < 1 <<< 30 := by decide +kernel
theorem packed_check : (List.range 42).all (fun i => checkIdentityRow 30 1009 42 i (packedLinComb (I_rows.getD i []) (M_rows.map (packLimbs 30)))) = true := by decide +kernel
theorem bindRow (i : Fin 42) :
    (List.ofFn (fun j : Fin 42 => decide
      ((M_rows.getD i.val []).getD j.val 0 =
        ((U (keep i) (chosen j)).emod (1009 : ℤ)).toNat))).all id = true := by
  fin_cases i <;> decide +kernel

theorem packed_bind : matrixBindCheck 1009 U keep chosen M_rows = true := by
  unfold matrixBindCheck
  rw [List.all_eq_true]
  intro b hb
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hb
  rw [← hi]
  exact bindRow i

theorem packed : PackedDataOK 1009 U keep chosen M_rows I_rows :=
  ⟨packed_ilen, packed_mlen, packed_iwidth, packed_ibound, packed_mbound,
   packed_nooverflow, packed_bind, packed_check⟩

theorem chosen_nodup : (List.ofFn chosen).Nodup := by decide +kernel

theorem weightCert : WeightCertificate 14 13 1 1 1 (7 / 6) cols top := by decide +kernel

theorem fullNeeds_count : (needs 14 13 3 1 1).length=182 := by decide +kernel

#print axioms cover
#print axioms reduction
#print axioms packed
#print axioms weightCert
#print axioms fullNeeds_count

end
end Conjectures.Erdos.P931.GeneralFirstOrder.K14L13A1D1B7D6
