module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT16B34S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 4 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B34 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 4 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 4 7 (by decide +kernel) thirdOpenT16B34S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B34
theorem thirdOpenT16B35S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 5 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B35 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 5 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 5 4 (by decide +kernel) thirdOpenT16B35S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B35
theorem thirdOpenT16B36S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 6 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B36 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 6 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 6 2 (by decide +kernel) thirdOpenT16B36S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B36
theorem thirdOpenT16B37S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 7 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B37 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 7 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 3 7 1 (by decide +kernel) thirdOpenT16B37S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B37
theorem thirdOpenT16B38S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B38S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 0 12 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B38J23 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 0 0 23 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 0 0 12 11 thirdOpenT16B38S0 thirdOpenT16B38S12
theorem thirdOpenT16B38 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 0 23 (by decide +kernel) thirdOpenT16B38J23
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B38
theorem thirdOpenT16B39S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 1 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B39S12 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 1 12 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B39J16 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 1 0 16 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 1 0 12 4 thirdOpenT16B39S0 thirdOpenT16B39S12
theorem thirdOpenT16B39 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 1 16 (by decide +kernel) thirdOpenT16B39J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B39
theorem thirdOpenT16B40S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 2 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B40 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 2 11 (by decide +kernel) thirdOpenT16B40S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B40
theorem thirdOpenT16B41S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 3 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B41 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 3 7 (by decide +kernel) thirdOpenT16B41S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B41
theorem thirdOpenT16B42S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 4 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B42 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 4 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 4 4 (by decide +kernel) thirdOpenT16B42S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B42
theorem thirdOpenT16B43S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 5 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B43 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 5 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 5 2 (by decide +kernel) thirdOpenT16B43S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B43
theorem thirdOpenT16B44S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 6 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B44 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 6 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 4 6 1 (by decide +kernel) thirdOpenT16B44S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B44

end Conjectures.Erdos.P931.JetThirdCore
