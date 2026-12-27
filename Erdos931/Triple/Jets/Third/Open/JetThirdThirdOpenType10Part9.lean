module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT10B27S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 1 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B27 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 1 11 (by decide +kernel) thirdOpenT10B27S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B27
theorem thirdOpenT10B28S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 2 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B28 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 2 4 (by decide +kernel) thirdOpenT10B28S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B28
theorem thirdOpenT10B29S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 3 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B29 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 5 3 1 (by decide +kernel) thirdOpenT10B29S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B29
theorem thirdOpenT10B30S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B30S12 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 0 12 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B30J16 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 0 0 16 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 0 0 12 4 thirdOpenT10B30S0 thirdOpenT10B30S12
theorem thirdOpenT10B30 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 0 16 (by decide +kernel) thirdOpenT10B30J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B30
theorem thirdOpenT10B31S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 1 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B31 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 1 7 (by decide +kernel) thirdOpenT10B31S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B31
theorem thirdOpenT10B32S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 2 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B32 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 6 2 2 (by decide +kernel) thirdOpenT10B32S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B32
theorem thirdOpenT10B33S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 0 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B33 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 0 11 (by decide +kernel) thirdOpenT10B33S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B33
theorem thirdOpenT10B34S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 1 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B34 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 1 4 (by decide +kernel) thirdOpenT10B34S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B34
theorem thirdOpenT10B35S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 2 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B35 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 7 2 1 (by decide +kernel) thirdOpenT10B35S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B35
theorem thirdOpenT10B36S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 8 0 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B36 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 8 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 8 0 7 (by decide +kernel) thirdOpenT10B36S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B36
theorem thirdOpenT10B37S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 8 1 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B37 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 8 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 8 1 2 (by decide +kernel) thirdOpenT10B37S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B37
theorem thirdOpenT10B38S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 9 0 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B38 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 9 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 9 0 4 (by decide +kernel) thirdOpenT10B38S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B38
theorem thirdOpenT10B39S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 9 1 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B39 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 9 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 9 1 1 (by decide +kernel) thirdOpenT10B39S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B39
theorem thirdOpenT10B40S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 10 0 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B40 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 10 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 10 0 2 (by decide +kernel) thirdOpenT10B40S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B40
theorem thirdOpenT10B41S0 : blockSlice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 11 0 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT10B41 : blockCheck thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 11 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 0, 1, 1⟩ 11 0 1 (by decide +kernel) thirdOpenT10B41S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT10B41

end Conjectures.Erdos.P931.JetThirdCore
