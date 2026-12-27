module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT4B26S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 4 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B26 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 4 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 4 7 (by decide +kernel) thirdOpenT4B26S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B26
theorem thirdOpenT4B27S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 5 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B27 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 5 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 5 4 (by decide +kernel) thirdOpenT4B27S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B27
theorem thirdOpenT4B28S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 6 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B28 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 6 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 6 2 (by decide +kernel) thirdOpenT4B28S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B28
theorem thirdOpenT4B29S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 7 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B29 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 7 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 7 1 (by decide +kernel) thirdOpenT4B29S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B29
theorem thirdOpenT4B30S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 0 0 12 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B30S12 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 0 12 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B30J16 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 0 0 16 = true :=
  blockSlice_join thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 0 0 12 4 thirdOpenT4B30S0 thirdOpenT4B30S12
theorem thirdOpenT4B30 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 0 16 (by decide +kernel) thirdOpenT4B30J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B30
theorem thirdOpenT4B31S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 1 0 11 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B31 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 1 11 (by decide +kernel) thirdOpenT4B31S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B31
theorem thirdOpenT4B32S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 2 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B32 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 2 7 (by decide +kernel) thirdOpenT4B32S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B32
theorem thirdOpenT4B33S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 3 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B33 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 3 4 (by decide +kernel) thirdOpenT4B33S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B33
theorem thirdOpenT4B34S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 4 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B34 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 4 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 4 2 (by decide +kernel) thirdOpenT4B34S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B34
theorem thirdOpenT4B35S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 5 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B35 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 5 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 5 1 (by decide +kernel) thirdOpenT4B35S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B35
theorem thirdOpenT4B36S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 0 0 7 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B36 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 0 7 (by decide +kernel) thirdOpenT4B36S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B36
theorem thirdOpenT4B37S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 1 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B37 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 1 4 (by decide +kernel) thirdOpenT4B37S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B37
theorem thirdOpenT4B38S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 2 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B38 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 2 2 (by decide +kernel) thirdOpenT4B38S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B38
theorem thirdOpenT4B39S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 3 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B39 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 3 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 3 1 (by decide +kernel) thirdOpenT4B39S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B39
theorem thirdOpenT4B40S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 5 0 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B40 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 5 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 5 0 2 (by decide +kernel) thirdOpenT4B40S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B40
theorem thirdOpenT4B41S0 : blockSlice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 5 1 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT4B41 : blockCheck thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 5 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨0, 1, 1, 1⟩ 5 1 1 (by decide +kernel) thirdOpenT4B41S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT4B41

end Conjectures.Erdos.P931.JetThirdCore
