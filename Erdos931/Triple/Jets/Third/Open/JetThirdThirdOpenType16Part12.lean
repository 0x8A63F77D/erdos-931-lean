module
public import Erdos931.Triple.Jets.Third.Open.JetThirdThirdOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem thirdOpenT16B60S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 0 0 4 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B60 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 0 4 (by decide +kernel) thirdOpenT16B60S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B60
theorem thirdOpenT16B61S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 1 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B61 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 1 2 (by decide +kernel) thirdOpenT16B61S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B61
theorem thirdOpenT16B62S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 2 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B62 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 2 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 2 1 (by decide +kernel) thirdOpenT16B62S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B62
theorem thirdOpenT16B63S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 9 0 0 2 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B63 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 9 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 9 0 2 (by decide +kernel) thirdOpenT16B63S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B63
theorem thirdOpenT16B64S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 9 1 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B64 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 9 1 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 9 1 1 (by decide +kernel) thirdOpenT16B64S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B64
theorem thirdOpenT16B65S0 : blockSlice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 10 0 0 1 = true := Specialized.thirdOpen.fastProj (by decide) (by decide +kernel)
theorem thirdOpenT16B65 : blockCheck thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 10 0 = true :=
  blockCheck_of_slice thirdOpenCachedGroups ⟨1, 1, 1, 1⟩ 10 0 1 (by decide +kernel) thirdOpenT16B65S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.thirdOpenT16B65

end Conjectures.Erdos.P931.JetThirdCore
