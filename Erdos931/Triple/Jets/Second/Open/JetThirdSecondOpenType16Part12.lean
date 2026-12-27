module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT16B60S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 0 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B60 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 0 4 (by decide +kernel) secondOpenT16B60S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B60
theorem secondOpenT16B61S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 1 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B61 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 1 2 (by decide +kernel) secondOpenT16B61S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B61
theorem secondOpenT16B62S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 2 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B62 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 2 1 (by decide +kernel) secondOpenT16B62S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B62
theorem secondOpenT16B63S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 9 0 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B63 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 9 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 9 0 2 (by decide +kernel) secondOpenT16B63S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B63
theorem secondOpenT16B64S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 9 1 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B64 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 9 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 9 1 1 (by decide +kernel) secondOpenT16B64S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B64
theorem secondOpenT16B65S0 : blockSlice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 10 0 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT16B65 : blockCheck secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 10 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 1, 1, 1⟩ 10 0 1 (by decide +kernel) secondOpenT16B65S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT16B65

end Conjectures.Erdos.P931.JetThirdCore
