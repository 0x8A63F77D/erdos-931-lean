module
public import Erdos931.Triple.Jets.Fourth.Open.JetThirdFourthOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem fourthOpenT16B60S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 0 0 4 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B60 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 0 4 (by decide +kernel) fourthOpenT16B60S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B60
theorem fourthOpenT16B61S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 1 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B61 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 1 2 (by decide +kernel) fourthOpenT16B61S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B61
theorem fourthOpenT16B62S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 2 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B62 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 2 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 8 2 1 (by decide +kernel) fourthOpenT16B62S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B62
theorem fourthOpenT16B63S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 9 0 0 2 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B63 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 9 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 9 0 2 (by decide +kernel) fourthOpenT16B63S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B63
theorem fourthOpenT16B64S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 9 1 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B64 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 9 1 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 9 1 1 (by decide +kernel) fourthOpenT16B64S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B64
theorem fourthOpenT16B65S0 : blockSlice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 10 0 0 1 = true := Specialized.fourthOpen.fastProj (by decide) (by decide +kernel)
theorem fourthOpenT16B65 : blockCheck fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 10 0 = true :=
  blockCheck_of_slice fourthOpenCachedGroups ⟨1, 1, 1, 1⟩ 10 0 1 (by decide +kernel) fourthOpenT16B65S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.fourthOpenT16B65

end Conjectures.Erdos.P931.JetThirdCore
