module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT11B6S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 3 0 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT11B6 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 3 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 3 0 11 (by decide +kernel) secondOpenT11B6S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT11B6
theorem secondOpenT11B7S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 3 1 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT11B7 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 3 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 3 1 1 (by decide +kernel) secondOpenT11B7S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT11B7
theorem secondOpenT11B8S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 4 0 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT11B8 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 4 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 4 0 7 (by decide +kernel) secondOpenT11B8S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT11B8
theorem secondOpenT11B9S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 5 0 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT11B9 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 5 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 5 0 4 (by decide +kernel) secondOpenT11B9S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT11B9
theorem secondOpenT11B10S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 6 0 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT11B10 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 6 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 6 0 2 (by decide +kernel) secondOpenT11B10S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT11B10
theorem secondOpenT11B11S0 : blockSlice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 7 0 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT11B11 : blockCheck secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 7 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨1, 0, 1, 2⟩ 7 0 1 (by decide +kernel) secondOpenT11B11S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT11B11

end Conjectures.Erdos.P931.JetThirdCore
