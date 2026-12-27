module
public import Erdos931.Triple.Jets.Second.Open.JetThirdSecondOpenCached
public import Erdos931.Triple.Jets.JetThirdBlockCheck

@[expose] public section
namespace Conjectures.Erdos.P931.JetThirdCore
theorem secondOpenT4B26S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 4 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B26 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 4 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 4 7 (by decide +kernel) secondOpenT4B26S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B26
theorem secondOpenT4B27S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 5 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B27 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 5 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 5 4 (by decide +kernel) secondOpenT4B27S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B27
theorem secondOpenT4B28S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 6 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B28 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 6 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 6 2 (by decide +kernel) secondOpenT4B28S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B28
theorem secondOpenT4B29S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 7 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B29 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 7 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 2 7 1 (by decide +kernel) secondOpenT4B29S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B29
theorem secondOpenT4B30S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 0 0 12 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B30S12 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 0 12 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B30J16 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 0 0 16 = true :=
  blockSlice_join secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 0 0 12 4 secondOpenT4B30S0 secondOpenT4B30S12
theorem secondOpenT4B30 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 0 16 (by decide +kernel) secondOpenT4B30J16
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B30
theorem secondOpenT4B31S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 1 0 11 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B31 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 1 11 (by decide +kernel) secondOpenT4B31S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B31
theorem secondOpenT4B32S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 2 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B32 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 2 7 (by decide +kernel) secondOpenT4B32S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B32
theorem secondOpenT4B33S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 3 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B33 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 3 4 (by decide +kernel) secondOpenT4B33S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B33
theorem secondOpenT4B34S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 4 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B34 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 4 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 4 2 (by decide +kernel) secondOpenT4B34S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B34
theorem secondOpenT4B35S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 5 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B35 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 5 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 3 5 1 (by decide +kernel) secondOpenT4B35S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B35
theorem secondOpenT4B36S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 0 0 7 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B36 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 0 7 (by decide +kernel) secondOpenT4B36S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B36
theorem secondOpenT4B37S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 1 0 4 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B37 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 1 4 (by decide +kernel) secondOpenT4B37S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B37
theorem secondOpenT4B38S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 2 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B38 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 2 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 2 2 (by decide +kernel) secondOpenT4B38S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B38
theorem secondOpenT4B39S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 3 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B39 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 3 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 4 3 1 (by decide +kernel) secondOpenT4B39S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B39
theorem secondOpenT4B40S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 5 0 0 2 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B40 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 5 0 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 5 0 2 (by decide +kernel) secondOpenT4B40S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B40
theorem secondOpenT4B41S0 : blockSlice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 5 1 0 1 = true := Specialized.secondOpen.fastProj (by decide) (by decide +kernel)
theorem secondOpenT4B41 : blockCheck secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 5 1 = true :=
  blockCheck_of_slice secondOpenCachedGroups ⟨0, 1, 1, 1⟩ 5 1 1 (by decide +kernel) secondOpenT4B41S0
#print axioms Conjectures.Erdos.P931.JetThirdCore.secondOpenT4B41

end Conjectures.Erdos.P931.JetThirdCore
