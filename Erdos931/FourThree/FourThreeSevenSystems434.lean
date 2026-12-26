module
public import Erdos931.FourThree.FourThreeWitnessReindex
public import Erdos931.FourThree.First.Core.FourThreeFirstCase
public import Erdos931.FourThree.Case2.Core.FourThreeCase2Case
public import Erdos931.FourThree.Case3.Core.FourThreeCase3Case
public import Erdos931.FourThree.Case4.Core.FourThreeCase4Case
public import Erdos931.FourThree.Case5.Core.FourThreeCase5Case
public import Erdos931.FourThree.Case6.Core.FourThreeCase6Case
public import Erdos931.FourThree.Case7.Core.FourThreeCase7Case

@[expose] public section

noncomputable section
namespace Conjectures.Erdos.P931.FourThree
open ProjectiveTransport
variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

theorem fourThreeSevenSystems {M D : ℤ} (hM : 0 < M) (hMD : M < D) (hDM : D < 2 * M) :
    SevenSystems (K := K) M D where
  first hd :=
    actualWitness_of_fin M D 15 2 4 firstLowList.length Finset.univ
      firstFieldWeight firstLowCol firstTop
      (by decide) firstTopParity.2.2.2
      (firstJets_of_normalized firstNormalizedRows_sliced)
      (firstAdmissible M D hMD hd)
  second hd :=
    actualWitness_of_fin M D 16 3 4 case2LowList.length Finset.univ
      case2FieldWeight case2LowCol case2Top
      (by decide) case2TopParity.2.2.2
      (case2Jets_of_normalized case2NormalizedRows_sliced)
      (case2Admissible M D hM hd)
  third hl hr :=
    actualWitness_of_fin M D 20 4 5 case3LowList.length Finset.univ
      case3FieldWeight case3LowCol case3Top
      (by decide) case3TopParity.2.2.2
      (case3Jets_of_normalized case3NormalizedRows_sliced)
      (case3Admissible M D hl hr)
  fourth hd :=
    actualWitness_of_fin M D 21 5 4 case4LowList.length Finset.univ
      case4FieldWeight case4LowCol case4Top
      (by decide) case4TopParity.2.2.2
      (case4Jets_of_normalized case4NormalizedRows_sliced)
      (case4Admissible M D hM hd)
  fifth hl hr :=
    actualWitness_of_fin M D 18 4 3 case5LowList.length Finset.univ
      case5FieldWeight case5LowCol case5Top
      (by decide) case5TopParity.2.2.2
      (case5Jets_of_normalized case5NormalizedRows_sliced)
      (case5Admissible M D hl hr)
  sixth hd :=
    actualWitness_of_fin M D 19 6 3 case6LowList.length Finset.univ
      case6FieldWeight case6LowCol case6Top
      (by decide) case6TopParity.2.2.2
      (case6Jets_of_normalized case6NormalizedRows_sliced)
      (case6Admissible M D hM hd)
  seventh hl :=
    actualWitness_of_fin M D 21 6 3 case7LowList.length Finset.univ
      case7FieldWeight case7LowCol case7Top
      (by decide) case7TopParity.2.2.2
      (case7Jets_of_normalized case7NormalizedRows_sliced)
      (case7Admissible M D hl hDM)

theorem fourThreeAssemblyInput :
    ∀ M D : ℤ, 0 < M → M < D → D < 2 * M → SevenSystems (K := K) M D :=
  fun _ _ hM hMD hDM => fourThreeSevenSystems hM hMD hDM

#print axioms fourThreeSevenSystems
#print axioms fourThreeAssemblyInput
end Conjectures.Erdos.P931.FourThree
