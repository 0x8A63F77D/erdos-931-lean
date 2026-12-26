module
public import Conjectures.Erdos.P931.FourThreeFirstRowSmoke

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstRowChunk9 : firstRowSlice 909 101 = true := firstPortSlice 909 101 (by decide)

end Conjectures.Erdos.P931.FourThree
