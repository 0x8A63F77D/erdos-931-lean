module
public import Conjectures.Erdos.P931.FourThreeFirstRowSmoke

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstRowChunk1 : firstRowSlice 101 101 = true := firstPortSlice 101 101 (by decide)

end Conjectures.Erdos.P931.FourThree
