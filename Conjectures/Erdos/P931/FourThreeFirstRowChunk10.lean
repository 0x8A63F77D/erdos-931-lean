module
public import Conjectures.Erdos.P931.FourThreeFirstRowSmoke

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstRowChunk10 : firstRowSlice 1010 101 = true := firstPortSlice 1010 101 (by decide)

end Conjectures.Erdos.P931.FourThree
