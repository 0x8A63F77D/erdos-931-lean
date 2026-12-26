module
public import Erdos931.FourThree.First.Row.FourThreeFirstRowSmoke

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstRowChunk5 : firstRowSlice 505 101 = true := firstPortSlice 505 101 (by decide)

end Conjectures.Erdos.P931.FourThree
