module
public import Erdos931.FourThree.First.Row.FourThreeFirstRowSmoke

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstRowChunk4 : firstRowSlice 404 101 = true := firstPortSlice 404 101 (by decide)

end Conjectures.Erdos.P931.FourThree
