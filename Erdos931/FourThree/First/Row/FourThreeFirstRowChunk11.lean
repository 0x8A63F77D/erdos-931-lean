module
public import Erdos931.FourThree.First.Row.FourThreeFirstRowSmoke

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstRowChunk11 : firstRowSlice 1111 97 = true := firstPortSlice 1111 97 (by decide)

end Conjectures.Erdos.P931.FourThree
