module
public import Erdos931.FourThree.First.Row.FourThreeFirstRowSmoke

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstRowChunk3 : firstRowSlice 303 101 = true := firstPortSlice 303 101 (by decide)

end Conjectures.Erdos.P931.FourThree
