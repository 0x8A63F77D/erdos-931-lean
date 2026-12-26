module
public import Conjectures.Erdos.P931.FourThreeFirstRowSmoke

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstRowChunk6 : firstRowSlice 606 101 = true := firstPortSlice 606 101 (by decide)

end Conjectures.Erdos.P931.FourThree
