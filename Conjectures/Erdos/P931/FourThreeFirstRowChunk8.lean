module
public import Conjectures.Erdos.P931.FourThreeFirstRowSmoke

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstRowChunk8 : firstRowSlice 808 101 = true := firstPortSlice 808 101 (by decide)

end Conjectures.Erdos.P931.FourThree
