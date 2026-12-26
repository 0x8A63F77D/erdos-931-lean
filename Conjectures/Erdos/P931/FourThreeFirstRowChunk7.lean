module
public import Conjectures.Erdos.P931.FourThreeFirstRowSmoke

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem firstRowChunk7 : firstRowSlice 707 101 = true := firstPortSlice 707 101 (by decide)

end Conjectures.Erdos.P931.FourThree
