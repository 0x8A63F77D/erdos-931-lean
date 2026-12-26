module
public import Erdos931.FourThree.Case3.Row.FourThreeCase3RowSmoke

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3RowChunk21 : case3RowSlice 420 20 = true := case3PortSlice 420 20 (by decide)

end Conjectures.Erdos.P931.FourThree
