module
public import Erdos931.FourThree.Case3.Row.FourThreeCase3RowSmoke

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3RowChunk71 : case3RowSlice 1420 20 = true := case3PortSlice 1420 20 (by decide)

end Conjectures.Erdos.P931.FourThree
