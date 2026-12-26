module
public import Erdos931.FourThree.Case2.Row.FourThreeCase2RowSmoke

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2RowChunk2 : case2RowSlice 202 101 = true := case2PortSlice 202 101 (by decide)

end Conjectures.Erdos.P931.FourThree
