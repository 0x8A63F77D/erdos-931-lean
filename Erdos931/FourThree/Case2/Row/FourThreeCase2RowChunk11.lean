module
public import Erdos931.FourThree.Case2.Row.FourThreeCase2RowSmoke

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2RowChunk11 : case2RowSlice 1111 101 = true := case2PortSlice 1111 101 (by decide)

end Conjectures.Erdos.P931.FourThree
