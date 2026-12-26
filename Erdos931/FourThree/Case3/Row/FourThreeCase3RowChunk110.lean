module
public import Erdos931.FourThree.Case3.Row.FourThreeCase3RowSmoke

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3RowChunk110 : case3RowSlice 2200 2 = true := case3PortSlice 2200 2 (by decide)

end Conjectures.Erdos.P931.FourThree
