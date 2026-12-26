module
public import Erdos931.FourThree.Case3.Row.FourThreeCase3RowSmoke

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3RowChunk100 : case3RowSlice 2000 20 = true := case3PortSlice 2000 20 (by decide)

end Conjectures.Erdos.P931.FourThree
