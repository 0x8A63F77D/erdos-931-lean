module
public import Erdos931.FourThree.Case3.Row.FourThreeCase3RowSmoke

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3RowChunk5 : case3RowSlice 100 20 = true := case3PortSlice 100 20 (by decide)

end Conjectures.Erdos.P931.FourThree
