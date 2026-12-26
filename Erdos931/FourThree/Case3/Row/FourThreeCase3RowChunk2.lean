module
public import Erdos931.FourThree.Case3.Row.FourThreeCase3RowSmoke

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3RowChunk2 : case3RowSlice 40 20 = true := case3PortSlice 40 20 (by decide)

end Conjectures.Erdos.P931.FourThree
