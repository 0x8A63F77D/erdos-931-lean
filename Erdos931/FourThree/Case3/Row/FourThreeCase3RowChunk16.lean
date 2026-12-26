module
public import Erdos931.FourThree.Case3.Row.FourThreeCase3RowSmoke

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3RowChunk16 : case3RowSlice 320 20 = true := case3PortSlice 320 20 (by decide)

end Conjectures.Erdos.P931.FourThree
