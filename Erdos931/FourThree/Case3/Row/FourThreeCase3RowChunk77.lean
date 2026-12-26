module
public import Erdos931.FourThree.Case3.Row.FourThreeCase3RowSmoke

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3RowChunk77 : case3RowSlice 1540 20 = true := case3PortSlice 1540 20 (by decide)

end Conjectures.Erdos.P931.FourThree
