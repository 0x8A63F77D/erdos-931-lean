module
public import Erdos931.FourThree.Case3.Row.FourThreeCase3RowSmoke

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3RowChunk51 : case3RowSlice 1020 20 = true := case3PortSlice 1020 20 (by decide)

end Conjectures.Erdos.P931.FourThree
