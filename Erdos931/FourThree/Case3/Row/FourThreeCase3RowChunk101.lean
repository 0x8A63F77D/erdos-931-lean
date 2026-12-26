module
public import Erdos931.FourThree.Case3.Row.FourThreeCase3RowSmoke

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case3RowChunk101 : case3RowSlice 2020 20 = true := case3PortSlice 2020 20 (by decide)

end Conjectures.Erdos.P931.FourThree
