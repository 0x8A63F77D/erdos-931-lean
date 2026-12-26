module
public import Conjectures.Erdos.P931.FourThreeCase2RowSmoke

@[expose] public section

namespace Conjectures.Erdos.P931.FourThree

theorem case2RowChunk12 : case2RowSlice 1212 14 = true := case2PortSlice 1212 14 (by decide)

end Conjectures.Erdos.P931.FourThree
