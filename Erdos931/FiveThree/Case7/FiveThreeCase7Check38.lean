module
public import Erdos931.FiveThree.FiveThreePackedChecks
public import Erdos931.FiveThree.Case7.FiveThreeCase7NAll

@[expose] public section
namespace Conjectures.Erdos.P931

def case7MRow_1326 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1326_bind : case7MRow_1326 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1326 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1326_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1326 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1326_ok : checkLimbsB 32 4294967296 1009 1601 1326 0 (spComb 0 case7MRow_1326 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1327 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1327_bind : case7MRow_1327 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1327 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1327_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1327 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1327_ok : checkLimbsB 32 4294967296 1009 1601 1327 0 (spComb 0 case7MRow_1327 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1328 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1328_bind : case7MRow_1328 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1328 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1328_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1328 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1328_ok : checkLimbsB 32 4294967296 1009 1601 1328 0 (spComb 0 case7MRow_1328 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1329 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1329_bind : case7MRow_1329 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1329 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1329_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1329 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1329_ok : checkLimbsB 32 4294967296 1009 1601 1329 0 (spComb 0 case7MRow_1329 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1330 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1330_bind : case7MRow_1330 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1330 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1330_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1330 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1330_ok : checkLimbsB 32 4294967296 1009 1601 1330 0 (spComb 0 case7MRow_1330 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1331 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1331_bind : case7MRow_1331 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1331 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1331_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1331 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1331_ok : checkLimbsB 32 4294967296 1009 1601 1331 0 (spComb 0 case7MRow_1331 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1332 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1332_bind : case7MRow_1332 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1332 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1332_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1332 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1332_ok : checkLimbsB 32 4294967296 1009 1601 1332 0 (spComb 0 case7MRow_1332 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1333 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1333_bind : case7MRow_1333 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1333 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1333_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1333 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1333_ok : checkLimbsB 32 4294967296 1009 1601 1333 0 (spComb 0 case7MRow_1333 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1334 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1334_bind : case7MRow_1334 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1334 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1334_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1334 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1334_ok : checkLimbsB 32 4294967296 1009 1601 1334 0 (spComb 0 case7MRow_1334 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1335 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1335_bind : case7MRow_1335 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1335 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1335_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1335 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1335_ok : checkLimbsB 32 4294967296 1009 1601 1335 0 (spComb 0 case7MRow_1335 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1336 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1336_bind : case7MRow_1336 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1336 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1336_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1336 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1336_ok : checkLimbsB 32 4294967296 1009 1601 1336 0 (spComb 0 case7MRow_1336 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1337 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1337_bind : case7MRow_1337 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1337 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1337_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1337 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1337_ok : checkLimbsB 32 4294967296 1009 1601 1337 0 (spComb 0 case7MRow_1337 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1338 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1338_bind : case7MRow_1338 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1338 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1338_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1338 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1338_ok : checkLimbsB 32 4294967296 1009 1601 1338 0 (spComb 0 case7MRow_1338 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1339 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1339_bind : case7MRow_1339 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1339 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1339_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1339 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1339_ok : checkLimbsB 32 4294967296 1009 1601 1339 0 (spComb 0 case7MRow_1339 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1340 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1340_bind : case7MRow_1340 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1340 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1340_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1340 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1340_ok : checkLimbsB 32 4294967296 1009 1601 1340 0 (spComb 0 case7MRow_1340 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1341 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1341_bind : case7MRow_1341 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1341 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1341_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1341 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1341_ok : checkLimbsB 32 4294967296 1009 1601 1341 0 (spComb 0 case7MRow_1341 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1342 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1342_bind : case7MRow_1342 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1342 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1342_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1342 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1342_ok : checkLimbsB 32 4294967296 1009 1601 1342 0 (spComb 0 case7MRow_1342 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1343 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1343_bind : case7MRow_1343 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1343 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1343_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1343 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1343_ok : checkLimbsB 32 4294967296 1009 1601 1343 0 (spComb 0 case7MRow_1343 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1344 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1344_bind : case7MRow_1344 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1344 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1344_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1344 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1344_ok : checkLimbsB 32 4294967296 1009 1601 1344 0 (spComb 0 case7MRow_1344 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1345 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1345_bind : case7MRow_1345 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1345 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1345_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1345 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1345_ok : checkLimbsB 32 4294967296 1009 1601 1345 0 (spComb 0 case7MRow_1345 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1346 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1346_bind : case7MRow_1346 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1346 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1346_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1346 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1346_ok : checkLimbsB 32 4294967296 1009 1601 1346 0 (spComb 0 case7MRow_1346 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1347 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1347_bind : case7MRow_1347 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1347 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1347_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1347 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1347_ok : checkLimbsB 32 4294967296 1009 1601 1347 0 (spComb 0 case7MRow_1347 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1348 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1348_bind : case7MRow_1348 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1348 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1348_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1348 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1348_ok : checkLimbsB 32 4294967296 1009 1601 1348 0 (spComb 0 case7MRow_1348 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1349 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1349_bind : case7MRow_1349 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1349 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1349_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1349 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1349_ok : checkLimbsB 32 4294967296 1009 1601 1349 0 (spComb 0 case7MRow_1349 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1350 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1350_bind : case7MRow_1350 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1350 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1350_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1350 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1350_ok : checkLimbsB 32 4294967296 1009 1601 1350 0 (spComb 0 case7MRow_1350 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1351 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1351_bind : case7MRow_1351 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1351 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1351_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1351 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1351_ok : checkLimbsB 32 4294967296 1009 1601 1351 0 (spComb 0 case7MRow_1351 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1352 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1352_bind : case7MRow_1352 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1352 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1352_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1352 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1352_ok : checkLimbsB 32 4294967296 1009 1601 1352 0 (spComb 0 case7MRow_1352 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1353 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1353_bind : case7MRow_1353 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1353 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1353_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1353 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1353_ok : checkLimbsB 32 4294967296 1009 1601 1353 0 (spComb 0 case7MRow_1353 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1354 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1354_bind : case7MRow_1354 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1354 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1354_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1354 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1354_ok : checkLimbsB 32 4294967296 1009 1601 1354 0 (spComb 0 case7MRow_1354 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1355 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1355_bind : case7MRow_1355 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1355 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1355_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1355 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1355_ok : checkLimbsB 32 4294967296 1009 1601 1355 0 (spComb 0 case7MRow_1355 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1356 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1356_bind : case7MRow_1356 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1356 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1356_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1356 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1356_ok : checkLimbsB 32 4294967296 1009 1601 1356 0 (spComb 0 case7MRow_1356 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1357 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1357_bind : case7MRow_1357 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1357 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1357_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1357 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1357_ok : checkLimbsB 32 4294967296 1009 1601 1357 0 (spComb 0 case7MRow_1357 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1358 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1358_bind : case7MRow_1358 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1358 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1358_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1358 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1358_ok : checkLimbsB 32 4294967296 1009 1601 1358 0 (spComb 0 case7MRow_1358 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1359 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1359_bind : case7MRow_1359 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1359 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1359_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1359 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1359_ok : checkLimbsB 32 4294967296 1009 1601 1359 0 (spComb 0 case7MRow_1359 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1360 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1360_bind : case7MRow_1360 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1360 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1360_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1360 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1360_ok : checkLimbsB 32 4294967296 1009 1601 1360 0 (spComb 0 case7MRow_1360 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1361 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1361_bind : case7MRow_1361 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1361 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1361_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1361 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1361_ok : checkLimbsB 32 4294967296 1009 1601 1361 0 (spComb 0 case7MRow_1361 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRow_1362 : List ℕ := case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩))
theorem case7MRow_1362_bind : case7MRow_1362 = case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD 1362 ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := rfl
theorem case7NBound_1362_ok : checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD 1362 0) = true := Packed53.bound_at case7InverseBounds case7NPacked_length (by decide)
theorem case7Row_1362_ok : checkLimbsB 32 4294967296 1009 1601 1362 0 (spComb 0 case7MRow_1362 case7NPacked) = true := case7Product (by decide +kernel)

def case7MRows_38 : List (List ℕ) := [
  case7MRow_1326, case7MRow_1327, case7MRow_1328, case7MRow_1329, case7MRow_1330, case7MRow_1331, case7MRow_1332, case7MRow_1333,
  case7MRow_1334, case7MRow_1335, case7MRow_1336, case7MRow_1337, case7MRow_1338, case7MRow_1339, case7MRow_1340, case7MRow_1341,
  case7MRow_1342, case7MRow_1343, case7MRow_1344, case7MRow_1345, case7MRow_1346, case7MRow_1347, case7MRow_1348, case7MRow_1349,
  case7MRow_1350, case7MRow_1351, case7MRow_1352, case7MRow_1353, case7MRow_1354, case7MRow_1355, case7MRow_1356, case7MRow_1357,
  case7MRow_1358, case7MRow_1359, case7MRow_1360, case7MRow_1361, case7MRow_1362
]
theorem case7MRows_38_len : case7MRows_38.length = 37 := by simp only [case7MRows_38, List.length_cons, List.length_nil]

theorem case7NBound_c38 (i : ℕ) (h1 : 1326 ≤ i) (h2 : i < 1363) :
    checkLimbBoundB 32 4294967296 1009 1601 (case7NPacked.getD i 0) = true := by
  revert i
  exact (Packed53.rangeSplit 1344
    (Packed53.rangeSplit 1335
      (Packed53.rangeSplit 1330
        (Packed53.rangeSplit 1328
          (Packed53.rangeSplit 1327
            (Packed53.rangeOne case7NBound_1326_ok)
            (Packed53.rangeOne case7NBound_1327_ok))
          (Packed53.rangeSplit 1329
            (Packed53.rangeOne case7NBound_1328_ok)
            (Packed53.rangeOne case7NBound_1329_ok)))
        (Packed53.rangeSplit 1332
          (Packed53.rangeSplit 1331
            (Packed53.rangeOne case7NBound_1330_ok)
            (Packed53.rangeOne case7NBound_1331_ok))
          (Packed53.rangeSplit 1333
            (Packed53.rangeOne case7NBound_1332_ok)
            (Packed53.rangeSplit 1334
              (Packed53.rangeOne case7NBound_1333_ok)
              (Packed53.rangeOne case7NBound_1334_ok)))))
      (Packed53.rangeSplit 1339
        (Packed53.rangeSplit 1337
          (Packed53.rangeSplit 1336
            (Packed53.rangeOne case7NBound_1335_ok)
            (Packed53.rangeOne case7NBound_1336_ok))
          (Packed53.rangeSplit 1338
            (Packed53.rangeOne case7NBound_1337_ok)
            (Packed53.rangeOne case7NBound_1338_ok)))
        (Packed53.rangeSplit 1341
          (Packed53.rangeSplit 1340
            (Packed53.rangeOne case7NBound_1339_ok)
            (Packed53.rangeOne case7NBound_1340_ok))
          (Packed53.rangeSplit 1342
            (Packed53.rangeOne case7NBound_1341_ok)
            (Packed53.rangeSplit 1343
              (Packed53.rangeOne case7NBound_1342_ok)
              (Packed53.rangeOne case7NBound_1343_ok))))))
    (Packed53.rangeSplit 1353
      (Packed53.rangeSplit 1348
        (Packed53.rangeSplit 1346
          (Packed53.rangeSplit 1345
            (Packed53.rangeOne case7NBound_1344_ok)
            (Packed53.rangeOne case7NBound_1345_ok))
          (Packed53.rangeSplit 1347
            (Packed53.rangeOne case7NBound_1346_ok)
            (Packed53.rangeOne case7NBound_1347_ok)))
        (Packed53.rangeSplit 1350
          (Packed53.rangeSplit 1349
            (Packed53.rangeOne case7NBound_1348_ok)
            (Packed53.rangeOne case7NBound_1349_ok))
          (Packed53.rangeSplit 1351
            (Packed53.rangeOne case7NBound_1350_ok)
            (Packed53.rangeSplit 1352
              (Packed53.rangeOne case7NBound_1351_ok)
              (Packed53.rangeOne case7NBound_1352_ok)))))
      (Packed53.rangeSplit 1358
        (Packed53.rangeSplit 1355
          (Packed53.rangeSplit 1354
            (Packed53.rangeOne case7NBound_1353_ok)
            (Packed53.rangeOne case7NBound_1354_ok))
          (Packed53.rangeSplit 1356
            (Packed53.rangeOne case7NBound_1355_ok)
            (Packed53.rangeSplit 1357
              (Packed53.rangeOne case7NBound_1356_ok)
              (Packed53.rangeOne case7NBound_1357_ok))))
        (Packed53.rangeSplit 1360
          (Packed53.rangeSplit 1359
            (Packed53.rangeOne case7NBound_1358_ok)
            (Packed53.rangeOne case7NBound_1359_ok))
          (Packed53.rangeSplit 1361
            (Packed53.rangeOne case7NBound_1360_ok)
            (Packed53.rangeSplit 1362
              (Packed53.rangeOne case7NBound_1361_ok)
              (Packed53.rangeOne case7NBound_1362_ok)))))))

theorem case7MRow_bind_c38 (i : ℕ) (h1 : 1326 ≤ i) (h2 : i < 1363) :
    case7MRows_38.getD (i - 1326) [] =
      case7PivLow.map (entryMod53 1009 21 7 (case7Rows.getD i ⟨0, 0, 0, false, 1, 1, 0, 1, 0⟩)) := by
  revert i
  exact (Packed53.rangeSplit 1344
    (Packed53.rangeSplit 1335
      (Packed53.rangeSplit 1330
        (Packed53.rangeSplit 1328
          (Packed53.rangeSplit 1327
            (Packed53.rangeOne case7MRow_1326_bind)
            (Packed53.rangeOne case7MRow_1327_bind))
          (Packed53.rangeSplit 1329
            (Packed53.rangeOne case7MRow_1328_bind)
            (Packed53.rangeOne case7MRow_1329_bind)))
        (Packed53.rangeSplit 1332
          (Packed53.rangeSplit 1331
            (Packed53.rangeOne case7MRow_1330_bind)
            (Packed53.rangeOne case7MRow_1331_bind))
          (Packed53.rangeSplit 1333
            (Packed53.rangeOne case7MRow_1332_bind)
            (Packed53.rangeSplit 1334
              (Packed53.rangeOne case7MRow_1333_bind)
              (Packed53.rangeOne case7MRow_1334_bind)))))
      (Packed53.rangeSplit 1339
        (Packed53.rangeSplit 1337
          (Packed53.rangeSplit 1336
            (Packed53.rangeOne case7MRow_1335_bind)
            (Packed53.rangeOne case7MRow_1336_bind))
          (Packed53.rangeSplit 1338
            (Packed53.rangeOne case7MRow_1337_bind)
            (Packed53.rangeOne case7MRow_1338_bind)))
        (Packed53.rangeSplit 1341
          (Packed53.rangeSplit 1340
            (Packed53.rangeOne case7MRow_1339_bind)
            (Packed53.rangeOne case7MRow_1340_bind))
          (Packed53.rangeSplit 1342
            (Packed53.rangeOne case7MRow_1341_bind)
            (Packed53.rangeSplit 1343
              (Packed53.rangeOne case7MRow_1342_bind)
              (Packed53.rangeOne case7MRow_1343_bind))))))
    (Packed53.rangeSplit 1353
      (Packed53.rangeSplit 1348
        (Packed53.rangeSplit 1346
          (Packed53.rangeSplit 1345
            (Packed53.rangeOne case7MRow_1344_bind)
            (Packed53.rangeOne case7MRow_1345_bind))
          (Packed53.rangeSplit 1347
            (Packed53.rangeOne case7MRow_1346_bind)
            (Packed53.rangeOne case7MRow_1347_bind)))
        (Packed53.rangeSplit 1350
          (Packed53.rangeSplit 1349
            (Packed53.rangeOne case7MRow_1348_bind)
            (Packed53.rangeOne case7MRow_1349_bind))
          (Packed53.rangeSplit 1351
            (Packed53.rangeOne case7MRow_1350_bind)
            (Packed53.rangeSplit 1352
              (Packed53.rangeOne case7MRow_1351_bind)
              (Packed53.rangeOne case7MRow_1352_bind)))))
      (Packed53.rangeSplit 1358
        (Packed53.rangeSplit 1355
          (Packed53.rangeSplit 1354
            (Packed53.rangeOne case7MRow_1353_bind)
            (Packed53.rangeOne case7MRow_1354_bind))
          (Packed53.rangeSplit 1356
            (Packed53.rangeOne case7MRow_1355_bind)
            (Packed53.rangeSplit 1357
              (Packed53.rangeOne case7MRow_1356_bind)
              (Packed53.rangeOne case7MRow_1357_bind))))
        (Packed53.rangeSplit 1360
          (Packed53.rangeSplit 1359
            (Packed53.rangeOne case7MRow_1358_bind)
            (Packed53.rangeOne case7MRow_1359_bind))
          (Packed53.rangeSplit 1361
            (Packed53.rangeOne case7MRow_1360_bind)
            (Packed53.rangeSplit 1362
              (Packed53.rangeOne case7MRow_1361_bind)
              (Packed53.rangeOne case7MRow_1362_bind)))))))

theorem case7Row_ok_c38 (i : ℕ) (h1 : 1326 ≤ i) (h2 : i < 1363) :
    checkLimbsB 32 4294967296 1009 1601 i 0 (spComb 0 (case7MRows_38.getD (i - 1326) []) case7NPacked) = true := by
  revert i
  exact (Packed53.rangeSplit 1344
    (Packed53.rangeSplit 1335
      (Packed53.rangeSplit 1330
        (Packed53.rangeSplit 1328
          (Packed53.rangeSplit 1327
            (Packed53.rangeOne case7Row_1326_ok)
            (Packed53.rangeOne case7Row_1327_ok))
          (Packed53.rangeSplit 1329
            (Packed53.rangeOne case7Row_1328_ok)
            (Packed53.rangeOne case7Row_1329_ok)))
        (Packed53.rangeSplit 1332
          (Packed53.rangeSplit 1331
            (Packed53.rangeOne case7Row_1330_ok)
            (Packed53.rangeOne case7Row_1331_ok))
          (Packed53.rangeSplit 1333
            (Packed53.rangeOne case7Row_1332_ok)
            (Packed53.rangeSplit 1334
              (Packed53.rangeOne case7Row_1333_ok)
              (Packed53.rangeOne case7Row_1334_ok)))))
      (Packed53.rangeSplit 1339
        (Packed53.rangeSplit 1337
          (Packed53.rangeSplit 1336
            (Packed53.rangeOne case7Row_1335_ok)
            (Packed53.rangeOne case7Row_1336_ok))
          (Packed53.rangeSplit 1338
            (Packed53.rangeOne case7Row_1337_ok)
            (Packed53.rangeOne case7Row_1338_ok)))
        (Packed53.rangeSplit 1341
          (Packed53.rangeSplit 1340
            (Packed53.rangeOne case7Row_1339_ok)
            (Packed53.rangeOne case7Row_1340_ok))
          (Packed53.rangeSplit 1342
            (Packed53.rangeOne case7Row_1341_ok)
            (Packed53.rangeSplit 1343
              (Packed53.rangeOne case7Row_1342_ok)
              (Packed53.rangeOne case7Row_1343_ok))))))
    (Packed53.rangeSplit 1353
      (Packed53.rangeSplit 1348
        (Packed53.rangeSplit 1346
          (Packed53.rangeSplit 1345
            (Packed53.rangeOne case7Row_1344_ok)
            (Packed53.rangeOne case7Row_1345_ok))
          (Packed53.rangeSplit 1347
            (Packed53.rangeOne case7Row_1346_ok)
            (Packed53.rangeOne case7Row_1347_ok)))
        (Packed53.rangeSplit 1350
          (Packed53.rangeSplit 1349
            (Packed53.rangeOne case7Row_1348_ok)
            (Packed53.rangeOne case7Row_1349_ok))
          (Packed53.rangeSplit 1351
            (Packed53.rangeOne case7Row_1350_ok)
            (Packed53.rangeSplit 1352
              (Packed53.rangeOne case7Row_1351_ok)
              (Packed53.rangeOne case7Row_1352_ok)))))
      (Packed53.rangeSplit 1358
        (Packed53.rangeSplit 1355
          (Packed53.rangeSplit 1354
            (Packed53.rangeOne case7Row_1353_ok)
            (Packed53.rangeOne case7Row_1354_ok))
          (Packed53.rangeSplit 1356
            (Packed53.rangeOne case7Row_1355_ok)
            (Packed53.rangeSplit 1357
              (Packed53.rangeOne case7Row_1356_ok)
              (Packed53.rangeOne case7Row_1357_ok))))
        (Packed53.rangeSplit 1360
          (Packed53.rangeSplit 1359
            (Packed53.rangeOne case7Row_1358_ok)
            (Packed53.rangeOne case7Row_1359_ok))
          (Packed53.rangeSplit 1361
            (Packed53.rangeOne case7Row_1360_ok)
            (Packed53.rangeSplit 1362
              (Packed53.rangeOne case7Row_1361_ok)
              (Packed53.rangeOne case7Row_1362_ok)))))))

end Conjectures.Erdos.P931
