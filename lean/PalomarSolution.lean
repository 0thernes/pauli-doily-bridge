module
-- SPDX-License-Identifier: Apache-2.0
-- Copyright (c) 2026 Alexander Stephen Donahue

public import Challenge
public import Solution

/-!
# Palomar Comparator Solution (`PalomarSolution.lean`)

Zero-`sorry`, zero-`Classical.choice` implementation discharging all 43 Palomar Comparator
targets strictly within `[propext, Quot.sound]`.
-/

namespace PauliDoilyBridge.Palomar

open Challenge

public theorem prove_t1a : T1aStmt := Solution.prove_t1a
public theorem prove_t1b : T1bStmt := Solution.prove_t1b
public theorem prove_t1c : T1cStmt := Solution.prove_t1c
public theorem prove_t1d : T1dStmt := Solution.prove_t1d
public theorem prove_t1e : T1eStmt := Solution.prove_t1e
public theorem prove_t1f : T1fStmt := Solution.prove_t1f
public theorem prove_t2a : T2aStmt := Solution.prove_t2a
public theorem prove_t2b : T2bStmt := Solution.prove_t2b
public theorem prove_t2c : T2cStmt := Solution.prove_t2c
public theorem prove_t2d : T2dStmt := Solution.prove_t2d
public theorem prove_t3a : T3aStmt := Solution.prove_t3a
public theorem prove_t3b : T3bStmt := Solution.prove_t3b
public theorem prove_t3c : T3cStmt := Solution.prove_t3c
public theorem prove_t3d : T3dStmt := Solution.prove_t3d
public theorem prove_t3e : T3eStmt := Solution.prove_t3e
public theorem prove_t4a : T4aStmt := Solution.prove_t4a
public theorem prove_t4b : T4bStmt := Solution.prove_t4b
public theorem prove_t4c : T4cStmt := Solution.prove_t4c
public theorem prove_t4d : T4dStmt := Solution.prove_t4d
public theorem prove_t5a : T5aStmt := Solution.prove_t5a
public theorem prove_t5b : T5bStmt := Solution.prove_t5b
public theorem prove_t5c : T5cStmt := Solution.prove_t5c
public theorem prove_t5d : T5dStmt := Solution.prove_t5d
public theorem prove_t6a : T6aStmt := Solution.prove_t6a
public theorem prove_t6b : T6bStmt := Solution.prove_t6b
public theorem prove_t6c : T6cStmt := Solution.prove_t6c
public theorem prove_t6d : T6dStmt := Solution.prove_t6d
public theorem prove_t7a : T7aStmt := Solution.prove_t7a
public theorem prove_t7b : T7bStmt := Solution.prove_t7b
public theorem prove_t7c : T7cStmt := Solution.prove_t7c
public theorem prove_t8a : T8aStmt := Solution.prove_t8a
public theorem prove_t8b : T8bStmt := Solution.prove_t8b
public theorem prove_t8c : T8cStmt := Solution.prove_t8c
public theorem prove_t8d : T8dStmt := Solution.prove_t8d
public theorem prove_t9a : T9aStmt := Solution.prove_t9a
public theorem prove_t9b : T9bStmt := Solution.prove_t9b
public theorem prove_t9c : T9cStmt := Solution.prove_t9c
public theorem prove_t9d : T9dStmt := Solution.prove_t9d
public theorem prove_t10a : T10aStmt := Solution.prove_t10a
public theorem prove_t10b : T10bStmt := Solution.prove_t10b
public theorem prove_t10c : T10cStmt := Solution.prove_t10c
public theorem prove_t10d : T10dStmt := Solution.prove_t10d
public theorem prove_all_bridge_theorems : AllBridgeTheoremsStmt := Solution.prove_all_bridge_theorems

end PauliDoilyBridge.Palomar
