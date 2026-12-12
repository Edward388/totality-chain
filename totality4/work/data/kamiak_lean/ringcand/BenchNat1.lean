import lib.Semi

set_option maxRecDepth 100000 in
/-- Bench: one variable, many like terms (nearly sorted runs). -/
theorem bn1 (x : Nat) : (x + 1) ^ 14 = (x + 1) ^ 7 * (x + 1) ^ 7 := by lib_nat
