import lib.Semi

/-- Bench: unsorted normal form, cycle-44 shape over Nat. -/
theorem bn44 (a b c d : Nat) :
    (a + b + c + d) ^ 5 * (a + b) = (a + b + c + d) ^ 4 * ((a + b + c + d) * (a + b)) := by lib_nat
