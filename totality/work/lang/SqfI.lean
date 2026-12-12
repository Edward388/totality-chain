/-
  lang/SqfI — y² + 1 is squarefree modulo every odd prime (P1d1): with p = 2m + 3,
      1 · (y² + 1) + (m + 1) y · 2y = 1 + (2m + 3) y² ≡ 1 (mod p).
    pofm       Int.ofNat (2m + 3) = 2m + 3
    sqfree_fI  SqfreeMod (2m + 3) (y² + 1)
  Lean 4 core plus lang/ZPDeg3; proofs by hand, no axioms.
-/
import lang.ZPDeg3

namespace SqfI

open NumField ZPDeg ZPDeg3

theorem pofm (m : Nat) : Int.ofNat (2 * m + 3) = 2 * Int.ofNat m + 3 := rfl

/-- **y² + 1 is squarefree mod p = 2m + 3**. -/
theorem sqfree_fI (m : Nat) : SqfreeMod (2 * m + 3) fI :=
  ⟨[1], [0, Int.ofNat m + 1], fun i => match i with
    | 0 => ⟨0, by
        show ((1 : Int) * 1 + 0) + ((0 : Int) * ((1 : Int) * 0) + 0) - 1 = Int.ofNat (2 * m + 3) * 0
        lib_int⟩
    | 1 => ⟨0, by
        show (1 : Int) * 0 + ((0 : Int) * ((2 : Int) * 1) + ((Int.ofNat m + 1) * ((1 : Int) * 0) + 0)) - 0
          = Int.ofNat (2 * m + 3) * 0
        lib_int⟩
    | 2 => ⟨1, by
        show (1 : Int) * 1 + (Int.ofNat m + 1) * ((2 : Int) * 1) - 0 = Int.ofNat (2 * m + 3) * 1
        rw [pofm]; lib_int⟩
    | i + 3 => ⟨0, by
        show cf [] i - cf [] (i + 2) = Int.ofNat (2 * m + 3) * 0
        rw [cf_nil, cf_nil]; lib_int⟩⟩

end SqfI

#print axioms SqfI.pofm
#print axioms SqfI.sqfree_fI
