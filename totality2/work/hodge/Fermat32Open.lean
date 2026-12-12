/-
  hodge/Fermat32Open.lean — T41 cycle 76: the first character not reached by inductive structure plus
  standard characters, m = 32, n = 4:
      c = (1, 9, 17, 25, 20, 24) = AP(1, step 8 = m/4) ⊔ (20, 24),   Σ AP ≡ 20,  20 + 24 + 20 ≡ 0
    c32_hodge     c is Hodge (rfl)
    c32_not_std   c is not a standard character std(m, d, a) for any d | 32 with d + 1 = 6 (no such d)
                  — and for every a, d it differs (finite check over d ∈ {1, 2, 4, 8, 16, 32})
  Not reached by the inductive closure with standard base: measured (NUMERIC_HODGE_REACH.jsonl).
  Its algebraicity needs a further cycle (Aoki's 'AP ⊔ pair' type or a correspondence); open here.
-/
import hodge.Fermat25Std

namespace Fermat32Open
open FermatGens Fermat25Std

def U32 : List Nat := [1, 3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31]
def c32 : List Nat := [1, 9, 17, 20, 24, 25]

def sameMS (a b : List Nat) : Bool := FermatGens.sub a b == some []

theorem c32_hodge : hodgeB 32 U32 c32 = true := rfl

theorem c32_not_std : ([1, 2, 4, 8, 16, 32].all (fun d => (List.range 32).all (fun a =>
    !(sameMS c32 (std 32 d a))))) = true := rfl

end Fermat32Open

#print axioms Fermat32Open.c32_hodge
#print axioms Fermat32Open.c32_not_std
