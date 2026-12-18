/-
  lib/EsymSymPowDim.lean — T46 shared library: the number of roots of Sym^k of a root list with n roots is the
  multiset coefficient mc n k = C(n+k-1, k).
    mc            mc 0 = δ_0, mc (n+1) k = mc n 0 + ... + mc n k   (prefix sums ps)
    ln_symk       ln (symk L k) = mc (ln L) k
    mc_one        mc 1 k = 1;  mc_two  mc 2 k = k + 1
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSymPow
import lib.EsymSymDet

namespace LibEsymSymPowDim
open DetChain LibEsymSymPow LibEsymSymDet

/-- Prefix sums g 0 + ... + g k. -/
def ps (g : Nat → Nat) : Nat → Nat
  | 0 => g 0
  | k + 1 => ps g k + g (k + 1)

def mc0 : Nat → Nat
  | 0 => 1
  | _ + 1 => 0

def mc : Nat → Nat → Nat
  | 0 => mc0
  | n + 1 => ps (mc n)

theorem mc_one : ∀ k, mc 1 k = 1
  | 0 => rfl
  | k + 1 => by show ps mc0 k + 0 = 1; rw [show ps mc0 k = mc 1 k from rfl, mc_one k]

theorem mc_two : ∀ k, mc 2 k = k + 1
  | 0 => rfl
  | k + 1 => by show ps (mc 1) k + mc 1 (k + 1) = k + 1 + 1; rw [show ps (mc 1) k = mc 2 k from rfl, mc_two k, mc_one]

section
variable {V : Type} (K : CRing V)

theorem ln_aux (x : V) (g : Nat → List V) (f : Nat → Nat) (h : ∀ j, ln (g j) = f j) :
    ∀ k, ln (aux K x g k) = ps f k
  | 0 => h 0
  | k + 1 => by
    show ln ((aux K x g k).map (K.mul x) ++ g (k + 1)) = ps f k + f (k + 1)
    rw [ln_app, ln_map, ln_aux x g f h k, h (k + 1)]

/-- **Sym^k of n roots has C(n+k-1, k) roots.** -/
theorem ln_symk : ∀ (L : List V) (k : Nat), ln (symk K L k) = mc (ln L) k
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | x :: L, k => ln_aux K x (symk K L) (mc (ln L)) (ln_symk L) k
end

end LibEsymSymPowDim

#print axioms LibEsymSymPowDim.mc_one
#print axioms LibEsymSymPowDim.mc_two
#print axioms LibEsymSymPowDim.ln_aux
#print axioms LibEsymSymPowDim.ln_symk
