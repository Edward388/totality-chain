/-
  lang/NpPow — T49 (O3') (ii'): **Π_i (x_i y_i)^k = (Π_i x_i y_i)^k**, so B·σ_(−1)(B) (lang/StickBB) is the k-th power
  of the product of the pairs σ_d α · σ_(−d) α, i.e. N(α)^k when the pairs run over all of 𝔽_ℓ^× / ±1.
    Pp       Π_i x_i y_i
    np_pow   AbsPair.Np k l = (Pp l)^k
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.AbsPair

namespace NpPow

open Frobenius

variable {R : Type} (K : DetChain.CRing R)

def Pp : List (R × R × Nat × Nat) → R
  | [] => K.one
  | e :: es => K.mul (K.mul e.1 e.2.1) (Pp es)

theorem np_pow (k : Nat) : ∀ l, AbsPair.Np K k l = pw K (Pp K l) k
  | [] => by
    show K.one = pw K K.one k
    induction k with
    | zero => rfl
    | succ k ih =>
      show K.one = K.mul (pw K K.one k) K.one
      rw [← ih]; lib_ring
  | e :: es => by
    show K.mul (pw K (K.mul e.1 e.2.1) k) (AbsPair.Np K k es) = pw K (K.mul (K.mul e.1 e.2.1) (Pp K es)) k
    rw [np_pow k es, pw_mul K (K.mul e.1 e.2.1) (Pp K es) k, pw_mul K e.1 e.2.1 k]

end NpPow

#print axioms NpPow.np_pow
