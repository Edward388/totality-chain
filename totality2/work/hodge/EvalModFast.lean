/-
  hodge/EvalModFast.lean — T41 goal G529b-d2: fast evaluation for the EvalModL certificates. LibMod.md is unary
  recursion, so md of a product x·y < ℓ² needs depth ≈ ℓ² (stack overflow for ℓ ≳ 400). Here md is identified with
  Nat.% (kernel arithmetic) and the value of the Z/ℓ evaluation is computed by a Horner fold with Nat.%:
    md_eq_mod   md n a = a % n                          (LibMod.spec, ModHand.add_mul_mod', ModHand.mod_lt')
    hm          hm ℓ r [c₀, c₁, …] = (c₀ + r·hm ℓ r […]) % ℓ
    ev_val      (ev (Z/(k+1)) (c.map mk) (mk r)).val = hm (k+1) r c
  Lean 4 core plus lib/Poly, lib/ModN, hodge/ModHand.
-/
import lib.Poly
import lib.ModN
import hodge.ModHand

namespace EvalModFast
open DetChain LibPoly

theorem md_eq_mod (n : Nat) (hn : 0 < n) (a : Nat) : LibMod.md n a = a % n := by
  have s := LibMod.spec n a
  have e : a % n = (LibMod.md n a + LibMod.dv n a * n) % n := by
    conv => lhs; rw [s]
    rw [Nat.mul_comm n (LibMod.dv n a), Nat.add_comm]
  rw [e, ModHand.add_mul_mod' _ n hn, ModHand.mod_lt' _ n (LibMod.md_lt hn a)]

def hm (l r : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => (c + r * hm l r cs) % l

theorem ev_val (k r : Nat) : ∀ c : List Nat,
    (ev (LibMod.znR k) (c.map (LibMod.mk k)) (LibMod.mk k r)).val = hm (k + 1) r c
  | [] => md_eq_mod (k + 1) (LibMod.pos k) 0
  | c :: cs => by
    have ih := ev_val k r cs
    show LibMod.md (k + 1) (LibMod.md (k + 1) c
        + LibMod.md (k + 1) (LibMod.md (k + 1) r * (ev (LibMod.znR k) (cs.map (LibMod.mk k)) (LibMod.mk k r)).val))
      = (c + r * hm (k + 1) r cs) % (k + 1)
    rw [ih, LibMod.md_add_l (LibMod.pos k), LibMod.md_mul_l (LibMod.pos k), LibMod.md_add_r (LibMod.pos k),
      md_eq_mod (k + 1) (LibMod.pos k)]

end EvalModFast

#print axioms EvalModFast.md_eq_mod
#print axioms EvalModFast.ev_val
