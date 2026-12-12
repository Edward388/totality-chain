/-
  hodge/TwistAct.lean — T41 cycle 1442 (goal G829 — done): the Galois twist is a monoid action on characters.
  For m = m' + 1:
    twist_one    twist by 1 fixes c (entries < m)
    twist_comp   twist s (twist t c) = twist (s·t) c
    sq_mod       ⟨(m − 1)²·x⟩ = ⟨x⟩
    conj_conj    twist (m − 1) twice fixes c (entries < m) — conjugation squared is the identity
  (GaloisOrbit.mul_mod for the composition law; ⟨(m−1)²⟩ = 1).

  Lean 4 core plus hodge/GaloisOrbit, hodge/ModHand (mod_lt', add_mul_mod').
-/
import hodge.GaloisOrbit
import hodge.ModHand

namespace TwistAct

def allLt (m : Nat) : List Nat → Prop
  | [] => True
  | x :: l => x < m ∧ allLt m l

theorem twist_one (m' : Nat) : ∀ c : List Nat, allLt (m' + 1) c → GaloisOrbit.twist (m' + 1) 1 c = c
  | [], _ => rfl
  | x :: c, ⟨hx, hc⟩ => by
    show (1 * x) % (m' + 1) :: GaloisOrbit.twist (m' + 1) 1 c = x :: c
    rw [Nat.one_mul, ModHand.mod_lt' x (m' + 1) hx, twist_one m' c hc]

theorem twist_comp (m' s t : Nat) : ∀ c : List Nat,
    GaloisOrbit.twist (m' + 1) s (GaloisOrbit.twist (m' + 1) t c) = GaloisOrbit.twist (m' + 1) (s * t) c
  | [] => rfl
  | x :: c => by
    show (s * ((t * x) % (m' + 1))) % (m' + 1) :: GaloisOrbit.twist (m' + 1) s (GaloisOrbit.twist (m' + 1) t c)
      = ((s * t) * x) % (m' + 1) :: GaloisOrbit.twist (m' + 1) (s * t) c
    rw [GaloisOrbit.mul_mod, twist_comp m' s t c]

theorem sq_mod (m' x : Nat) : ((m' * m') * x) % (m' + 1) = x % (m' + 1) := by
  cases m' with
  | zero =>
    have a : (0 + (0 * 0 * x) * (0 + 1)) % (0 + 1) = 0 % (0 + 1) := ModHand.add_mul_mod' 0 (0 + 1) (Nat.succ_pos 0) _
    have b : (0 + x * (0 + 1)) % (0 + 1) = 0 % (0 + 1) := ModHand.add_mul_mod' 0 (0 + 1) (Nat.succ_pos 0) x
    rw [Nat.zero_add, Nat.mul_one] at a b
    rw [a, b]
  | succ n =>
    have e : (n + 1) * (n + 1) * x = x + (n * x) * (n + 1 + 1) := by lib_nat
    rw [e, ModHand.add_mul_mod' x (n + 1 + 1) (Nat.succ_pos _)]

theorem conj_conj (m' : Nat) : ∀ c : List Nat, allLt (m' + 1) c →
    GaloisOrbit.twist (m' + 1) m' (GaloisOrbit.twist (m' + 1) m' c) = c := by
  intro c hc
  rw [twist_comp]
  induction c with
  | nil => rfl
  | cons x c ih =>
    show ((m' * m') * x) % (m' + 1) :: GaloisOrbit.twist (m' + 1) (m' * m') c = x :: c
    rw [sq_mod, ModHand.mod_lt' x (m' + 1) hc.1, ih hc.2]

end TwistAct

#print axioms TwistAct.twist_one
#print axioms TwistAct.twist_comp
#print axioms TwistAct.sq_mod
#print axioms TwistAct.conj_conj
