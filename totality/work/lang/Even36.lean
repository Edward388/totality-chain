/-
  lang/Even36 — T47, cycle 590: the even coefficients of η(6z)⁴ vanish: [q^(2t+2)]η(6z)⁴ = 0
  (every exponent 6E + 3(i² + i) is even, so none equals 2t + 1).
  Lean 4 core only, proofs by hand (lib_nat, lib_ring), no axioms.
-/
import lang.All36

namespace Theta36

open DetChain YMChain FiniteRecChain Hecke32 Hecke36

theorem even_ne_odd : ∀ a b : Nat, 2 * a ≠ 2 * b + 1
  | 0, _, h => Nat.noConfusion h
  | a + 1, 0, h => Nat.noConfusion (Nat.succ.inj ((show 2 * a + 1 + 1 = 2 * (a + 1) by lib_nat).trans h))
  | a + 1, b + 1, h => even_ne_odd a b (Nat.succ.inj (Nat.succ.inj ((by lib_nat : 2 * a + 1 + 1 = 2 * (a + 1)).trans (h.trans (by lib_nat)))))

theorem etaC36_even (t : Nat) : etaC36 (2 * t + 1 + 1) = 0 := by
  rw [eta36_sum]
  have hz : ∀ j i, T36 (2 * t + 1) j i = Z.zero := fun j i => by
    unfold T36
    rw [show delta Z (6 * QBinom.Gj g36 j + 3 * (i * i + i)) (2 * t + 1) = Z.zero by
      unfold delta; apply ite_neg'; intro h
      exact even_ne_odd (3 * QBinom.Gj g36 j + 3 * QBinom.tr2 i) t
        ((show 2 * (3 * QBinom.Gj g36 j + 3 * QBinom.tr2 i) = 6 * QBinom.Gj g36 j + 3 * (2 * QBinom.tr2 i) by lib_nat).trans
          (by rw [tr2_two]; exact h))]
    lib_ring
  rw [sumK_ext Z _ (fun _ => Z.zero) (fun j => by rw [sumK_ext Z _ (fun _ => Z.zero) (fun i => hz j i)]; exact HeckePrime.zsumR Z _),
    HeckePrime.zsumR Z]
  rfl

end Theta36

#print axioms Theta36.even_ne_odd
#print axioms Theta36.etaC36_even
