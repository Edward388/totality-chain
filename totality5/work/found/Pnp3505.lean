/-
  T330 piece 3505. found/Pnp3505 -- S5-c, the polynomial form of forms_of_accD.
  forms_of_accD (Pnp3493) bounds the code length of the 25 formulas by pe e n. The size cA4 is at most the code length
  (ca_le0, Pnp3490), pe e n is at most (n+2)^c (Pnp2857.pe_poly), and for n at least 1 that is at most 3^c n^(c+1). The
  modulus bound modLe becomes modP4 (mod_le). So if W5L is in InAccD there are M, C0, k0 at least 1 and dd such that for
  every n at least 1 the 25 formulas have size at most C0 n^k0, depth at most dd and moduli at most M, and compute the
  reachability bits rch x n c d (forms_poly). This is the hypothesis hF of window 4's LibAccW5Poly.no_forms.
    * pow_le_left, mul_pow' (with Pnp211.m4b), pow_le_succ, two_le3, forms_poly.
  CIC dependence: none.
-/
import found.Pnp3493
import found.Pnp3490
import found.Pnp2857
import found.Pnp211
namespace Found.Pnp3505
set_option autoImplicit false
open Found.Pnp815 (AF evA dpA)
open Found.Pnp3 (PE pe)
open Found.Pnp3490 (cA4 modP4 ca_le0 mod_le)
open Found.Pnp3492 (rch)
open Found.Pnp3493 (W5L forms_of_accD)

theorem pow_le_left (a b : Nat) (h : a <= b) : forall k : Nat, a ^ k <= b ^ k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.mul_le_mul (pow_le_left a b h k) h

theorem mul_pow' (a b : Nat) : forall k : Nat, (a * b) ^ k = a ^ k * b ^ k
  | 0 => rfl
  | k + 1 => (congrArg (fun z => z * (a * b)) (mul_pow' a b k)).trans (Found.Pnp211.m4b _ _ a b)

theorem e5 (x : Nat) : x * 1 = x := by lib_nat

theorem pow_le_succ (n : Nat) (h : 1 <= n) (k : Nat) : n ^ k <= n ^ (k + 1) :=
  Nat.le_trans (Nat.le_of_eq (e5 (n ^ k)).symm) (Nat.mul_le_mul_left (n ^ k) h)

theorem e6 (n : Nat) : 3 * n = n + 2 * n := by lib_nat

theorem two_le3 (n : Nat) (h : 1 <= n) : n + 2 <= 3 * n :=
  Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) n) (Nat.le_of_eq (e6 n).symm)

/-- **S5-c in polynomial form: the hypothesis of LibAccW5Poly.no_forms.** -/
theorem forms_poly (hW : Found.Pnp2329.InAccD W5L) :
    Exists fun M : Nat => Exists fun C0 : Nat => Exists fun k0 : Nat => Exists fun dd : Nat =>
      1 <= k0 /\ forall n : Nat, 1 <= n -> Exists fun F : Nat -> AF =>
        (forall k, k < 25 -> cA4 (F k) <= C0 * n ^ k0 /\ dpA (F k) <= dd /\ modP4 (fun m => m <= M) (F k)) /\
        forall c d, c < 5 -> d < 5 -> forall x : Nat -> Bool, evA x (F (5 * c + d)) = rch x n c d :=
  by
  obtain ⟨e, dd, M, h⟩ := forms_of_accD hW
  obtain ⟨c, hc⟩ := Found.Pnp2857.pe_poly e
  refine ⟨M, 3 ^ c, c + 1, dd, Nat.le_add_left 1 c, fun n hn => ?_⟩
  obtain ⟨F, hF, hR⟩ := h n
  refine ⟨F, fun k hk => ?_, hR⟩
  obtain ⟨hl, hd, hm⟩ := hF k hk
  exact ⟨Nat.le_trans (ca_le0 (F k)) (Nat.le_trans hl (Nat.le_trans (hc n)
    (Nat.le_trans (pow_le_left (n + 2) (3 * n) (two_le3 n hn) c)
      (Nat.le_trans (Nat.le_of_eq (mul_pow' 3 n c)) (Nat.mul_le_mul_left (3 ^ c) (pow_le_succ n hn c)))))),
    hd, mod_le M (F k) hm⟩

end Found.Pnp3505

#print axioms Found.Pnp3505.pow_le_left
#print axioms Found.Pnp3505.mul_pow'
#print axioms Found.Pnp3505.e5
#print axioms Found.Pnp3505.pow_le_succ
#print axioms Found.Pnp3505.e6
#print axioms Found.Pnp3505.two_le3
#print axioms Found.Pnp3505.forms_poly
