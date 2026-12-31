/-
  lib/Wilson.lean — T46 shared library, cycle 45: Wilson's theorem.

  p = 2m + 3 prime, 𝔽_p = LibMod.znR (k m):
    lead_app_one        lead (l ++ [1]) = 1
    prodL, prodX_zero   Π_{a∈l} (0 − a) = (−1)^|l| · Π_{a∈l} a
    xm1_factor          x^(p−1) − 1 = Π_{a≠0} (x − a)       (every nonzero element is a root: Fermat)
    prod_nzs            Π_{a≠0} a = −1
    wilson              (p − 1)! ≡ −1 (mod p), i.e. md p ((p−1)!) = p − 1
  (Built on PolyFactor.factor_all, NonRes.nzs, Fermat.fermat_unit.)

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolyFactor
import lib.NonRes

namespace LibWilson
open DetChain LibRing LibMod LibZp LibPoly LibPolyFactor LibEulerCrit LibNonRes

/-- Factorial (by hand; axiom-free definition). -/
def _root_.Nat.factorial' : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * Nat.factorial' n

section Gen
variable {R : Type} (K : CRing R)

theorem lead_app_one : ∀ l : List R, lead K (l ++ [K.one]) = K.one
  | [] => rfl
  | [_] => rfl
  | _ :: b :: l => by
    show lead K ((b :: l) ++ [K.one]) = K.one
    exact lead_app_one (b :: l)

def prodL : List R → R
  | [] => K.one
  | a :: l => K.mul a (prodL l)

theorem prodX_zero : ∀ l : List R, prodX K K.zero l = K.mul (pw K (K.neg K.one) l.length) (prodL K l)
  | [] => by show K.one = K.mul K.one K.one; lib_ring
  | a :: l => by
    show K.mul (sub K K.zero a) (prodX K K.zero l) = K.mul (K.mul (pw K (K.neg K.one) l.length) (K.neg K.one)) (K.mul a (prodL K l))
    rw [prodX_zero l]; lib_ring

theorem pw_neg_one_even : ∀ j, pw K (K.neg K.one) (2 * j) = K.one
  | 0 => rfl
  | j + 1 => by
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by lib_nat]
    show K.mul (K.mul (pw K (K.neg K.one) (2 * j)) (K.neg K.one)) (K.neg K.one) = K.one
    rw [pw_neg_one_even j]; lib_ring

end Gen

variable (m : Nat) (hp : Prime1 (k m))
include hp

/-- **Π_{a≠0} a = −1.** -/
theorem prod_nzs : prodL (znR (k m)) (nzs m (k m)) = (znR (k m)).neg (znR (k m)).one := by
  let K := znR (k m)
  -- P = −1 + x^(p−1)
  let P : List (ZN (k m)) := addP K [K.neg K.one] (monoP K (k m))
  have evP : ∀ x, ev K P x = sub K (pw K x (k m)) K.one := by
    intro x
    show ev K (addP K [K.neg K.one] (monoP K (k m))) x = _
    rw [ev_addP, ev_monoP]
    show K.add (K.add (K.neg K.one) (K.mul x K.zero)) (pw K x (k m)) = _
    lib_ring
  have lenP : P.length = (nzs m (k m)).length + 1 := by
    rw [len_nzs]
    show (K.add (K.neg K.one) K.zero :: (zeros K (2 * m + 1) ++ [K.one])).length = 2 * m + 1 + 1 + 1
    show (zeros K (2 * m + 1) ++ [K.one]).length + 1 = 2 * m + 1 + 1 + 1
    rw [show zeros K (2 * m + 1) ++ [K.one] = monoP K (2 * m + 1) from rfl, len_monoP]
  have leadP : lead K P = K.one := by
    show lead K (K.add (K.neg K.one) K.zero :: (zeros K (2 * m + 1) ++ [K.one])) = K.one
    exact lead_app_one K (K.add (K.neg K.one) K.zero :: zeros K (2 * m + 1))
  have roots : ∀ r, r ∈ nzs m (k m) → ev K P r = K.zero := by
    intro r hr
    rw [evP, LibFermat.fermat_unit (k m) hp r (nz_of_mem m Nat.le.refl hr)]; lib_ring
  have fac := factor_all K (zp_noZD (k m) hp) (nzs m (k m)) P (dist_nzs m (k m) Nat.le.refl) lenP leadP roots K.zero
  have hneg : pw K (K.neg K.one) (k m) = K.one := pw_neg_one_even K (m + 1)
  have z : pw K K.zero (k m) = K.zero := by
    show K.mul (pw K K.zero (2 * m + 1)) K.zero = K.zero; lib_ring
  rw [evP, prodX_zero, len_nzs, hneg, z] at fac
  -- −1 = 0^(p−1) − 1 = Π a
  have : K.neg K.one = K.mul K.one (prodL K (nzs m (k m))) := by rw [← fac]; lib_ring
  show prodL K (nzs m (k m)) = K.neg K.one
  rw [this]; lib_ring

omit hp in
/-- Π_{j=1}^{n} mk j = mk (n!). -/
theorem prod_fact : ∀ n, prodL (znR (k m)) (nzs m n) = mk (k m) (Nat.factorial' n)
  | 0 => rfl
  | n + 1 => by
    show (znR (k m)).mul (mk (k m) (n + 1)) (prodL (znR (k m)) (nzs m n)) = mk (k m) ((n + 1) * Nat.factorial' n)
    rw [prod_fact n]
    apply ext (k m)
    show md (k m + 1) (md (k m + 1) (n + 1) * md (k m + 1) (Nat.factorial' n)) = md (k m + 1) ((n + 1) * Nat.factorial' n)
    rw [← md_mul (pos (k m))]

/-- **Wilson.** (p − 1)! ≡ −1 (mod p): md p ((p − 1)!) = p − 1. -/
theorem wilson : md (k m + 1) (Nat.factorial' (k m)) = k m := by
  have h := (prod_fact m (k m)).symm.trans (prod_nzs m hp)
  have hv := congrArg Subtype.val h
  have e : (mk (k m) (Nat.factorial' (k m))).val = md (k m + 1) (Nat.factorial' (k m)) := rfl
  rw [e] at hv
  rw [hv]
  show md (k m + 1) (k m * md (k m + 1) 1) = k m
  rw [md_mul_r (pos (k m)), show k m * 1 = k m by lib_nat, md_of_lt (pos (k m)) (Nat.lt_succ_self _)]

end LibWilson

#print axioms LibWilson.prodX_zero
#print axioms LibWilson.prod_nzs
#print axioms LibWilson.prod_fact
#print axioms LibWilson.wilson

#print axioms LibWilson.lead_app_one
#print axioms LibWilson.pw_neg_one_even
