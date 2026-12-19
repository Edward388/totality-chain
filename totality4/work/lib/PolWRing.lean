/-
  lib/PolWRing.lean — T46 shared library: window 1's polynomial Witt operations (lang/WittPoly wAdd, wMul, wNeg)
  satisfy the commutative ring laws coordinatewise, for every prime p = k + 2 and every commutative ring L
  (from lib/PolWExact, lib/PolWExactM and the laws of lib/WittAny).
    pw_add_assoc, pw_add_comm, pw_zero_add, pw_add_neg
    pw_mul_assoc, pw_mul_comm, pw_one_mul, pw_distrib
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolWExactM

namespace LibPolWRing
open DetChain LibRing LibZp LibWittAny LibPolWAdd LibPolWProd LibPolWNeg LibPolWExact LibPolWExactM

variable {k : Nat} (hp : Prime1 (k + 1)) {S : Type} (L : CRing S) (a b c : Nat → S)

include hp in
theorem pw_add_assoc (i : Nat) : wAddW L (k + 2) (wAddW L (k + 2) a b) c i = wAddW L (k + 2) a (wAddW L (k + 2) b c) i := by
  rw [wAdd_eq_all hp, wAdd_eq_all hp L a, wadd_congr hp L _ _ (wadd hp L a b) c (fun j => wAdd_eq_all hp L a b j) (fun _ => rfl),
    wadd_congr hp L a _ a (wadd hp L b c) (fun _ => rfl) (fun j => wAdd_eq_all hp L b c j)]
  exact w_add_assoc hp L a b c i

include hp in
theorem pw_add_comm (i : Nat) : wAddW L (k + 2) a b i = wAddW L (k + 2) b a i := by
  rw [wAdd_eq_all hp, wAdd_eq_all hp]; exact w_add_comm hp L a b i

include hp in
theorem pw_zero_add (i : Nat) : wAddW L (k + 2) (wzero L) a i = a i := by
  rw [wAdd_eq_all hp]; exact w_zero_add hp L a i

include hp in
theorem pw_add_neg (i : Nat) : wAddW L (k + 2) a (wNegW L (k + 2) a) i = wzero L i := by
  rw [wAdd_eq_all hp, wadd_congr hp L a _ a (wneg hp L a) (fun _ => rfl) (fun j => wNeg_eq_all hp L a j)]
  exact w_add_neg hp L a i

include hp in
theorem pw_mul_assoc (i : Nat) : wMulW L (k + 2) (wMulW L (k + 2) a b) c i = wMulW L (k + 2) a (wMulW L (k + 2) b c) i := by
  rw [wMul_eq_all hp, wMul_eq_all hp L a, wmul_congr hp L _ _ (wmul hp L a b) c (fun j => wMul_eq_all hp L a b j) (fun _ => rfl),
    wmul_congr hp L a _ a (wmul hp L b c) (fun _ => rfl) (fun j => wMul_eq_all hp L b c j)]
  exact w_mul_assoc hp L a b c i

include hp in
theorem pw_mul_comm (i : Nat) : wMulW L (k + 2) a b i = wMulW L (k + 2) b a i := by
  rw [wMul_eq_all hp, wMul_eq_all hp]; exact w_mul_comm hp L a b i

include hp in
theorem pw_one_mul (i : Nat) : wMulW L (k + 2) (wone L) a i = a i := by
  rw [wMul_eq_all hp]; exact w_one_mul hp L a i

include hp in
theorem pw_distrib (i : Nat) :
    wMulW L (k + 2) a (wAddW L (k + 2) b c) i = wAddW L (k + 2) (wMulW L (k + 2) a b) (wMulW L (k + 2) a c) i := by
  rw [wMul_eq_all hp, wAdd_eq_all hp, wmul_congr hp L a _ a (wadd hp L b c) (fun _ => rfl) (fun j => wAdd_eq_all hp L b c j),
    wadd_congr hp L _ _ (wmul hp L a b) (wmul hp L a c) (fun j => wMul_eq_all hp L a b j) (fun j => wMul_eq_all hp L a c j)]
  exact w_distrib hp L a b c i

end LibPolWRing

#print axioms LibPolWRing.pw_add_assoc
#print axioms LibPolWRing.pw_add_comm
#print axioms LibPolWRing.pw_zero_add
#print axioms LibPolWRing.pw_add_neg
#print axioms LibPolWRing.pw_mul_assoc
#print axioms LibPolWRing.pw_mul_comm
#print axioms LibPolWRing.pw_one_mul
#print axioms LibPolWRing.pw_distrib
