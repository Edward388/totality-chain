/-
  lib/PolWSRing.lean — T46 shared library: window 1's polynomial Witt operations over a commutative ring up to
  equivalence (evalO, the recursion of lang/ThetaL evalOps) satisfy the commutative ring laws up to equivalence,
  coordinatewise, for every prime p = k + 2 (lib/PolWSR and the laws of lib/WittSR). For A_inf = W(O♭) over the
  setoid O♭ these are the ring laws of A_inf.
    pws_add_assoc, pws_add_comm, pws_zero_add, pws_add_neg
    pws_mul_assoc, pws_mul_comm, pws_one_mul, pws_distrib
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PolWSR

namespace LibPolWSRing
open DetChain LibRing LibZp LibCReal LibWittSR LibPolWSR

variable {k : Nat} (hp : Prime1 (k + 1)) {T : Type} (S : SRing T) (a b c : Nat → T)

include hp in
theorem pws_add_assoc (i : Nat) :
    S.eqv (wAddO S (k + 2) (wAddO S (k + 2) a b) c i) (wAddO S (k + 2) a (wAddO S (k + 2) b c) i) :=
  S.trans (wAddO_eq hp S _ c i) (S.trans (wadd_congr_s hp S (fun j => wAddO_eq hp S a b j) (fun j => S.refl (c j)) i)
    (S.trans (ws_add_assoc hp S a b c i) (S.symm (S.trans (wAddO_eq hp S a _ i)
      (wadd_congr_s hp S (fun j => S.refl (a j)) (fun j => wAddO_eq hp S b c j) i)))))

include hp in
theorem pws_add_comm (i : Nat) : S.eqv (wAddO S (k + 2) a b i) (wAddO S (k + 2) b a i) :=
  S.trans (wAddO_eq hp S a b i) (S.trans (ws_add_comm hp S a b i) (S.symm (wAddO_eq hp S b a i)))

include hp in
theorem pws_zero_add (i : Nat) : S.eqv (wAddO S (k + 2) (wzero_s S) a i) (a i) :=
  S.trans (wAddO_eq hp S _ a i) (ws_zero_add hp S a i)

include hp in
theorem pws_add_neg (i : Nat) : S.eqv (wAddO S (k + 2) a (wNegO S (k + 2) a) i) (wzero_s S i) :=
  S.trans (wAddO_eq hp S a _ i) (S.trans (wadd_congr_s hp S (fun j => S.refl (a j)) (fun j => wNegO_eq hp S a j) i)
    (ws_add_neg hp S a i))

include hp in
theorem pws_mul_assoc (i : Nat) :
    S.eqv (wMulO S (k + 2) (wMulO S (k + 2) a b) c i) (wMulO S (k + 2) a (wMulO S (k + 2) b c) i) :=
  S.trans (wMulO_eq hp S _ c i) (S.trans (wmul_congr_s hp S (fun j => wMulO_eq hp S a b j) (fun j => S.refl (c j)) i)
    (S.trans (ws_mul_assoc hp S a b c i) (S.symm (S.trans (wMulO_eq hp S a _ i)
      (wmul_congr_s hp S (fun j => S.refl (a j)) (fun j => wMulO_eq hp S b c j) i)))))

include hp in
theorem pws_mul_comm (i : Nat) : S.eqv (wMulO S (k + 2) a b i) (wMulO S (k + 2) b a i) :=
  S.trans (wMulO_eq hp S a b i) (S.trans (ws_mul_comm hp S a b i) (S.symm (wMulO_eq hp S b a i)))

include hp in
theorem pws_one_mul (i : Nat) : S.eqv (wMulO S (k + 2) (wone_s S) a i) (a i) :=
  S.trans (wMulO_eq hp S _ a i) (ws_one_mul hp S a i)

include hp in
theorem pws_distrib (i : Nat) :
    S.eqv (wMulO S (k + 2) a (wAddO S (k + 2) b c) i) (wAddO S (k + 2) (wMulO S (k + 2) a b) (wMulO S (k + 2) a c) i) :=
  S.trans (wMulO_eq hp S a _ i) (S.trans (wmul_congr_s hp S (fun j => S.refl (a j)) (fun j => wAddO_eq hp S b c j) i)
    (S.trans (ws_distrib hp S a b c i) (S.symm (S.trans (wAddO_eq hp S _ _ i)
      (wadd_congr_s hp S (fun j => wMulO_eq hp S a b j) (fun j => wMulO_eq hp S a c j) i)))))

end LibPolWSRing

#print axioms LibPolWSRing.pws_add_assoc
#print axioms LibPolWSRing.pws_add_comm
#print axioms LibPolWSRing.pws_zero_add
#print axioms LibPolWSRing.pws_add_neg
#print axioms LibPolWSRing.pws_mul_assoc
#print axioms LibPolWSRing.pws_mul_comm
#print axioms LibPolWSRing.pws_one_mul
#print axioms LibPolWSRing.pws_distrib
