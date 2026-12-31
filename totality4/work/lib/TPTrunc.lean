/-
  lib/TPTrunc.lean — T46 shared library (G920c1): the truncation map R[X]/(X^{M+1}) → R[X]/(X^{M'+1}) (M' ≤ M) is a ring homomorphism.

    trunc M M' A       build M' (coeff M A)
    coeff_trunc        coeff M' (trunc A) d = coeff M A d   (d ≤ M')
    trunc_add/mul/one/zero/X/pw/sum   homomorphism
    trunc_gb           trunc ([m; j]_x) = [m; j]_{trunc x}
  Bridge for moving identities obtained at a large truncation degree (e.g. MacMahonTP, where cancelling q^C needs degree room) to a small degree (e.g. the nilpotent form of QPoch).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QPoch

namespace LibTPTrunc
open DetChain LibRing LibSum LibSemi LibNewton LibCvAlg LibTPoly LibTPChar LibQBinom

variable {R : Type} (K : CRing R) (M M' : Nat) (hM : M' ≤ M)

def trunc (A : TP R M) : TP R M' := build M' (coeff K M A)

theorem coeff_trunc (A : TP R M) (d : Nat) (hd : d ≤ M') : coeff K M' (trunc K M M' A) d = coeff K M A d :=
  coeff_build K M' _ d hd

include hM in
theorem trunc_add (A B : TP R M) : trunc K M M' ((tpR K M).add A B) = (tpR K M').add (trunc K M M' A) (trunc K M M' B) :=
  build_ext M' _ _ (fun k hk => by
    show coeff K M ((tpR K M).add A B) k = K.add (coeff K M' (build M' (coeff K M A)) k) (coeff K M' (build M' (coeff K M B)) k)
    rw [coeff_add K M _ _ k (Nat.le_trans hk hM), coeff_build K M' _ k hk, coeff_build K M' _ k hk])

include hM in
theorem trunc_mul (A B : TP R M) : trunc K M M' ((tpR K M).mul A B) = (tpR K M').mul (trunc K M M' A) (trunc K M M' B) :=
  build_ext M' _ _ (fun k hk => by
    show coeff K M ((tpR K M).mul A B) k = cv K (coeff K M' (build M' (coeff K M A))) (coeff K M' (build M' (coeff K M B))) k
    rw [coeff_mul K M _ _ k (Nat.le_trans hk hM), cv_build_l K M' _ _ k hk, cv_build_r K M' _ _ k hk])

include hM in
theorem trunc_one : trunc K M M' (tpR K M).one = (tpR K M').one :=
  build_ext M' _ _ (fun k hk => coeff_build K M _ k (Nat.le_trans hk hM))

include hM in
theorem trunc_zero : trunc K M M' (tpR K M).zero = (tpR K M').zero :=
  build_ext M' _ _ (fun k hk => coeff_build K M _ k (Nat.le_trans hk hM))

include hM in
theorem trunc_X : trunc K M M' (X K M) = X K M' :=
  build_ext M' _ _ (fun k hk => coeff_build K M _ k (Nat.le_trans hk hM))

include hM in
theorem trunc_pw (A : TP R M) : ∀ n, trunc K M M' (pw (tpR K M) A n) = pw (tpR K M') (trunc K M M' A) n
  | 0 => trunc_one K M M' hM
  | n + 1 => by
    show trunc K M M' ((tpR K M).mul (pw (tpR K M) A n) A) = (tpR K M').mul (pw (tpR K M') (trunc K M M' A) n) (trunc K M M' A)
    rw [trunc_mul K M M' hM, trunc_pw A n]

include hM in
theorem trunc_sum {A : Type} (F : A → TP R M) : ∀ l : List A,
    trunc K M M' (sum (toSemi (tpR K M)) F l) = sum (toSemi (tpR K M')) (fun a => trunc K M M' (F a)) l
  | [] => trunc_zero K M M' hM
  | a :: l => by
    show trunc K M M' ((tpR K M).add (F a) (sum (toSemi (tpR K M)) F l)) = (tpR K M').add _ _
    rw [trunc_add K M M' hM, trunc_sum F l]

include hM in
theorem trunc_gb (x : TP R M) : ∀ m j, trunc K M M' (gb (tpR K M) x m j) = gb (tpR K M') (trunc K M M' x) m j
  | 0, 0 => trunc_one K M M' hM
  | 0, _ + 1 => trunc_zero K M M' hM
  | m + 1, 0 => trunc_gb x m 0
  | m + 1, j + 1 => by
    show trunc K M M' ((tpR K M).add ((tpR K M).mul (pw (tpR K M) x (j + 1)) (gb (tpR K M) x m (j + 1))) (gb (tpR K M) x m j))
      = (tpR K M').add ((tpR K M').mul (pw (tpR K M') (trunc K M M' x) (j + 1)) (gb (tpR K M') (trunc K M M' x) m (j + 1)))
          (gb (tpR K M') (trunc K M M' x) m j)
    rw [trunc_add K M M' hM, trunc_mul K M M' hM, trunc_pw K M M' hM, trunc_gb x m (j + 1), trunc_gb x m j]

/-- If the coefficients agree in low degrees, the truncations agree. -/
theorem trunc_eq_of_coeff (A B : TP R M) (h : ∀ d, d ≤ M' → coeff K M A d = coeff K M B d) :
    trunc K M M' A = trunc K M M' B :=
  build_ext M' _ _ h

end LibTPTrunc

#print axioms LibTPTrunc.trunc_mul
#print axioms LibTPTrunc.trunc_pw
#print axioms LibTPTrunc.trunc_sum
#print axioms LibTPTrunc.trunc_gb
#print axioms LibTPTrunc.trunc_eq_of_coeff

#print axioms LibTPTrunc.coeff_trunc
#print axioms LibTPTrunc.trunc_add
#print axioms LibTPTrunc.trunc_one
#print axioms LibTPTrunc.trunc_zero
#print axioms LibTPTrunc.trunc_X
