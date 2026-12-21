/-
  lib/TraceCastFp.lean — T46 shared library: trace and norm of prime-field elements in characteristic p:
    trc_castN     trc (castN i) e = castN (e · i)
    nrm_castN     nrmF (castN i) e = (castN i)^e
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NormFp

namespace LibTraceCastFp
open DetChain LibRing LibASFrob LibNormFp

variable {R : Type} (K : CRing R) (k : Nat) (hp : LibZp.Prime1 k) (hc : castN K (k + 1) = K.zero)

include hp hc in
/-- **Tr_e(i) = e · i.** -/
theorem trc_castN (i : Nat) : ∀ e, trc K k (castN K i) e = castN K (e * i)
  | 0 => by rw [Nat.zero_mul]; rfl
  | e + 1 => by
    show K.add (castN K i) (pw K (trc K k (castN K i) e) (k + 1)) = castN K ((e + 1) * i)
    rw [trc_castN i e, LibFrobCastZ.castN_frob K k hp hc, show (e + 1) * i = i + e * i by lib_nat, LibBinom.castN_add]

include hp hc in
/-- **N_e(i) = i^e.** -/
theorem nrm_castN (i : Nat) : ∀ e, nrmF K k (castN K i) e = pw K (castN K i) e
  | 0 => rfl
  | e + 1 => by
    show K.mul (castN K i) (pw K (nrmF K k (castN K i) e) (k + 1)) = K.mul (pw K (castN K i) e) (castN K i)
    rw [nrm_castN i e, ← LibZpRing.castN_pow, LibFrobCastZ.castN_frob K k hp hc, LibZpRing.castN_pow]
    generalize pw K (castN K i) e = u; lib_ring

end LibTraceCastFp

#print axioms LibTraceCastFp.trc_castN
#print axioms LibTraceCastFp.nrm_castN
