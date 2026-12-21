/-
  T330 piece 2293. found/Pnp2293 -- the quasi-polynomial clock capped by a computed length (M5 route (b), step 2).

  The clock qpC c a k (Pnp2292) is computed only on inputs that are long enough. The capped clock
  qcap c a k N = (a + 1) * dK (N + 1) ((lgC k)^c) uses the capped doubling of Pnp264 (dK N K = min (N, 2^K)), so it is
  computed on every input from computed unary k and N (cf_qcap). It equals qpC c a k as soon as 2^((lgC k)^c) <= N + 1
  (qcap_eq), and it is at most (a + 1) (N + 1) (qcap_le). The padded diagonal language compares the pad length with
  qcap at N = the input length: an exact match forces the long-input case.
    * qcap, cf_qcap, qcap_eq, qcap_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2292
import found.Pnp264

namespace Found.Pnp2293

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf123 (lgC)
open Found.Owf219 (CompF cf_comp cf_ext IsE sE sE_enc cf_drop)
open Found.Pnp264 (dK dK_a dK_le dbS iter_val cf_pwI)
open Found.Pnp2292 (pwP pe_pwP qpC cf_lgN cf_powN)

/-- The clock capped at N + 1. -/
def qcap (c a k N : Nat) : Nat := (a + 1) * dK (N + 1) (lgC k ^ c)

theorem cf_qcap (R : List Bool -> Prop) (kf Nf : List Bool -> Nat) (ck : CompF R (fun z => tr (kf z)))
    (cN : CompF R (fun z => tr (Nf z))) (c a : Nat) (B : PE)
    (hB : forall z, R z -> (Nf z + 1) + (Nf z + 1) + 2 + (Nf z + 1) <= pe B z.length) :
    CompF R (fun z => tr (qcap c a (kf z) (Nf z))) := by
  have c1 := cf_lgN R kf ck
  have cK : CompF R (fun z => tr (lgC (kf z) ^ c)) :=
    cf_ext R _ _ (cf_powN R (fun z => lgC (kf z)) c1 (pwP c)) (fun z _ => by rw [pe_pwP])
  have cI := cf_pwI R Nf (fun z => lgC (kf z) ^ c) cN cK B hB
  have cD : CompF R (fun z => tr (dK (Nf z + 1) (lgC (kf z) ^ c))) :=
    cf_ext R _ _ (cf_comp R IsE _ sE cI cf_drop (fun z _ => by
        rw [iter_val]; exact Exists.intro _ (Exists.intro _ rfl)))
      (fun z _ => by rw [iter_val, sE_enc])
  exact cf_powN R (fun z => dK (Nf z + 1) (lgC (kf z) ^ c)) cD (.mul (.c (a + 1)) .x)

theorem qcap_eq (c a k N : Nat) (h : pow2 (lgC k ^ c) <= N + 1) : qcap c a k N = qpC c a k := by
  show (a + 1) * dK (N + 1) (lgC k ^ c) = (a + 1) * pow2 (lgC k ^ c)
  rw [dK_a (N + 1) (lgC k ^ c) h]

theorem qcap_le (c a k N : Nat) : qcap c a k N <= (a + 1) * (N + 1) :=
  Nat.mul_le_mul_left (a + 1) (dK_le (N + 1) (lgC k ^ c) (Nat.succ_le_succ (Nat.zero_le N)))

end Found.Pnp2293

#print axioms Found.Pnp2293.qcap
#print axioms Found.Pnp2293.cf_qcap
#print axioms Found.Pnp2293.qcap_eq
#print axioms Found.Pnp2293.qcap_le
