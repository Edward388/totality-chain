/-
  hodge/MailletCert349D.lean — T41 (goal G849g): the Maillet matrix for p = 349, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 174),
  by the formula rowA (tools/maillet_cert_blk.py); the 11 row blocks of B are in hodge/MailletCert349B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert349D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 174).map (fun t => rowA (348 + 1) t (rng 1 174))

end MailletCert349D
