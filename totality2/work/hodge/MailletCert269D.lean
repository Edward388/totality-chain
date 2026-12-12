/-
  hodge/MailletCert269D.lean — T41 (goal G849g): the Maillet matrix for p = 269, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 134),
  by the formula rowA (tools/maillet_cert_blk.py); the 9 row blocks of B are in hodge/MailletCert269B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert269D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 134).map (fun t => rowA (268 + 1) t (rng 1 134))

end MailletCert269D
