/-
  hodge/MailletCert227D.lean — T41 (goal G849g): the Maillet matrix for p = 227, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 113),
  by the formula rowA (tools/maillet_cert_blk.py); the 8 row blocks of B are in hodge/MailletCert227B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert227D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 113).map (fun t => rowA (226 + 1) t (rng 1 113))

end MailletCert227D
