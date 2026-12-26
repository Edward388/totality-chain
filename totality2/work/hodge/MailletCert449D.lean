/-
  hodge/MailletCert449D.lean — T41 (goal G849g): the Maillet matrix for p = 449, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 224),
  by the formula rowA (tools/maillet_cert_blk.py); the 14 row blocks of B are in hodge/MailletCert449B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert449D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 224).map (fun t => rowA (448 + 1) t (rng 1 224))

end MailletCert449D
