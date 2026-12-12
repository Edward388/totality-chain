/-
  hodge/MailletCert229D.lean — T41 (goal G849g): the Maillet matrix for p = 229, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 114),
  by the formula rowA (tools/maillet_cert_blk.py); the 8 row blocks of B are in hodge/MailletCert229B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert229D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 114).map (fun t => rowA (228 + 1) t (rng 1 114))

end MailletCert229D
