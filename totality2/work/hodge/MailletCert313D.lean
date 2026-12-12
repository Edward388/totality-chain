/-
  hodge/MailletCert313D.lean — T41 (goal G849g): the Maillet matrix for p = 313, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 156),
  by the formula rowA (tools/maillet_cert_blk.py); the 10 row blocks of B are in hodge/MailletCert313B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert313D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 156).map (fun t => rowA (312 + 1) t (rng 1 156))

end MailletCert313D
