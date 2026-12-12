/-
  hodge/MailletCert271D.lean — T41 (goal G849g): the Maillet matrix for p = 271, A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 135),
  by the formula rowA (tools/maillet_cert_blk.py); the 9 row blocks of B are in hodge/MailletCert271B<i>.
-/
import hodge.CertSplit2
import hodge.MailletBridge

namespace MailletCert271D
open MailletLin MailletBridge

def A : List (List Int) := (rng 1 135).map (fun t => rowA (270 + 1) t (rng 1 135))

end MailletCert271D
