/-
  hodge/FamCert197.lean — T41 (goal G865g): rank certificate for the balance matrix of F′_197 (n = 196), assembled
  from 15 row blocks (hodge/FamCert197B<i>) by hodge/CertSplit2: lcs B A = d·I with B = B0 ++ … ++ B14, d = 1524402223077292386339728671841824663305685041331550217615082451019791536818566515428760.
  Same statements as the single-file certificates (allLen_A, cert, w_eq). Lean 4 core, rfl.
-/
import hodge.FamCert197B0
import hodge.FamCert197B1
import hodge.FamCert197B2
import hodge.FamCert197B3
import hodge.FamCert197B4
import hodge.FamCert197B5
import hodge.FamCert197B6
import hodge.FamCert197B7
import hodge.FamCert197B8
import hodge.FamCert197B9
import hodge.FamCert197B10
import hodge.FamCert197B11
import hodge.FamCert197B12
import hodge.FamCert197B13
import hodge.FamCert197B14
import hodge.MailletLin1

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace FamCert197
open MailletLin

def A : List (List Int) := FamCert197D.A
def B : List (List Int) := FamCert197B0.B0 ++ (FamCert197B1.B1 ++ (FamCert197B2.B2 ++ (FamCert197B3.B3 ++ (FamCert197B4.B4 ++ (FamCert197B5.B5 ++ (FamCert197B6.B6 ++ (FamCert197B7.B7 ++ (FamCert197B8.B8 ++ (FamCert197B9.B9 ++ (FamCert197B10.B10 ++ (FamCert197B11.B11 ++ (FamCert197B12.B12 ++ (FamCert197B13.B13 ++ (FamCert197B14.B14))))))))))))))
def cl : List Int := FamCert197D.cl
def W : List Int := FamCert197D.W

theorem allLen_A : allLen 195 A = true := rfl
theorem cert : lcs 195 B A = sid 1524402223077292386339728671841824663305685041331550217615082451019791536818566515428760 195 :=
  CertSplit2.cert_suffix 195 13 (sid 1524402223077292386339728671841824663305685041331550217615082451019791536818566515428760 195) FamCert197D.A FamCert197B0.B0 (FamCert197B1.B1 ++ (FamCert197B2.B2 ++ (FamCert197B3.B3 ++ (FamCert197B4.B4 ++ (FamCert197B5.B5 ++ (FamCert197B6.B6 ++ (FamCert197B7.B7 ++ (FamCert197B8.B8 ++ (FamCert197B9.B9 ++ (FamCert197B10.B10 ++ (FamCert197B11.B11 ++ (FamCert197B12.B12 ++ (FamCert197B13.B13 ++ (FamCert197B14.B14)))))))))))))) FamCert197B0.blk
    (CertSplit2.cert_suffix 195 13 (List.drop 13 (sid 1524402223077292386339728671841824663305685041331550217615082451019791536818566515428760 195)) FamCert197D.A FamCert197B1.B1 (FamCert197B2.B2 ++ (FamCert197B3.B3 ++ (FamCert197B4.B4 ++ (FamCert197B5.B5 ++ (FamCert197B6.B6 ++ (FamCert197B7.B7 ++ (FamCert197B8.B8 ++ (FamCert197B9.B9 ++ (FamCert197B10.B10 ++ (FamCert197B11.B11 ++ (FamCert197B12.B12 ++ (FamCert197B13.B13 ++ (FamCert197B14.B14))))))))))))) FamCert197B1.blk
    (CertSplit2.cert_suffix 195 13 (List.drop 13 (List.drop 13 (sid 1524402223077292386339728671841824663305685041331550217615082451019791536818566515428760 195))) FamCert197D.A FamCert197B2.B2 (FamCert197B3.B3 ++ (FamCert197B4.B4 ++ (FamCert197B5.B5 ++ (FamCert197B6.B6 ++ (FamCert197B7.B7 ++ (FamCert197B8.B8 ++ (FamCert197B9.B9 ++ (FamCert197B10.B10 ++ (FamCert197B11.B11 ++ (FamCert197B12.B12 ++ (FamCert197B13.B13 ++ (FamCert197B14.B14)))))))))))) FamCert197B2.blk
    (CertSplit2.cert_suffix 195 13 (List.drop 13 (List.drop 13 (List.drop 13 (sid 1524402223077292386339728671841824663305685041331550217615082451019791536818566515428760 195)))) FamCert197D.A FamCert197B3.B3 (FamCert197B4.B4 ++ (FamCert197B5.B5 ++ (FamCert197B6.B6 ++ (FamCert197B7.B7 ++ (FamCert197B8.B8 ++ (FamCert197B9.B9 ++ (FamCert197B10.B10 ++ (FamCert197B11.B11 ++ (FamCert197B12.B12 ++ (FamCert197B13.B13 ++ (FamCert197B14.B14))))))))))) FamCert197B3.blk
    (CertSplit2.cert_suffix 195 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (sid 1524402223077292386339728671841824663305685041331550217615082451019791536818566515428760 195))))) FamCert197D.A FamCert197B4.B4 (FamCert197B5.B5 ++ (FamCert197B6.B6 ++ (FamCert197B7.B7 ++ (FamCert197B8.B8 ++ (FamCert197B9.B9 ++ (FamCert197B10.B10 ++ (FamCert197B11.B11 ++ (FamCert197B12.B12 ++ (FamCert197B13.B13 ++ (FamCert197B14.B14)))))))))) FamCert197B4.blk
    (CertSplit2.cert_suffix 195 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (sid 1524402223077292386339728671841824663305685041331550217615082451019791536818566515428760 195)))))) FamCert197D.A FamCert197B5.B5 (FamCert197B6.B6 ++ (FamCert197B7.B7 ++ (FamCert197B8.B8 ++ (FamCert197B9.B9 ++ (FamCert197B10.B10 ++ (FamCert197B11.B11 ++ (FamCert197B12.B12 ++ (FamCert197B13.B13 ++ (FamCert197B14.B14))))))))) FamCert197B5.blk
    (CertSplit2.cert_suffix 195 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (sid 1524402223077292386339728671841824663305685041331550217615082451019791536818566515428760 195))))))) FamCert197D.A FamCert197B6.B6 (FamCert197B7.B7 ++ (FamCert197B8.B8 ++ (FamCert197B9.B9 ++ (FamCert197B10.B10 ++ (FamCert197B11.B11 ++ (FamCert197B12.B12 ++ (FamCert197B13.B13 ++ (FamCert197B14.B14)))))))) FamCert197B6.blk
    (CertSplit2.cert_suffix 195 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (sid 1524402223077292386339728671841824663305685041331550217615082451019791536818566515428760 195)))))))) FamCert197D.A FamCert197B7.B7 (FamCert197B8.B8 ++ (FamCert197B9.B9 ++ (FamCert197B10.B10 ++ (FamCert197B11.B11 ++ (FamCert197B12.B12 ++ (FamCert197B13.B13 ++ (FamCert197B14.B14))))))) FamCert197B7.blk
    (CertSplit2.cert_suffix 195 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (sid 1524402223077292386339728671841824663305685041331550217615082451019791536818566515428760 195))))))))) FamCert197D.A FamCert197B8.B8 (FamCert197B9.B9 ++ (FamCert197B10.B10 ++ (FamCert197B11.B11 ++ (FamCert197B12.B12 ++ (FamCert197B13.B13 ++ (FamCert197B14.B14)))))) FamCert197B8.blk
    (CertSplit2.cert_suffix 195 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (sid 1524402223077292386339728671841824663305685041331550217615082451019791536818566515428760 195)))))))))) FamCert197D.A FamCert197B9.B9 (FamCert197B10.B10 ++ (FamCert197B11.B11 ++ (FamCert197B12.B12 ++ (FamCert197B13.B13 ++ (FamCert197B14.B14))))) FamCert197B9.blk
    (CertSplit2.cert_suffix 195 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (sid 1524402223077292386339728671841824663305685041331550217615082451019791536818566515428760 195))))))))))) FamCert197D.A FamCert197B10.B10 (FamCert197B11.B11 ++ (FamCert197B12.B12 ++ (FamCert197B13.B13 ++ (FamCert197B14.B14)))) FamCert197B10.blk
    (CertSplit2.cert_suffix 195 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (sid 1524402223077292386339728671841824663305685041331550217615082451019791536818566515428760 195)))))))))))) FamCert197D.A FamCert197B11.B11 (FamCert197B12.B12 ++ (FamCert197B13.B13 ++ (FamCert197B14.B14))) FamCert197B11.blk
    (CertSplit2.cert_suffix 195 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (sid 1524402223077292386339728671841824663305685041331550217615082451019791536818566515428760 195))))))))))))) FamCert197D.A FamCert197B12.B12 (FamCert197B13.B13 ++ (FamCert197B14.B14)) FamCert197B12.blk
    (CertSplit2.cert_suffix 195 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (sid 1524402223077292386339728671841824663305685041331550217615082451019791536818566515428760 195)))))))))))))) FamCert197D.A FamCert197B13.B13 (FamCert197B14.B14) FamCert197B13.blk
    (CertSplit2.cert_last 195 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (List.drop 13 (sid 1524402223077292386339728671841824663305685041331550217615082451019791536818566515428760 195))))))))))))))) FamCert197D.A FamCert197B14.B14 FamCert197B14.blk rfl))))))))))))))
theorem w_eq : mv B cl = W := rfl

end FamCert197

#print axioms FamCert197.allLen_A
#print axioms FamCert197.cert
#print axioms FamCert197.w_eq
