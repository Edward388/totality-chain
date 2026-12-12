/-
  hodge/FamCert211.lean — T41 (goal G865g): rank certificate for the balance matrix of F′_211 (n = 210), assembled
  from 15 row blocks (hodge/FamCert211B<i>) by hodge/CertSplit2: lcs B A = d·I with B = B0 ++ … ++ B14, d = 51510431925008219584851387443226437427446558727409178733144602654926332876057628513098211665454948.
  Same statements as the single-file certificates (allLen_A, cert, w_eq). Lean 4 core, rfl.
-/
import hodge.FamCert211B0
import hodge.FamCert211B1
import hodge.FamCert211B2
import hodge.FamCert211B3
import hodge.FamCert211B4
import hodge.FamCert211B5
import hodge.FamCert211B6
import hodge.FamCert211B7
import hodge.FamCert211B8
import hodge.FamCert211B9
import hodge.FamCert211B10
import hodge.FamCert211B11
import hodge.FamCert211B12
import hodge.FamCert211B13
import hodge.FamCert211B14
import hodge.MailletLin1

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace FamCert211
open MailletLin

def A : List (List Int) := FamCert211D.A
def B : List (List Int) := FamCert211B0.B0 ++ (FamCert211B1.B1 ++ (FamCert211B2.B2 ++ (FamCert211B3.B3 ++ (FamCert211B4.B4 ++ (FamCert211B5.B5 ++ (FamCert211B6.B6 ++ (FamCert211B7.B7 ++ (FamCert211B8.B8 ++ (FamCert211B9.B9 ++ (FamCert211B10.B10 ++ (FamCert211B11.B11 ++ (FamCert211B12.B12 ++ (FamCert211B13.B13 ++ (FamCert211B14.B14))))))))))))))
def cl : List Int := FamCert211D.cl
def W : List Int := FamCert211D.W

theorem allLen_A : allLen 209 A = true := rfl
theorem cert : lcs 209 B A = sid 51510431925008219584851387443226437427446558727409178733144602654926332876057628513098211665454948 209 :=
  CertSplit2.cert_suffix 209 14 (sid 51510431925008219584851387443226437427446558727409178733144602654926332876057628513098211665454948 209) FamCert211D.A FamCert211B0.B0 (FamCert211B1.B1 ++ (FamCert211B2.B2 ++ (FamCert211B3.B3 ++ (FamCert211B4.B4 ++ (FamCert211B5.B5 ++ (FamCert211B6.B6 ++ (FamCert211B7.B7 ++ (FamCert211B8.B8 ++ (FamCert211B9.B9 ++ (FamCert211B10.B10 ++ (FamCert211B11.B11 ++ (FamCert211B12.B12 ++ (FamCert211B13.B13 ++ (FamCert211B14.B14)))))))))))))) FamCert211B0.blk
    (CertSplit2.cert_suffix 209 14 (List.drop 14 (sid 51510431925008219584851387443226437427446558727409178733144602654926332876057628513098211665454948 209)) FamCert211D.A FamCert211B1.B1 (FamCert211B2.B2 ++ (FamCert211B3.B3 ++ (FamCert211B4.B4 ++ (FamCert211B5.B5 ++ (FamCert211B6.B6 ++ (FamCert211B7.B7 ++ (FamCert211B8.B8 ++ (FamCert211B9.B9 ++ (FamCert211B10.B10 ++ (FamCert211B11.B11 ++ (FamCert211B12.B12 ++ (FamCert211B13.B13 ++ (FamCert211B14.B14))))))))))))) FamCert211B1.blk
    (CertSplit2.cert_suffix 209 14 (List.drop 14 (List.drop 14 (sid 51510431925008219584851387443226437427446558727409178733144602654926332876057628513098211665454948 209))) FamCert211D.A FamCert211B2.B2 (FamCert211B3.B3 ++ (FamCert211B4.B4 ++ (FamCert211B5.B5 ++ (FamCert211B6.B6 ++ (FamCert211B7.B7 ++ (FamCert211B8.B8 ++ (FamCert211B9.B9 ++ (FamCert211B10.B10 ++ (FamCert211B11.B11 ++ (FamCert211B12.B12 ++ (FamCert211B13.B13 ++ (FamCert211B14.B14)))))))))))) FamCert211B2.blk
    (CertSplit2.cert_suffix 209 14 (List.drop 14 (List.drop 14 (List.drop 14 (sid 51510431925008219584851387443226437427446558727409178733144602654926332876057628513098211665454948 209)))) FamCert211D.A FamCert211B3.B3 (FamCert211B4.B4 ++ (FamCert211B5.B5 ++ (FamCert211B6.B6 ++ (FamCert211B7.B7 ++ (FamCert211B8.B8 ++ (FamCert211B9.B9 ++ (FamCert211B10.B10 ++ (FamCert211B11.B11 ++ (FamCert211B12.B12 ++ (FamCert211B13.B13 ++ (FamCert211B14.B14))))))))))) FamCert211B3.blk
    (CertSplit2.cert_suffix 209 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (sid 51510431925008219584851387443226437427446558727409178733144602654926332876057628513098211665454948 209))))) FamCert211D.A FamCert211B4.B4 (FamCert211B5.B5 ++ (FamCert211B6.B6 ++ (FamCert211B7.B7 ++ (FamCert211B8.B8 ++ (FamCert211B9.B9 ++ (FamCert211B10.B10 ++ (FamCert211B11.B11 ++ (FamCert211B12.B12 ++ (FamCert211B13.B13 ++ (FamCert211B14.B14)))))))))) FamCert211B4.blk
    (CertSplit2.cert_suffix 209 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (sid 51510431925008219584851387443226437427446558727409178733144602654926332876057628513098211665454948 209)))))) FamCert211D.A FamCert211B5.B5 (FamCert211B6.B6 ++ (FamCert211B7.B7 ++ (FamCert211B8.B8 ++ (FamCert211B9.B9 ++ (FamCert211B10.B10 ++ (FamCert211B11.B11 ++ (FamCert211B12.B12 ++ (FamCert211B13.B13 ++ (FamCert211B14.B14))))))))) FamCert211B5.blk
    (CertSplit2.cert_suffix 209 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (sid 51510431925008219584851387443226437427446558727409178733144602654926332876057628513098211665454948 209))))))) FamCert211D.A FamCert211B6.B6 (FamCert211B7.B7 ++ (FamCert211B8.B8 ++ (FamCert211B9.B9 ++ (FamCert211B10.B10 ++ (FamCert211B11.B11 ++ (FamCert211B12.B12 ++ (FamCert211B13.B13 ++ (FamCert211B14.B14)))))))) FamCert211B6.blk
    (CertSplit2.cert_suffix 209 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (sid 51510431925008219584851387443226437427446558727409178733144602654926332876057628513098211665454948 209)))))))) FamCert211D.A FamCert211B7.B7 (FamCert211B8.B8 ++ (FamCert211B9.B9 ++ (FamCert211B10.B10 ++ (FamCert211B11.B11 ++ (FamCert211B12.B12 ++ (FamCert211B13.B13 ++ (FamCert211B14.B14))))))) FamCert211B7.blk
    (CertSplit2.cert_suffix 209 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (sid 51510431925008219584851387443226437427446558727409178733144602654926332876057628513098211665454948 209))))))))) FamCert211D.A FamCert211B8.B8 (FamCert211B9.B9 ++ (FamCert211B10.B10 ++ (FamCert211B11.B11 ++ (FamCert211B12.B12 ++ (FamCert211B13.B13 ++ (FamCert211B14.B14)))))) FamCert211B8.blk
    (CertSplit2.cert_suffix 209 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (sid 51510431925008219584851387443226437427446558727409178733144602654926332876057628513098211665454948 209)))))))))) FamCert211D.A FamCert211B9.B9 (FamCert211B10.B10 ++ (FamCert211B11.B11 ++ (FamCert211B12.B12 ++ (FamCert211B13.B13 ++ (FamCert211B14.B14))))) FamCert211B9.blk
    (CertSplit2.cert_suffix 209 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (sid 51510431925008219584851387443226437427446558727409178733144602654926332876057628513098211665454948 209))))))))))) FamCert211D.A FamCert211B10.B10 (FamCert211B11.B11 ++ (FamCert211B12.B12 ++ (FamCert211B13.B13 ++ (FamCert211B14.B14)))) FamCert211B10.blk
    (CertSplit2.cert_suffix 209 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (sid 51510431925008219584851387443226437427446558727409178733144602654926332876057628513098211665454948 209)))))))))))) FamCert211D.A FamCert211B11.B11 (FamCert211B12.B12 ++ (FamCert211B13.B13 ++ (FamCert211B14.B14))) FamCert211B11.blk
    (CertSplit2.cert_suffix 209 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (sid 51510431925008219584851387443226437427446558727409178733144602654926332876057628513098211665454948 209))))))))))))) FamCert211D.A FamCert211B12.B12 (FamCert211B13.B13 ++ (FamCert211B14.B14)) FamCert211B12.blk
    (CertSplit2.cert_suffix 209 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (sid 51510431925008219584851387443226437427446558727409178733144602654926332876057628513098211665454948 209)))))))))))))) FamCert211D.A FamCert211B13.B13 (FamCert211B14.B14) FamCert211B13.blk
    (CertSplit2.cert_last 209 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (List.drop 14 (sid 51510431925008219584851387443226437427446558727409178733144602654926332876057628513098211665454948 209))))))))))))))) FamCert211D.A FamCert211B14.B14 FamCert211B14.blk rfl))))))))))))))
theorem w_eq : mv B cl = W := rfl

end FamCert211

#print axioms FamCert211.allLen_A
#print axioms FamCert211.cert
#print axioms FamCert211.w_eq
