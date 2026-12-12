/-
  hodge/FamCert239.lean — T41 (goal G865g): rank certificate for the balance matrix of F′_239 (n = 238), assembled
  from 15 row blocks (hodge/FamCert239B<i>) by hodge/CertSplit2: lcs B A = d·I with B = B0 ++ … ++ B14, d = 56157907904031471304330678884247234412313036877933085770763692290086701956957570549636574204098753898107908389703508.
  Same statements as the single-file certificates (allLen_A, cert, w_eq). Lean 4 core, rfl.
-/
import hodge.FamCert239B0
import hodge.FamCert239B1
import hodge.FamCert239B2
import hodge.FamCert239B3
import hodge.FamCert239B4
import hodge.FamCert239B5
import hodge.FamCert239B6
import hodge.FamCert239B7
import hodge.FamCert239B8
import hodge.FamCert239B9
import hodge.FamCert239B10
import hodge.FamCert239B11
import hodge.FamCert239B12
import hodge.FamCert239B13
import hodge.FamCert239B14
import hodge.MailletLin1

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace FamCert239
open MailletLin

def A : List (List Int) := FamCert239D.A
def B : List (List Int) := FamCert239B0.B0 ++ (FamCert239B1.B1 ++ (FamCert239B2.B2 ++ (FamCert239B3.B3 ++ (FamCert239B4.B4 ++ (FamCert239B5.B5 ++ (FamCert239B6.B6 ++ (FamCert239B7.B7 ++ (FamCert239B8.B8 ++ (FamCert239B9.B9 ++ (FamCert239B10.B10 ++ (FamCert239B11.B11 ++ (FamCert239B12.B12 ++ (FamCert239B13.B13 ++ (FamCert239B14.B14))))))))))))))
def cl : List Int := FamCert239D.cl
def W : List Int := FamCert239D.W

theorem allLen_A : allLen 237 A = true := rfl
theorem cert : lcs 237 B A = sid 56157907904031471304330678884247234412313036877933085770763692290086701956957570549636574204098753898107908389703508 237 :=
  CertSplit2.cert_suffix 237 16 (sid 56157907904031471304330678884247234412313036877933085770763692290086701956957570549636574204098753898107908389703508 237) FamCert239D.A FamCert239B0.B0 (FamCert239B1.B1 ++ (FamCert239B2.B2 ++ (FamCert239B3.B3 ++ (FamCert239B4.B4 ++ (FamCert239B5.B5 ++ (FamCert239B6.B6 ++ (FamCert239B7.B7 ++ (FamCert239B8.B8 ++ (FamCert239B9.B9 ++ (FamCert239B10.B10 ++ (FamCert239B11.B11 ++ (FamCert239B12.B12 ++ (FamCert239B13.B13 ++ (FamCert239B14.B14)))))))))))))) FamCert239B0.blk
    (CertSplit2.cert_suffix 237 16 (List.drop 16 (sid 56157907904031471304330678884247234412313036877933085770763692290086701956957570549636574204098753898107908389703508 237)) FamCert239D.A FamCert239B1.B1 (FamCert239B2.B2 ++ (FamCert239B3.B3 ++ (FamCert239B4.B4 ++ (FamCert239B5.B5 ++ (FamCert239B6.B6 ++ (FamCert239B7.B7 ++ (FamCert239B8.B8 ++ (FamCert239B9.B9 ++ (FamCert239B10.B10 ++ (FamCert239B11.B11 ++ (FamCert239B12.B12 ++ (FamCert239B13.B13 ++ (FamCert239B14.B14))))))))))))) FamCert239B1.blk
    (CertSplit2.cert_suffix 237 16 (List.drop 16 (List.drop 16 (sid 56157907904031471304330678884247234412313036877933085770763692290086701956957570549636574204098753898107908389703508 237))) FamCert239D.A FamCert239B2.B2 (FamCert239B3.B3 ++ (FamCert239B4.B4 ++ (FamCert239B5.B5 ++ (FamCert239B6.B6 ++ (FamCert239B7.B7 ++ (FamCert239B8.B8 ++ (FamCert239B9.B9 ++ (FamCert239B10.B10 ++ (FamCert239B11.B11 ++ (FamCert239B12.B12 ++ (FamCert239B13.B13 ++ (FamCert239B14.B14)))))))))))) FamCert239B2.blk
    (CertSplit2.cert_suffix 237 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 56157907904031471304330678884247234412313036877933085770763692290086701956957570549636574204098753898107908389703508 237)))) FamCert239D.A FamCert239B3.B3 (FamCert239B4.B4 ++ (FamCert239B5.B5 ++ (FamCert239B6.B6 ++ (FamCert239B7.B7 ++ (FamCert239B8.B8 ++ (FamCert239B9.B9 ++ (FamCert239B10.B10 ++ (FamCert239B11.B11 ++ (FamCert239B12.B12 ++ (FamCert239B13.B13 ++ (FamCert239B14.B14))))))))))) FamCert239B3.blk
    (CertSplit2.cert_suffix 237 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 56157907904031471304330678884247234412313036877933085770763692290086701956957570549636574204098753898107908389703508 237))))) FamCert239D.A FamCert239B4.B4 (FamCert239B5.B5 ++ (FamCert239B6.B6 ++ (FamCert239B7.B7 ++ (FamCert239B8.B8 ++ (FamCert239B9.B9 ++ (FamCert239B10.B10 ++ (FamCert239B11.B11 ++ (FamCert239B12.B12 ++ (FamCert239B13.B13 ++ (FamCert239B14.B14)))))))))) FamCert239B4.blk
    (CertSplit2.cert_suffix 237 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 56157907904031471304330678884247234412313036877933085770763692290086701956957570549636574204098753898107908389703508 237)))))) FamCert239D.A FamCert239B5.B5 (FamCert239B6.B6 ++ (FamCert239B7.B7 ++ (FamCert239B8.B8 ++ (FamCert239B9.B9 ++ (FamCert239B10.B10 ++ (FamCert239B11.B11 ++ (FamCert239B12.B12 ++ (FamCert239B13.B13 ++ (FamCert239B14.B14))))))))) FamCert239B5.blk
    (CertSplit2.cert_suffix 237 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 56157907904031471304330678884247234412313036877933085770763692290086701956957570549636574204098753898107908389703508 237))))))) FamCert239D.A FamCert239B6.B6 (FamCert239B7.B7 ++ (FamCert239B8.B8 ++ (FamCert239B9.B9 ++ (FamCert239B10.B10 ++ (FamCert239B11.B11 ++ (FamCert239B12.B12 ++ (FamCert239B13.B13 ++ (FamCert239B14.B14)))))))) FamCert239B6.blk
    (CertSplit2.cert_suffix 237 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 56157907904031471304330678884247234412313036877933085770763692290086701956957570549636574204098753898107908389703508 237)))))))) FamCert239D.A FamCert239B7.B7 (FamCert239B8.B8 ++ (FamCert239B9.B9 ++ (FamCert239B10.B10 ++ (FamCert239B11.B11 ++ (FamCert239B12.B12 ++ (FamCert239B13.B13 ++ (FamCert239B14.B14))))))) FamCert239B7.blk
    (CertSplit2.cert_suffix 237 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 56157907904031471304330678884247234412313036877933085770763692290086701956957570549636574204098753898107908389703508 237))))))))) FamCert239D.A FamCert239B8.B8 (FamCert239B9.B9 ++ (FamCert239B10.B10 ++ (FamCert239B11.B11 ++ (FamCert239B12.B12 ++ (FamCert239B13.B13 ++ (FamCert239B14.B14)))))) FamCert239B8.blk
    (CertSplit2.cert_suffix 237 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 56157907904031471304330678884247234412313036877933085770763692290086701956957570549636574204098753898107908389703508 237)))))))))) FamCert239D.A FamCert239B9.B9 (FamCert239B10.B10 ++ (FamCert239B11.B11 ++ (FamCert239B12.B12 ++ (FamCert239B13.B13 ++ (FamCert239B14.B14))))) FamCert239B9.blk
    (CertSplit2.cert_suffix 237 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 56157907904031471304330678884247234412313036877933085770763692290086701956957570549636574204098753898107908389703508 237))))))))))) FamCert239D.A FamCert239B10.B10 (FamCert239B11.B11 ++ (FamCert239B12.B12 ++ (FamCert239B13.B13 ++ (FamCert239B14.B14)))) FamCert239B10.blk
    (CertSplit2.cert_suffix 237 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 56157907904031471304330678884247234412313036877933085770763692290086701956957570549636574204098753898107908389703508 237)))))))))))) FamCert239D.A FamCert239B11.B11 (FamCert239B12.B12 ++ (FamCert239B13.B13 ++ (FamCert239B14.B14))) FamCert239B11.blk
    (CertSplit2.cert_suffix 237 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 56157907904031471304330678884247234412313036877933085770763692290086701956957570549636574204098753898107908389703508 237))))))))))))) FamCert239D.A FamCert239B12.B12 (FamCert239B13.B13 ++ (FamCert239B14.B14)) FamCert239B12.blk
    (CertSplit2.cert_suffix 237 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 56157907904031471304330678884247234412313036877933085770763692290086701956957570549636574204098753898107908389703508 237)))))))))))))) FamCert239D.A FamCert239B13.B13 (FamCert239B14.B14) FamCert239B13.blk
    (CertSplit2.cert_last 237 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 56157907904031471304330678884247234412313036877933085770763692290086701956957570549636574204098753898107908389703508 237))))))))))))))) FamCert239D.A FamCert239B14.B14 FamCert239B14.blk rfl))))))))))))))
theorem w_eq : mv B cl = W := rfl

end FamCert239

#print axioms FamCert239.allLen_A
#print axioms FamCert239.cert
#print axioms FamCert239.w_eq
