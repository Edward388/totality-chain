/-
  hodge/MailletCert439.lean — T41 (goals G849b, G849c, G849g): for p = 439 the 219 × 219 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 219) is invertible over ℚ: an integer matrix B (assembled from 14 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 207400733126114714073017694396830108709392704759898616983775798400980562861050478034730489629772155258001135882608299170 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 439) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert439B0
import hodge.MailletCert439B1
import hodge.MailletCert439B2
import hodge.MailletCert439B3
import hodge.MailletCert439B4
import hodge.MailletCert439B5
import hodge.MailletCert439B6
import hodge.MailletCert439B7
import hodge.MailletCert439B8
import hodge.MailletCert439B9
import hodge.MailletCert439B10
import hodge.MailletCert439B11
import hodge.MailletCert439B12
import hodge.MailletCert439B13

set_option maxHeartbeats 0

namespace MailletCert439
open MailletLin MailletBridge

def A : List (List Int) := MailletCert439D.A
def B : List (List Int) := MailletCert439B0.B0 ++ (MailletCert439B1.B1 ++ (MailletCert439B2.B2 ++ (MailletCert439B3.B3 ++ (MailletCert439B4.B4 ++ (MailletCert439B5.B5 ++ (MailletCert439B6.B6 ++ (MailletCert439B7.B7 ++ (MailletCert439B8.B8 ++ (MailletCert439B9.B9 ++ (MailletCert439B10.B10 ++ (MailletCert439B11.B11 ++ (MailletCert439B12.B12 ++ (MailletCert439B13.B13)))))))))))))

theorem A_def : A = (rng 1 219).map (fun t => rowA (438 + 1) t (rng 1 219)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 219 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 219 B A = sid 207400733126114714073017694396830108709392704759898616983775798400980562861050478034730489629772155258001135882608299170 219 :=
  CertSplit2.cert_suffix 219 16 (sid 207400733126114714073017694396830108709392704759898616983775798400980562861050478034730489629772155258001135882608299170 219) MailletCert439D.A MailletCert439B0.B0 (MailletCert439B1.B1 ++ (MailletCert439B2.B2 ++ (MailletCert439B3.B3 ++ (MailletCert439B4.B4 ++ (MailletCert439B5.B5 ++ (MailletCert439B6.B6 ++ (MailletCert439B7.B7 ++ (MailletCert439B8.B8 ++ (MailletCert439B9.B9 ++ (MailletCert439B10.B10 ++ (MailletCert439B11.B11 ++ (MailletCert439B12.B12 ++ (MailletCert439B13.B13))))))))))))) MailletCert439B0.blk
    (CertSplit2.cert_suffix 219 16 (List.drop 16 (sid 207400733126114714073017694396830108709392704759898616983775798400980562861050478034730489629772155258001135882608299170 219)) MailletCert439D.A MailletCert439B1.B1 (MailletCert439B2.B2 ++ (MailletCert439B3.B3 ++ (MailletCert439B4.B4 ++ (MailletCert439B5.B5 ++ (MailletCert439B6.B6 ++ (MailletCert439B7.B7 ++ (MailletCert439B8.B8 ++ (MailletCert439B9.B9 ++ (MailletCert439B10.B10 ++ (MailletCert439B11.B11 ++ (MailletCert439B12.B12 ++ (MailletCert439B13.B13)))))))))))) MailletCert439B1.blk
    (CertSplit2.cert_suffix 219 16 (List.drop 16 (List.drop 16 (sid 207400733126114714073017694396830108709392704759898616983775798400980562861050478034730489629772155258001135882608299170 219))) MailletCert439D.A MailletCert439B2.B2 (MailletCert439B3.B3 ++ (MailletCert439B4.B4 ++ (MailletCert439B5.B5 ++ (MailletCert439B6.B6 ++ (MailletCert439B7.B7 ++ (MailletCert439B8.B8 ++ (MailletCert439B9.B9 ++ (MailletCert439B10.B10 ++ (MailletCert439B11.B11 ++ (MailletCert439B12.B12 ++ (MailletCert439B13.B13))))))))))) MailletCert439B2.blk
    (CertSplit2.cert_suffix 219 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 207400733126114714073017694396830108709392704759898616983775798400980562861050478034730489629772155258001135882608299170 219)))) MailletCert439D.A MailletCert439B3.B3 (MailletCert439B4.B4 ++ (MailletCert439B5.B5 ++ (MailletCert439B6.B6 ++ (MailletCert439B7.B7 ++ (MailletCert439B8.B8 ++ (MailletCert439B9.B9 ++ (MailletCert439B10.B10 ++ (MailletCert439B11.B11 ++ (MailletCert439B12.B12 ++ (MailletCert439B13.B13)))))))))) MailletCert439B3.blk
    (CertSplit2.cert_suffix 219 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 207400733126114714073017694396830108709392704759898616983775798400980562861050478034730489629772155258001135882608299170 219))))) MailletCert439D.A MailletCert439B4.B4 (MailletCert439B5.B5 ++ (MailletCert439B6.B6 ++ (MailletCert439B7.B7 ++ (MailletCert439B8.B8 ++ (MailletCert439B9.B9 ++ (MailletCert439B10.B10 ++ (MailletCert439B11.B11 ++ (MailletCert439B12.B12 ++ (MailletCert439B13.B13))))))))) MailletCert439B4.blk
    (CertSplit2.cert_suffix 219 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 207400733126114714073017694396830108709392704759898616983775798400980562861050478034730489629772155258001135882608299170 219)))))) MailletCert439D.A MailletCert439B5.B5 (MailletCert439B6.B6 ++ (MailletCert439B7.B7 ++ (MailletCert439B8.B8 ++ (MailletCert439B9.B9 ++ (MailletCert439B10.B10 ++ (MailletCert439B11.B11 ++ (MailletCert439B12.B12 ++ (MailletCert439B13.B13)))))))) MailletCert439B5.blk
    (CertSplit2.cert_suffix 219 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 207400733126114714073017694396830108709392704759898616983775798400980562861050478034730489629772155258001135882608299170 219))))))) MailletCert439D.A MailletCert439B6.B6 (MailletCert439B7.B7 ++ (MailletCert439B8.B8 ++ (MailletCert439B9.B9 ++ (MailletCert439B10.B10 ++ (MailletCert439B11.B11 ++ (MailletCert439B12.B12 ++ (MailletCert439B13.B13))))))) MailletCert439B6.blk
    (CertSplit2.cert_suffix 219 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 207400733126114714073017694396830108709392704759898616983775798400980562861050478034730489629772155258001135882608299170 219)))))))) MailletCert439D.A MailletCert439B7.B7 (MailletCert439B8.B8 ++ (MailletCert439B9.B9 ++ (MailletCert439B10.B10 ++ (MailletCert439B11.B11 ++ (MailletCert439B12.B12 ++ (MailletCert439B13.B13)))))) MailletCert439B7.blk
    (CertSplit2.cert_suffix 219 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 207400733126114714073017694396830108709392704759898616983775798400980562861050478034730489629772155258001135882608299170 219))))))))) MailletCert439D.A MailletCert439B8.B8 (MailletCert439B9.B9 ++ (MailletCert439B10.B10 ++ (MailletCert439B11.B11 ++ (MailletCert439B12.B12 ++ (MailletCert439B13.B13))))) MailletCert439B8.blk
    (CertSplit2.cert_suffix 219 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 207400733126114714073017694396830108709392704759898616983775798400980562861050478034730489629772155258001135882608299170 219)))))))))) MailletCert439D.A MailletCert439B9.B9 (MailletCert439B10.B10 ++ (MailletCert439B11.B11 ++ (MailletCert439B12.B12 ++ (MailletCert439B13.B13)))) MailletCert439B9.blk
    (CertSplit2.cert_suffix 219 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 207400733126114714073017694396830108709392704759898616983775798400980562861050478034730489629772155258001135882608299170 219))))))))))) MailletCert439D.A MailletCert439B10.B10 (MailletCert439B11.B11 ++ (MailletCert439B12.B12 ++ (MailletCert439B13.B13))) MailletCert439B10.blk
    (CertSplit2.cert_suffix 219 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 207400733126114714073017694396830108709392704759898616983775798400980562861050478034730489629772155258001135882608299170 219)))))))))))) MailletCert439D.A MailletCert439B11.B11 (MailletCert439B12.B12 ++ (MailletCert439B13.B13)) MailletCert439B11.blk
    (CertSplit2.cert_suffix 219 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 207400733126114714073017694396830108709392704759898616983775798400980562861050478034730489629772155258001135882608299170 219))))))))))))) MailletCert439D.A MailletCert439B12.B12 (MailletCert439B13.B13) MailletCert439B12.blk
    (CertSplit2.cert_last 219 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 207400733126114714073017694396830108709392704759898616983775798400980562861050478034730489629772155258001135882608299170 219)))))))))))))) MailletCert439D.A MailletCert439B13.B13 MailletCert439B13.blk rfl)))))))))))))

theorem d_ne : (207400733126114714073017694396830108709392704759898616983775798400980562861050478034730489629772155258001135882608299170 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 219 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 219) (h0 : mv A g = zeros 219) : g = zeros 219 :=
  kernel_zero 219 207400733126114714073017694396830108709392704759898616983775798400980562861050478034730489629772155258001135882608299170 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 438 219 = true := rfl

/-- **Balanced ⇒ pairs for p = 439.** A list with entries in (0, 439) that is balanced for 1 ≤ t ≤ 219
    has as many copies of x as of 439 − x for every 1 ≤ x ≤ 219 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 439)
    (hb : ∀ t, 1 ≤ t → t < 1 + 219 → tsum 439 t c + tsum 439 t c = c.length * 439) :
    (rng 1 219).all (fun x => Nat.beq (cnt x c) (cnt (439 - x) c)) = true :=
  pairs_of_bal 438 219 207400733126114714073017694396830108709392704759898616983775798400980562861050478034730489629772155258001135882608299170 d_ne A B len cert A_def delta c hr hb

end MailletCert439

#print axioms MailletCert439.A_def
#print axioms MailletCert439.len
#print axioms MailletCert439.cert
#print axioms MailletCert439.d_ne
#print axioms MailletCert439.kernel
#print axioms MailletCert439.delta
#print axioms MailletCert439.pairs
