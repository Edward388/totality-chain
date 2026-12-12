/-
  hodge/MailletCert397.lean — T41 (goals G849b, G849c, G849g): for p = 397 the 198 × 198 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 198) is invertible over ℚ: an integer matrix B (assembled from 13 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 2974309796399238893384392950995275977638441421369558190743449968028527568259156867992590514055302200856 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 397) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert397B0
import hodge.MailletCert397B1
import hodge.MailletCert397B2
import hodge.MailletCert397B3
import hodge.MailletCert397B4
import hodge.MailletCert397B5
import hodge.MailletCert397B6
import hodge.MailletCert397B7
import hodge.MailletCert397B8
import hodge.MailletCert397B9
import hodge.MailletCert397B10
import hodge.MailletCert397B11
import hodge.MailletCert397B12

set_option maxHeartbeats 0

namespace MailletCert397
open MailletLin MailletBridge

def A : List (List Int) := MailletCert397D.A
def B : List (List Int) := MailletCert397B0.B0 ++ (MailletCert397B1.B1 ++ (MailletCert397B2.B2 ++ (MailletCert397B3.B3 ++ (MailletCert397B4.B4 ++ (MailletCert397B5.B5 ++ (MailletCert397B6.B6 ++ (MailletCert397B7.B7 ++ (MailletCert397B8.B8 ++ (MailletCert397B9.B9 ++ (MailletCert397B10.B10 ++ (MailletCert397B11.B11 ++ (MailletCert397B12.B12))))))))))))

theorem A_def : A = (rng 1 198).map (fun t => rowA (396 + 1) t (rng 1 198)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 198 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 198 B A = sid 2974309796399238893384392950995275977638441421369558190743449968028527568259156867992590514055302200856 198 :=
  CertSplit2.cert_suffix 198 16 (sid 2974309796399238893384392950995275977638441421369558190743449968028527568259156867992590514055302200856 198) MailletCert397D.A MailletCert397B0.B0 (MailletCert397B1.B1 ++ (MailletCert397B2.B2 ++ (MailletCert397B3.B3 ++ (MailletCert397B4.B4 ++ (MailletCert397B5.B5 ++ (MailletCert397B6.B6 ++ (MailletCert397B7.B7 ++ (MailletCert397B8.B8 ++ (MailletCert397B9.B9 ++ (MailletCert397B10.B10 ++ (MailletCert397B11.B11 ++ (MailletCert397B12.B12)))))))))))) MailletCert397B0.blk
    (CertSplit2.cert_suffix 198 16 (List.drop 16 (sid 2974309796399238893384392950995275977638441421369558190743449968028527568259156867992590514055302200856 198)) MailletCert397D.A MailletCert397B1.B1 (MailletCert397B2.B2 ++ (MailletCert397B3.B3 ++ (MailletCert397B4.B4 ++ (MailletCert397B5.B5 ++ (MailletCert397B6.B6 ++ (MailletCert397B7.B7 ++ (MailletCert397B8.B8 ++ (MailletCert397B9.B9 ++ (MailletCert397B10.B10 ++ (MailletCert397B11.B11 ++ (MailletCert397B12.B12))))))))))) MailletCert397B1.blk
    (CertSplit2.cert_suffix 198 16 (List.drop 16 (List.drop 16 (sid 2974309796399238893384392950995275977638441421369558190743449968028527568259156867992590514055302200856 198))) MailletCert397D.A MailletCert397B2.B2 (MailletCert397B3.B3 ++ (MailletCert397B4.B4 ++ (MailletCert397B5.B5 ++ (MailletCert397B6.B6 ++ (MailletCert397B7.B7 ++ (MailletCert397B8.B8 ++ (MailletCert397B9.B9 ++ (MailletCert397B10.B10 ++ (MailletCert397B11.B11 ++ (MailletCert397B12.B12)))))))))) MailletCert397B2.blk
    (CertSplit2.cert_suffix 198 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2974309796399238893384392950995275977638441421369558190743449968028527568259156867992590514055302200856 198)))) MailletCert397D.A MailletCert397B3.B3 (MailletCert397B4.B4 ++ (MailletCert397B5.B5 ++ (MailletCert397B6.B6 ++ (MailletCert397B7.B7 ++ (MailletCert397B8.B8 ++ (MailletCert397B9.B9 ++ (MailletCert397B10.B10 ++ (MailletCert397B11.B11 ++ (MailletCert397B12.B12))))))))) MailletCert397B3.blk
    (CertSplit2.cert_suffix 198 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2974309796399238893384392950995275977638441421369558190743449968028527568259156867992590514055302200856 198))))) MailletCert397D.A MailletCert397B4.B4 (MailletCert397B5.B5 ++ (MailletCert397B6.B6 ++ (MailletCert397B7.B7 ++ (MailletCert397B8.B8 ++ (MailletCert397B9.B9 ++ (MailletCert397B10.B10 ++ (MailletCert397B11.B11 ++ (MailletCert397B12.B12)))))))) MailletCert397B4.blk
    (CertSplit2.cert_suffix 198 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2974309796399238893384392950995275977638441421369558190743449968028527568259156867992590514055302200856 198)))))) MailletCert397D.A MailletCert397B5.B5 (MailletCert397B6.B6 ++ (MailletCert397B7.B7 ++ (MailletCert397B8.B8 ++ (MailletCert397B9.B9 ++ (MailletCert397B10.B10 ++ (MailletCert397B11.B11 ++ (MailletCert397B12.B12))))))) MailletCert397B5.blk
    (CertSplit2.cert_suffix 198 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2974309796399238893384392950995275977638441421369558190743449968028527568259156867992590514055302200856 198))))))) MailletCert397D.A MailletCert397B6.B6 (MailletCert397B7.B7 ++ (MailletCert397B8.B8 ++ (MailletCert397B9.B9 ++ (MailletCert397B10.B10 ++ (MailletCert397B11.B11 ++ (MailletCert397B12.B12)))))) MailletCert397B6.blk
    (CertSplit2.cert_suffix 198 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2974309796399238893384392950995275977638441421369558190743449968028527568259156867992590514055302200856 198)))))))) MailletCert397D.A MailletCert397B7.B7 (MailletCert397B8.B8 ++ (MailletCert397B9.B9 ++ (MailletCert397B10.B10 ++ (MailletCert397B11.B11 ++ (MailletCert397B12.B12))))) MailletCert397B7.blk
    (CertSplit2.cert_suffix 198 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2974309796399238893384392950995275977638441421369558190743449968028527568259156867992590514055302200856 198))))))))) MailletCert397D.A MailletCert397B8.B8 (MailletCert397B9.B9 ++ (MailletCert397B10.B10 ++ (MailletCert397B11.B11 ++ (MailletCert397B12.B12)))) MailletCert397B8.blk
    (CertSplit2.cert_suffix 198 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2974309796399238893384392950995275977638441421369558190743449968028527568259156867992590514055302200856 198)))))))))) MailletCert397D.A MailletCert397B9.B9 (MailletCert397B10.B10 ++ (MailletCert397B11.B11 ++ (MailletCert397B12.B12))) MailletCert397B9.blk
    (CertSplit2.cert_suffix 198 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2974309796399238893384392950995275977638441421369558190743449968028527568259156867992590514055302200856 198))))))))))) MailletCert397D.A MailletCert397B10.B10 (MailletCert397B11.B11 ++ (MailletCert397B12.B12)) MailletCert397B10.blk
    (CertSplit2.cert_suffix 198 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2974309796399238893384392950995275977638441421369558190743449968028527568259156867992590514055302200856 198)))))))))))) MailletCert397D.A MailletCert397B11.B11 (MailletCert397B12.B12) MailletCert397B11.blk
    (CertSplit2.cert_last 198 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2974309796399238893384392950995275977638441421369558190743449968028527568259156867992590514055302200856 198))))))))))))) MailletCert397D.A MailletCert397B12.B12 MailletCert397B12.blk rfl))))))))))))

theorem d_ne : (2974309796399238893384392950995275977638441421369558190743449968028527568259156867992590514055302200856 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 198 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 198) (h0 : mv A g = zeros 198) : g = zeros 198 :=
  kernel_zero 198 2974309796399238893384392950995275977638441421369558190743449968028527568259156867992590514055302200856 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 396 198 = true := rfl

/-- **Balanced ⇒ pairs for p = 397.** A list with entries in (0, 397) that is balanced for 1 ≤ t ≤ 198
    has as many copies of x as of 397 − x for every 1 ≤ x ≤ 198 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 397)
    (hb : ∀ t, 1 ≤ t → t < 1 + 198 → tsum 397 t c + tsum 397 t c = c.length * 397) :
    (rng 1 198).all (fun x => Nat.beq (cnt x c) (cnt (397 - x) c)) = true :=
  pairs_of_bal 396 198 2974309796399238893384392950995275977638441421369558190743449968028527568259156867992590514055302200856 d_ne A B len cert A_def delta c hr hb

end MailletCert397

#print axioms MailletCert397.A_def
#print axioms MailletCert397.len
#print axioms MailletCert397.cert
#print axioms MailletCert397.d_ne
#print axioms MailletCert397.kernel
#print axioms MailletCert397.delta
#print axioms MailletCert397.pairs
