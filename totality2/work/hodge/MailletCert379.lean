/-
  hodge/MailletCert379.lean — T41 (goals G849b, G849c, G849g): for p = 379 the 189 × 189 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 189) is invertible over ℚ: an integer matrix B (assembled from 12 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 731666828118296493353657159509164348060031804403445021588498630464462113082050849243726216309914 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 379) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert379B0
import hodge.MailletCert379B1
import hodge.MailletCert379B2
import hodge.MailletCert379B3
import hodge.MailletCert379B4
import hodge.MailletCert379B5
import hodge.MailletCert379B6
import hodge.MailletCert379B7
import hodge.MailletCert379B8
import hodge.MailletCert379B9
import hodge.MailletCert379B10
import hodge.MailletCert379B11

set_option maxHeartbeats 0

namespace MailletCert379
open MailletLin MailletBridge

def A : List (List Int) := MailletCert379D.A
def B : List (List Int) := MailletCert379B0.B0 ++ (MailletCert379B1.B1 ++ (MailletCert379B2.B2 ++ (MailletCert379B3.B3 ++ (MailletCert379B4.B4 ++ (MailletCert379B5.B5 ++ (MailletCert379B6.B6 ++ (MailletCert379B7.B7 ++ (MailletCert379B8.B8 ++ (MailletCert379B9.B9 ++ (MailletCert379B10.B10 ++ (MailletCert379B11.B11)))))))))))

theorem A_def : A = (rng 1 189).map (fun t => rowA (378 + 1) t (rng 1 189)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 189 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 189 B A = sid 731666828118296493353657159509164348060031804403445021588498630464462113082050849243726216309914 189 :=
  CertSplit2.cert_suffix 189 16 (sid 731666828118296493353657159509164348060031804403445021588498630464462113082050849243726216309914 189) MailletCert379D.A MailletCert379B0.B0 (MailletCert379B1.B1 ++ (MailletCert379B2.B2 ++ (MailletCert379B3.B3 ++ (MailletCert379B4.B4 ++ (MailletCert379B5.B5 ++ (MailletCert379B6.B6 ++ (MailletCert379B7.B7 ++ (MailletCert379B8.B8 ++ (MailletCert379B9.B9 ++ (MailletCert379B10.B10 ++ (MailletCert379B11.B11))))))))))) MailletCert379B0.blk
    (CertSplit2.cert_suffix 189 16 (List.drop 16 (sid 731666828118296493353657159509164348060031804403445021588498630464462113082050849243726216309914 189)) MailletCert379D.A MailletCert379B1.B1 (MailletCert379B2.B2 ++ (MailletCert379B3.B3 ++ (MailletCert379B4.B4 ++ (MailletCert379B5.B5 ++ (MailletCert379B6.B6 ++ (MailletCert379B7.B7 ++ (MailletCert379B8.B8 ++ (MailletCert379B9.B9 ++ (MailletCert379B10.B10 ++ (MailletCert379B11.B11)))))))))) MailletCert379B1.blk
    (CertSplit2.cert_suffix 189 16 (List.drop 16 (List.drop 16 (sid 731666828118296493353657159509164348060031804403445021588498630464462113082050849243726216309914 189))) MailletCert379D.A MailletCert379B2.B2 (MailletCert379B3.B3 ++ (MailletCert379B4.B4 ++ (MailletCert379B5.B5 ++ (MailletCert379B6.B6 ++ (MailletCert379B7.B7 ++ (MailletCert379B8.B8 ++ (MailletCert379B9.B9 ++ (MailletCert379B10.B10 ++ (MailletCert379B11.B11))))))))) MailletCert379B2.blk
    (CertSplit2.cert_suffix 189 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 731666828118296493353657159509164348060031804403445021588498630464462113082050849243726216309914 189)))) MailletCert379D.A MailletCert379B3.B3 (MailletCert379B4.B4 ++ (MailletCert379B5.B5 ++ (MailletCert379B6.B6 ++ (MailletCert379B7.B7 ++ (MailletCert379B8.B8 ++ (MailletCert379B9.B9 ++ (MailletCert379B10.B10 ++ (MailletCert379B11.B11)))))))) MailletCert379B3.blk
    (CertSplit2.cert_suffix 189 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 731666828118296493353657159509164348060031804403445021588498630464462113082050849243726216309914 189))))) MailletCert379D.A MailletCert379B4.B4 (MailletCert379B5.B5 ++ (MailletCert379B6.B6 ++ (MailletCert379B7.B7 ++ (MailletCert379B8.B8 ++ (MailletCert379B9.B9 ++ (MailletCert379B10.B10 ++ (MailletCert379B11.B11))))))) MailletCert379B4.blk
    (CertSplit2.cert_suffix 189 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 731666828118296493353657159509164348060031804403445021588498630464462113082050849243726216309914 189)))))) MailletCert379D.A MailletCert379B5.B5 (MailletCert379B6.B6 ++ (MailletCert379B7.B7 ++ (MailletCert379B8.B8 ++ (MailletCert379B9.B9 ++ (MailletCert379B10.B10 ++ (MailletCert379B11.B11)))))) MailletCert379B5.blk
    (CertSplit2.cert_suffix 189 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 731666828118296493353657159509164348060031804403445021588498630464462113082050849243726216309914 189))))))) MailletCert379D.A MailletCert379B6.B6 (MailletCert379B7.B7 ++ (MailletCert379B8.B8 ++ (MailletCert379B9.B9 ++ (MailletCert379B10.B10 ++ (MailletCert379B11.B11))))) MailletCert379B6.blk
    (CertSplit2.cert_suffix 189 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 731666828118296493353657159509164348060031804403445021588498630464462113082050849243726216309914 189)))))))) MailletCert379D.A MailletCert379B7.B7 (MailletCert379B8.B8 ++ (MailletCert379B9.B9 ++ (MailletCert379B10.B10 ++ (MailletCert379B11.B11)))) MailletCert379B7.blk
    (CertSplit2.cert_suffix 189 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 731666828118296493353657159509164348060031804403445021588498630464462113082050849243726216309914 189))))))))) MailletCert379D.A MailletCert379B8.B8 (MailletCert379B9.B9 ++ (MailletCert379B10.B10 ++ (MailletCert379B11.B11))) MailletCert379B8.blk
    (CertSplit2.cert_suffix 189 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 731666828118296493353657159509164348060031804403445021588498630464462113082050849243726216309914 189)))))))))) MailletCert379D.A MailletCert379B9.B9 (MailletCert379B10.B10 ++ (MailletCert379B11.B11)) MailletCert379B9.blk
    (CertSplit2.cert_suffix 189 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 731666828118296493353657159509164348060031804403445021588498630464462113082050849243726216309914 189))))))))))) MailletCert379D.A MailletCert379B10.B10 (MailletCert379B11.B11) MailletCert379B10.blk
    (CertSplit2.cert_last 189 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 731666828118296493353657159509164348060031804403445021588498630464462113082050849243726216309914 189)))))))))))) MailletCert379D.A MailletCert379B11.B11 MailletCert379B11.blk rfl)))))))))))

theorem d_ne : (731666828118296493353657159509164348060031804403445021588498630464462113082050849243726216309914 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 189 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 189) (h0 : mv A g = zeros 189) : g = zeros 189 :=
  kernel_zero 189 731666828118296493353657159509164348060031804403445021588498630464462113082050849243726216309914 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 378 189 = true := rfl

/-- **Balanced ⇒ pairs for p = 379.** A list with entries in (0, 379) that is balanced for 1 ≤ t ≤ 189
    has as many copies of x as of 379 − x for every 1 ≤ x ≤ 189 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 379)
    (hb : ∀ t, 1 ≤ t → t < 1 + 189 → tsum 379 t c + tsum 379 t c = c.length * 379) :
    (rng 1 189).all (fun x => Nat.beq (cnt x c) (cnt (379 - x) c)) = true :=
  pairs_of_bal 378 189 731666828118296493353657159509164348060031804403445021588498630464462113082050849243726216309914 d_ne A B len cert A_def delta c hr hb

end MailletCert379

#print axioms MailletCert379.A_def
#print axioms MailletCert379.len
#print axioms MailletCert379.cert
#print axioms MailletCert379.d_ne
#print axioms MailletCert379.kernel
#print axioms MailletCert379.delta
#print axioms MailletCert379.pairs
