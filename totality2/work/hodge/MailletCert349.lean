/-
  hodge/MailletCert349.lean — T41 (goals G849b, G849c, G849g): for p = 349 the 174 × 174 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 174) is invertible over ℚ: an integer matrix B (assembled from 11 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 1318597255387823605779461509571900430372156164553462251196709953180755408167052753737460 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 349) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert349B0
import hodge.MailletCert349B1
import hodge.MailletCert349B2
import hodge.MailletCert349B3
import hodge.MailletCert349B4
import hodge.MailletCert349B5
import hodge.MailletCert349B6
import hodge.MailletCert349B7
import hodge.MailletCert349B8
import hodge.MailletCert349B9
import hodge.MailletCert349B10

set_option maxHeartbeats 0

namespace MailletCert349
open MailletLin MailletBridge

def A : List (List Int) := MailletCert349D.A
def B : List (List Int) := MailletCert349B0.B0 ++ (MailletCert349B1.B1 ++ (MailletCert349B2.B2 ++ (MailletCert349B3.B3 ++ (MailletCert349B4.B4 ++ (MailletCert349B5.B5 ++ (MailletCert349B6.B6 ++ (MailletCert349B7.B7 ++ (MailletCert349B8.B8 ++ (MailletCert349B9.B9 ++ (MailletCert349B10.B10))))))))))

theorem A_def : A = (rng 1 174).map (fun t => rowA (348 + 1) t (rng 1 174)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 174 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 174 B A = sid 1318597255387823605779461509571900430372156164553462251196709953180755408167052753737460 174 :=
  CertSplit2.cert_suffix 174 16 (sid 1318597255387823605779461509571900430372156164553462251196709953180755408167052753737460 174) MailletCert349D.A MailletCert349B0.B0 (MailletCert349B1.B1 ++ (MailletCert349B2.B2 ++ (MailletCert349B3.B3 ++ (MailletCert349B4.B4 ++ (MailletCert349B5.B5 ++ (MailletCert349B6.B6 ++ (MailletCert349B7.B7 ++ (MailletCert349B8.B8 ++ (MailletCert349B9.B9 ++ (MailletCert349B10.B10)))))))))) MailletCert349B0.blk
    (CertSplit2.cert_suffix 174 16 (List.drop 16 (sid 1318597255387823605779461509571900430372156164553462251196709953180755408167052753737460 174)) MailletCert349D.A MailletCert349B1.B1 (MailletCert349B2.B2 ++ (MailletCert349B3.B3 ++ (MailletCert349B4.B4 ++ (MailletCert349B5.B5 ++ (MailletCert349B6.B6 ++ (MailletCert349B7.B7 ++ (MailletCert349B8.B8 ++ (MailletCert349B9.B9 ++ (MailletCert349B10.B10))))))))) MailletCert349B1.blk
    (CertSplit2.cert_suffix 174 16 (List.drop 16 (List.drop 16 (sid 1318597255387823605779461509571900430372156164553462251196709953180755408167052753737460 174))) MailletCert349D.A MailletCert349B2.B2 (MailletCert349B3.B3 ++ (MailletCert349B4.B4 ++ (MailletCert349B5.B5 ++ (MailletCert349B6.B6 ++ (MailletCert349B7.B7 ++ (MailletCert349B8.B8 ++ (MailletCert349B9.B9 ++ (MailletCert349B10.B10)))))))) MailletCert349B2.blk
    (CertSplit2.cert_suffix 174 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 1318597255387823605779461509571900430372156164553462251196709953180755408167052753737460 174)))) MailletCert349D.A MailletCert349B3.B3 (MailletCert349B4.B4 ++ (MailletCert349B5.B5 ++ (MailletCert349B6.B6 ++ (MailletCert349B7.B7 ++ (MailletCert349B8.B8 ++ (MailletCert349B9.B9 ++ (MailletCert349B10.B10))))))) MailletCert349B3.blk
    (CertSplit2.cert_suffix 174 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 1318597255387823605779461509571900430372156164553462251196709953180755408167052753737460 174))))) MailletCert349D.A MailletCert349B4.B4 (MailletCert349B5.B5 ++ (MailletCert349B6.B6 ++ (MailletCert349B7.B7 ++ (MailletCert349B8.B8 ++ (MailletCert349B9.B9 ++ (MailletCert349B10.B10)))))) MailletCert349B4.blk
    (CertSplit2.cert_suffix 174 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 1318597255387823605779461509571900430372156164553462251196709953180755408167052753737460 174)))))) MailletCert349D.A MailletCert349B5.B5 (MailletCert349B6.B6 ++ (MailletCert349B7.B7 ++ (MailletCert349B8.B8 ++ (MailletCert349B9.B9 ++ (MailletCert349B10.B10))))) MailletCert349B5.blk
    (CertSplit2.cert_suffix 174 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 1318597255387823605779461509571900430372156164553462251196709953180755408167052753737460 174))))))) MailletCert349D.A MailletCert349B6.B6 (MailletCert349B7.B7 ++ (MailletCert349B8.B8 ++ (MailletCert349B9.B9 ++ (MailletCert349B10.B10)))) MailletCert349B6.blk
    (CertSplit2.cert_suffix 174 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 1318597255387823605779461509571900430372156164553462251196709953180755408167052753737460 174)))))))) MailletCert349D.A MailletCert349B7.B7 (MailletCert349B8.B8 ++ (MailletCert349B9.B9 ++ (MailletCert349B10.B10))) MailletCert349B7.blk
    (CertSplit2.cert_suffix 174 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 1318597255387823605779461509571900430372156164553462251196709953180755408167052753737460 174))))))))) MailletCert349D.A MailletCert349B8.B8 (MailletCert349B9.B9 ++ (MailletCert349B10.B10)) MailletCert349B8.blk
    (CertSplit2.cert_suffix 174 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 1318597255387823605779461509571900430372156164553462251196709953180755408167052753737460 174)))))))))) MailletCert349D.A MailletCert349B9.B9 (MailletCert349B10.B10) MailletCert349B9.blk
    (CertSplit2.cert_last 174 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 1318597255387823605779461509571900430372156164553462251196709953180755408167052753737460 174))))))))))) MailletCert349D.A MailletCert349B10.B10 MailletCert349B10.blk rfl))))))))))

theorem d_ne : (1318597255387823605779461509571900430372156164553462251196709953180755408167052753737460 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 174 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 174) (h0 : mv A g = zeros 174) : g = zeros 174 :=
  kernel_zero 174 1318597255387823605779461509571900430372156164553462251196709953180755408167052753737460 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 348 174 = true := rfl

/-- **Balanced ⇒ pairs for p = 349.** A list with entries in (0, 349) that is balanced for 1 ≤ t ≤ 174
    has as many copies of x as of 349 − x for every 1 ≤ x ≤ 174 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 349)
    (hb : ∀ t, 1 ≤ t → t < 1 + 174 → tsum 349 t c + tsum 349 t c = c.length * 349) :
    (rng 1 174).all (fun x => Nat.beq (cnt x c) (cnt (349 - x) c)) = true :=
  pairs_of_bal 348 174 1318597255387823605779461509571900430372156164553462251196709953180755408167052753737460 d_ne A B len cert A_def delta c hr hb

end MailletCert349

#print axioms MailletCert349.A_def
#print axioms MailletCert349.len
#print axioms MailletCert349.cert
#print axioms MailletCert349.d_ne
#print axioms MailletCert349.kernel
#print axioms MailletCert349.delta
#print axioms MailletCert349.pairs
