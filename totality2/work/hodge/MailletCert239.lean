/-
  hodge/MailletCert239.lean — T41 (goals G849b, G849c, G849g): for p = 239 the 119 × 119 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 119) is invertible over ℚ: an integer matrix B (assembled from 8 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 575173905896001536543547332868222918191721006985080 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 239) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert239B0
import hodge.MailletCert239B1
import hodge.MailletCert239B2
import hodge.MailletCert239B3
import hodge.MailletCert239B4
import hodge.MailletCert239B5
import hodge.MailletCert239B6
import hodge.MailletCert239B7

set_option maxHeartbeats 0

namespace MailletCert239
open MailletLin MailletBridge

def A : List (List Int) := MailletCert239D.A
def B : List (List Int) := MailletCert239B0.B0 ++ (MailletCert239B1.B1 ++ (MailletCert239B2.B2 ++ (MailletCert239B3.B3 ++ (MailletCert239B4.B4 ++ (MailletCert239B5.B5 ++ (MailletCert239B6.B6 ++ (MailletCert239B7.B7)))))))

theorem A_def : A = (rng 1 119).map (fun t => rowA (238 + 1) t (rng 1 119)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 119 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 119 B A = sid 575173905896001536543547332868222918191721006985080 119 :=
  CertSplit2.cert_suffix 119 16 (sid 575173905896001536543547332868222918191721006985080 119) MailletCert239D.A MailletCert239B0.B0 (MailletCert239B1.B1 ++ (MailletCert239B2.B2 ++ (MailletCert239B3.B3 ++ (MailletCert239B4.B4 ++ (MailletCert239B5.B5 ++ (MailletCert239B6.B6 ++ (MailletCert239B7.B7))))))) MailletCert239B0.blk
    (CertSplit2.cert_suffix 119 16 (List.drop 16 (sid 575173905896001536543547332868222918191721006985080 119)) MailletCert239D.A MailletCert239B1.B1 (MailletCert239B2.B2 ++ (MailletCert239B3.B3 ++ (MailletCert239B4.B4 ++ (MailletCert239B5.B5 ++ (MailletCert239B6.B6 ++ (MailletCert239B7.B7)))))) MailletCert239B1.blk
    (CertSplit2.cert_suffix 119 16 (List.drop 16 (List.drop 16 (sid 575173905896001536543547332868222918191721006985080 119))) MailletCert239D.A MailletCert239B2.B2 (MailletCert239B3.B3 ++ (MailletCert239B4.B4 ++ (MailletCert239B5.B5 ++ (MailletCert239B6.B6 ++ (MailletCert239B7.B7))))) MailletCert239B2.blk
    (CertSplit2.cert_suffix 119 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 575173905896001536543547332868222918191721006985080 119)))) MailletCert239D.A MailletCert239B3.B3 (MailletCert239B4.B4 ++ (MailletCert239B5.B5 ++ (MailletCert239B6.B6 ++ (MailletCert239B7.B7)))) MailletCert239B3.blk
    (CertSplit2.cert_suffix 119 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 575173905896001536543547332868222918191721006985080 119))))) MailletCert239D.A MailletCert239B4.B4 (MailletCert239B5.B5 ++ (MailletCert239B6.B6 ++ (MailletCert239B7.B7))) MailletCert239B4.blk
    (CertSplit2.cert_suffix 119 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 575173905896001536543547332868222918191721006985080 119)))))) MailletCert239D.A MailletCert239B5.B5 (MailletCert239B6.B6 ++ (MailletCert239B7.B7)) MailletCert239B5.blk
    (CertSplit2.cert_suffix 119 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 575173905896001536543547332868222918191721006985080 119))))))) MailletCert239D.A MailletCert239B6.B6 (MailletCert239B7.B7) MailletCert239B6.blk
    (CertSplit2.cert_last 119 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 575173905896001536543547332868222918191721006985080 119)))))))) MailletCert239D.A MailletCert239B7.B7 MailletCert239B7.blk rfl)))))))

theorem d_ne : (575173905896001536543547332868222918191721006985080 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 119 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 119) (h0 : mv A g = zeros 119) : g = zeros 119 :=
  kernel_zero 119 575173905896001536543547332868222918191721006985080 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 238 119 = true := rfl

/-- **Balanced ⇒ pairs for p = 239.** A list with entries in (0, 239) that is balanced for 1 ≤ t ≤ 119
    has as many copies of x as of 239 − x for every 1 ≤ x ≤ 119 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 239)
    (hb : ∀ t, 1 ≤ t → t < 1 + 119 → tsum 239 t c + tsum 239 t c = c.length * 239) :
    (rng 1 119).all (fun x => Nat.beq (cnt x c) (cnt (239 - x) c)) = true :=
  pairs_of_bal 238 119 575173905896001536543547332868222918191721006985080 d_ne A B len cert A_def delta c hr hb

end MailletCert239

#print axioms MailletCert239.A_def
#print axioms MailletCert239.len
#print axioms MailletCert239.cert
#print axioms MailletCert239.d_ne
#print axioms MailletCert239.kernel
#print axioms MailletCert239.delta
#print axioms MailletCert239.pairs
