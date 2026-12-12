/-
  hodge/MailletCert307.lean — T41 (goals G849b, G849c, G849g): for p = 307 the 153 × 153 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 153) is invertible over ℚ: an integer matrix B (assembled from 10 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 48045491274054700246746862319796879701008037546434094260930984952322538722 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 307) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert307B0
import hodge.MailletCert307B1
import hodge.MailletCert307B2
import hodge.MailletCert307B3
import hodge.MailletCert307B4
import hodge.MailletCert307B5
import hodge.MailletCert307B6
import hodge.MailletCert307B7
import hodge.MailletCert307B8
import hodge.MailletCert307B9

set_option maxHeartbeats 0

namespace MailletCert307
open MailletLin MailletBridge

def A : List (List Int) := MailletCert307D.A
def B : List (List Int) := MailletCert307B0.B0 ++ (MailletCert307B1.B1 ++ (MailletCert307B2.B2 ++ (MailletCert307B3.B3 ++ (MailletCert307B4.B4 ++ (MailletCert307B5.B5 ++ (MailletCert307B6.B6 ++ (MailletCert307B7.B7 ++ (MailletCert307B8.B8 ++ (MailletCert307B9.B9)))))))))

theorem A_def : A = (rng 1 153).map (fun t => rowA (306 + 1) t (rng 1 153)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 153 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 153 B A = sid 48045491274054700246746862319796879701008037546434094260930984952322538722 153 :=
  CertSplit2.cert_suffix 153 16 (sid 48045491274054700246746862319796879701008037546434094260930984952322538722 153) MailletCert307D.A MailletCert307B0.B0 (MailletCert307B1.B1 ++ (MailletCert307B2.B2 ++ (MailletCert307B3.B3 ++ (MailletCert307B4.B4 ++ (MailletCert307B5.B5 ++ (MailletCert307B6.B6 ++ (MailletCert307B7.B7 ++ (MailletCert307B8.B8 ++ (MailletCert307B9.B9))))))))) MailletCert307B0.blk
    (CertSplit2.cert_suffix 153 16 (List.drop 16 (sid 48045491274054700246746862319796879701008037546434094260930984952322538722 153)) MailletCert307D.A MailletCert307B1.B1 (MailletCert307B2.B2 ++ (MailletCert307B3.B3 ++ (MailletCert307B4.B4 ++ (MailletCert307B5.B5 ++ (MailletCert307B6.B6 ++ (MailletCert307B7.B7 ++ (MailletCert307B8.B8 ++ (MailletCert307B9.B9)))))))) MailletCert307B1.blk
    (CertSplit2.cert_suffix 153 16 (List.drop 16 (List.drop 16 (sid 48045491274054700246746862319796879701008037546434094260930984952322538722 153))) MailletCert307D.A MailletCert307B2.B2 (MailletCert307B3.B3 ++ (MailletCert307B4.B4 ++ (MailletCert307B5.B5 ++ (MailletCert307B6.B6 ++ (MailletCert307B7.B7 ++ (MailletCert307B8.B8 ++ (MailletCert307B9.B9))))))) MailletCert307B2.blk
    (CertSplit2.cert_suffix 153 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 48045491274054700246746862319796879701008037546434094260930984952322538722 153)))) MailletCert307D.A MailletCert307B3.B3 (MailletCert307B4.B4 ++ (MailletCert307B5.B5 ++ (MailletCert307B6.B6 ++ (MailletCert307B7.B7 ++ (MailletCert307B8.B8 ++ (MailletCert307B9.B9)))))) MailletCert307B3.blk
    (CertSplit2.cert_suffix 153 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 48045491274054700246746862319796879701008037546434094260930984952322538722 153))))) MailletCert307D.A MailletCert307B4.B4 (MailletCert307B5.B5 ++ (MailletCert307B6.B6 ++ (MailletCert307B7.B7 ++ (MailletCert307B8.B8 ++ (MailletCert307B9.B9))))) MailletCert307B4.blk
    (CertSplit2.cert_suffix 153 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 48045491274054700246746862319796879701008037546434094260930984952322538722 153)))))) MailletCert307D.A MailletCert307B5.B5 (MailletCert307B6.B6 ++ (MailletCert307B7.B7 ++ (MailletCert307B8.B8 ++ (MailletCert307B9.B9)))) MailletCert307B5.blk
    (CertSplit2.cert_suffix 153 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 48045491274054700246746862319796879701008037546434094260930984952322538722 153))))))) MailletCert307D.A MailletCert307B6.B6 (MailletCert307B7.B7 ++ (MailletCert307B8.B8 ++ (MailletCert307B9.B9))) MailletCert307B6.blk
    (CertSplit2.cert_suffix 153 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 48045491274054700246746862319796879701008037546434094260930984952322538722 153)))))))) MailletCert307D.A MailletCert307B7.B7 (MailletCert307B8.B8 ++ (MailletCert307B9.B9)) MailletCert307B7.blk
    (CertSplit2.cert_suffix 153 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 48045491274054700246746862319796879701008037546434094260930984952322538722 153))))))))) MailletCert307D.A MailletCert307B8.B8 (MailletCert307B9.B9) MailletCert307B8.blk
    (CertSplit2.cert_last 153 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 48045491274054700246746862319796879701008037546434094260930984952322538722 153)))))))))) MailletCert307D.A MailletCert307B9.B9 MailletCert307B9.blk rfl)))))))))

theorem d_ne : (48045491274054700246746862319796879701008037546434094260930984952322538722 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 153 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 153) (h0 : mv A g = zeros 153) : g = zeros 153 :=
  kernel_zero 153 48045491274054700246746862319796879701008037546434094260930984952322538722 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 306 153 = true := rfl

/-- **Balanced ⇒ pairs for p = 307.** A list with entries in (0, 307) that is balanced for 1 ≤ t ≤ 153
    has as many copies of x as of 307 − x for every 1 ≤ x ≤ 153 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 307)
    (hb : ∀ t, 1 ≤ t → t < 1 + 153 → tsum 307 t c + tsum 307 t c = c.length * 307) :
    (rng 1 153).all (fun x => Nat.beq (cnt x c) (cnt (307 - x) c)) = true :=
  pairs_of_bal 306 153 48045491274054700246746862319796879701008037546434094260930984952322538722 d_ne A B len cert A_def delta c hr hb

end MailletCert307

#print axioms MailletCert307.A_def
#print axioms MailletCert307.len
#print axioms MailletCert307.cert
#print axioms MailletCert307.d_ne
#print axioms MailletCert307.kernel
#print axioms MailletCert307.delta
#print axioms MailletCert307.pairs
