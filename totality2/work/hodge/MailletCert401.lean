/-
  hodge/MailletCert401.lean — T41 (goals G849b, G849c, G849g): for p = 401 the 200 × 200 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 200) is invertible over ℚ: an integer matrix B (assembled from 13 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 852956637431469858065296158572852709162524538748805178345373581488834279551198499943413475533878644132818 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 401) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert401B0
import hodge.MailletCert401B1
import hodge.MailletCert401B2
import hodge.MailletCert401B3
import hodge.MailletCert401B4
import hodge.MailletCert401B5
import hodge.MailletCert401B6
import hodge.MailletCert401B7
import hodge.MailletCert401B8
import hodge.MailletCert401B9
import hodge.MailletCert401B10
import hodge.MailletCert401B11
import hodge.MailletCert401B12

set_option maxHeartbeats 0

namespace MailletCert401
open MailletLin MailletBridge

def A : List (List Int) := MailletCert401D.A
def B : List (List Int) := MailletCert401B0.B0 ++ (MailletCert401B1.B1 ++ (MailletCert401B2.B2 ++ (MailletCert401B3.B3 ++ (MailletCert401B4.B4 ++ (MailletCert401B5.B5 ++ (MailletCert401B6.B6 ++ (MailletCert401B7.B7 ++ (MailletCert401B8.B8 ++ (MailletCert401B9.B9 ++ (MailletCert401B10.B10 ++ (MailletCert401B11.B11 ++ (MailletCert401B12.B12))))))))))))

theorem A_def : A = (rng 1 200).map (fun t => rowA (400 + 1) t (rng 1 200)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 200 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 200 B A = sid 852956637431469858065296158572852709162524538748805178345373581488834279551198499943413475533878644132818 200 :=
  CertSplit2.cert_suffix 200 16 (sid 852956637431469858065296158572852709162524538748805178345373581488834279551198499943413475533878644132818 200) MailletCert401D.A MailletCert401B0.B0 (MailletCert401B1.B1 ++ (MailletCert401B2.B2 ++ (MailletCert401B3.B3 ++ (MailletCert401B4.B4 ++ (MailletCert401B5.B5 ++ (MailletCert401B6.B6 ++ (MailletCert401B7.B7 ++ (MailletCert401B8.B8 ++ (MailletCert401B9.B9 ++ (MailletCert401B10.B10 ++ (MailletCert401B11.B11 ++ (MailletCert401B12.B12)))))))))))) MailletCert401B0.blk
    (CertSplit2.cert_suffix 200 16 (List.drop 16 (sid 852956637431469858065296158572852709162524538748805178345373581488834279551198499943413475533878644132818 200)) MailletCert401D.A MailletCert401B1.B1 (MailletCert401B2.B2 ++ (MailletCert401B3.B3 ++ (MailletCert401B4.B4 ++ (MailletCert401B5.B5 ++ (MailletCert401B6.B6 ++ (MailletCert401B7.B7 ++ (MailletCert401B8.B8 ++ (MailletCert401B9.B9 ++ (MailletCert401B10.B10 ++ (MailletCert401B11.B11 ++ (MailletCert401B12.B12))))))))))) MailletCert401B1.blk
    (CertSplit2.cert_suffix 200 16 (List.drop 16 (List.drop 16 (sid 852956637431469858065296158572852709162524538748805178345373581488834279551198499943413475533878644132818 200))) MailletCert401D.A MailletCert401B2.B2 (MailletCert401B3.B3 ++ (MailletCert401B4.B4 ++ (MailletCert401B5.B5 ++ (MailletCert401B6.B6 ++ (MailletCert401B7.B7 ++ (MailletCert401B8.B8 ++ (MailletCert401B9.B9 ++ (MailletCert401B10.B10 ++ (MailletCert401B11.B11 ++ (MailletCert401B12.B12)))))))))) MailletCert401B2.blk
    (CertSplit2.cert_suffix 200 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 852956637431469858065296158572852709162524538748805178345373581488834279551198499943413475533878644132818 200)))) MailletCert401D.A MailletCert401B3.B3 (MailletCert401B4.B4 ++ (MailletCert401B5.B5 ++ (MailletCert401B6.B6 ++ (MailletCert401B7.B7 ++ (MailletCert401B8.B8 ++ (MailletCert401B9.B9 ++ (MailletCert401B10.B10 ++ (MailletCert401B11.B11 ++ (MailletCert401B12.B12))))))))) MailletCert401B3.blk
    (CertSplit2.cert_suffix 200 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 852956637431469858065296158572852709162524538748805178345373581488834279551198499943413475533878644132818 200))))) MailletCert401D.A MailletCert401B4.B4 (MailletCert401B5.B5 ++ (MailletCert401B6.B6 ++ (MailletCert401B7.B7 ++ (MailletCert401B8.B8 ++ (MailletCert401B9.B9 ++ (MailletCert401B10.B10 ++ (MailletCert401B11.B11 ++ (MailletCert401B12.B12)))))))) MailletCert401B4.blk
    (CertSplit2.cert_suffix 200 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 852956637431469858065296158572852709162524538748805178345373581488834279551198499943413475533878644132818 200)))))) MailletCert401D.A MailletCert401B5.B5 (MailletCert401B6.B6 ++ (MailletCert401B7.B7 ++ (MailletCert401B8.B8 ++ (MailletCert401B9.B9 ++ (MailletCert401B10.B10 ++ (MailletCert401B11.B11 ++ (MailletCert401B12.B12))))))) MailletCert401B5.blk
    (CertSplit2.cert_suffix 200 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 852956637431469858065296158572852709162524538748805178345373581488834279551198499943413475533878644132818 200))))))) MailletCert401D.A MailletCert401B6.B6 (MailletCert401B7.B7 ++ (MailletCert401B8.B8 ++ (MailletCert401B9.B9 ++ (MailletCert401B10.B10 ++ (MailletCert401B11.B11 ++ (MailletCert401B12.B12)))))) MailletCert401B6.blk
    (CertSplit2.cert_suffix 200 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 852956637431469858065296158572852709162524538748805178345373581488834279551198499943413475533878644132818 200)))))))) MailletCert401D.A MailletCert401B7.B7 (MailletCert401B8.B8 ++ (MailletCert401B9.B9 ++ (MailletCert401B10.B10 ++ (MailletCert401B11.B11 ++ (MailletCert401B12.B12))))) MailletCert401B7.blk
    (CertSplit2.cert_suffix 200 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 852956637431469858065296158572852709162524538748805178345373581488834279551198499943413475533878644132818 200))))))))) MailletCert401D.A MailletCert401B8.B8 (MailletCert401B9.B9 ++ (MailletCert401B10.B10 ++ (MailletCert401B11.B11 ++ (MailletCert401B12.B12)))) MailletCert401B8.blk
    (CertSplit2.cert_suffix 200 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 852956637431469858065296158572852709162524538748805178345373581488834279551198499943413475533878644132818 200)))))))))) MailletCert401D.A MailletCert401B9.B9 (MailletCert401B10.B10 ++ (MailletCert401B11.B11 ++ (MailletCert401B12.B12))) MailletCert401B9.blk
    (CertSplit2.cert_suffix 200 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 852956637431469858065296158572852709162524538748805178345373581488834279551198499943413475533878644132818 200))))))))))) MailletCert401D.A MailletCert401B10.B10 (MailletCert401B11.B11 ++ (MailletCert401B12.B12)) MailletCert401B10.blk
    (CertSplit2.cert_suffix 200 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 852956637431469858065296158572852709162524538748805178345373581488834279551198499943413475533878644132818 200)))))))))))) MailletCert401D.A MailletCert401B11.B11 (MailletCert401B12.B12) MailletCert401B11.blk
    (CertSplit2.cert_last 200 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 852956637431469858065296158572852709162524538748805178345373581488834279551198499943413475533878644132818 200))))))))))))) MailletCert401D.A MailletCert401B12.B12 MailletCert401B12.blk rfl))))))))))))

theorem d_ne : (852956637431469858065296158572852709162524538748805178345373581488834279551198499943413475533878644132818 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 200 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 200) (h0 : mv A g = zeros 200) : g = zeros 200 :=
  kernel_zero 200 852956637431469858065296158572852709162524538748805178345373581488834279551198499943413475533878644132818 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 400 200 = true := rfl

/-- **Balanced ⇒ pairs for p = 401.** A list with entries in (0, 401) that is balanced for 1 ≤ t ≤ 200
    has as many copies of x as of 401 − x for every 1 ≤ x ≤ 200 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 401)
    (hb : ∀ t, 1 ≤ t → t < 1 + 200 → tsum 401 t c + tsum 401 t c = c.length * 401) :
    (rng 1 200).all (fun x => Nat.beq (cnt x c) (cnt (401 - x) c)) = true :=
  pairs_of_bal 400 200 852956637431469858065296158572852709162524538748805178345373581488834279551198499943413475533878644132818 d_ne A B len cert A_def delta c hr hb

end MailletCert401

#print axioms MailletCert401.A_def
#print axioms MailletCert401.len
#print axioms MailletCert401.cert
#print axioms MailletCert401.d_ne
#print axioms MailletCert401.kernel
#print axioms MailletCert401.delta
#print axioms MailletCert401.pairs
