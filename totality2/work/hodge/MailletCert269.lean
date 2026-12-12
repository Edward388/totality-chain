/-
  hodge/MailletCert269.lean — T41 (goals G849b, G849c, G849g): for p = 269 the 134 × 134 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 134) is invertible over ℚ: an integer matrix B (assembled from 9 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 20109983426558853810667242172693825805622189832099613427425042 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 269) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert269B0
import hodge.MailletCert269B1
import hodge.MailletCert269B2
import hodge.MailletCert269B3
import hodge.MailletCert269B4
import hodge.MailletCert269B5
import hodge.MailletCert269B6
import hodge.MailletCert269B7
import hodge.MailletCert269B8

set_option maxHeartbeats 0

namespace MailletCert269
open MailletLin MailletBridge

def A : List (List Int) := MailletCert269D.A
def B : List (List Int) := MailletCert269B0.B0 ++ (MailletCert269B1.B1 ++ (MailletCert269B2.B2 ++ (MailletCert269B3.B3 ++ (MailletCert269B4.B4 ++ (MailletCert269B5.B5 ++ (MailletCert269B6.B6 ++ (MailletCert269B7.B7 ++ (MailletCert269B8.B8))))))))

theorem A_def : A = (rng 1 134).map (fun t => rowA (268 + 1) t (rng 1 134)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 134 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 134 B A = sid 20109983426558853810667242172693825805622189832099613427425042 134 :=
  CertSplit2.cert_suffix 134 16 (sid 20109983426558853810667242172693825805622189832099613427425042 134) MailletCert269D.A MailletCert269B0.B0 (MailletCert269B1.B1 ++ (MailletCert269B2.B2 ++ (MailletCert269B3.B3 ++ (MailletCert269B4.B4 ++ (MailletCert269B5.B5 ++ (MailletCert269B6.B6 ++ (MailletCert269B7.B7 ++ (MailletCert269B8.B8)))))))) MailletCert269B0.blk
    (CertSplit2.cert_suffix 134 16 (List.drop 16 (sid 20109983426558853810667242172693825805622189832099613427425042 134)) MailletCert269D.A MailletCert269B1.B1 (MailletCert269B2.B2 ++ (MailletCert269B3.B3 ++ (MailletCert269B4.B4 ++ (MailletCert269B5.B5 ++ (MailletCert269B6.B6 ++ (MailletCert269B7.B7 ++ (MailletCert269B8.B8))))))) MailletCert269B1.blk
    (CertSplit2.cert_suffix 134 16 (List.drop 16 (List.drop 16 (sid 20109983426558853810667242172693825805622189832099613427425042 134))) MailletCert269D.A MailletCert269B2.B2 (MailletCert269B3.B3 ++ (MailletCert269B4.B4 ++ (MailletCert269B5.B5 ++ (MailletCert269B6.B6 ++ (MailletCert269B7.B7 ++ (MailletCert269B8.B8)))))) MailletCert269B2.blk
    (CertSplit2.cert_suffix 134 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 20109983426558853810667242172693825805622189832099613427425042 134)))) MailletCert269D.A MailletCert269B3.B3 (MailletCert269B4.B4 ++ (MailletCert269B5.B5 ++ (MailletCert269B6.B6 ++ (MailletCert269B7.B7 ++ (MailletCert269B8.B8))))) MailletCert269B3.blk
    (CertSplit2.cert_suffix 134 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 20109983426558853810667242172693825805622189832099613427425042 134))))) MailletCert269D.A MailletCert269B4.B4 (MailletCert269B5.B5 ++ (MailletCert269B6.B6 ++ (MailletCert269B7.B7 ++ (MailletCert269B8.B8)))) MailletCert269B4.blk
    (CertSplit2.cert_suffix 134 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 20109983426558853810667242172693825805622189832099613427425042 134)))))) MailletCert269D.A MailletCert269B5.B5 (MailletCert269B6.B6 ++ (MailletCert269B7.B7 ++ (MailletCert269B8.B8))) MailletCert269B5.blk
    (CertSplit2.cert_suffix 134 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 20109983426558853810667242172693825805622189832099613427425042 134))))))) MailletCert269D.A MailletCert269B6.B6 (MailletCert269B7.B7 ++ (MailletCert269B8.B8)) MailletCert269B6.blk
    (CertSplit2.cert_suffix 134 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 20109983426558853810667242172693825805622189832099613427425042 134)))))))) MailletCert269D.A MailletCert269B7.B7 (MailletCert269B8.B8) MailletCert269B7.blk
    (CertSplit2.cert_last 134 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 20109983426558853810667242172693825805622189832099613427425042 134))))))))) MailletCert269D.A MailletCert269B8.B8 MailletCert269B8.blk rfl))))))))

theorem d_ne : (20109983426558853810667242172693825805622189832099613427425042 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 134 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 134) (h0 : mv A g = zeros 134) : g = zeros 134 :=
  kernel_zero 134 20109983426558853810667242172693825805622189832099613427425042 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 268 134 = true := rfl

/-- **Balanced ⇒ pairs for p = 269.** A list with entries in (0, 269) that is balanced for 1 ≤ t ≤ 134
    has as many copies of x as of 269 − x for every 1 ≤ x ≤ 134 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 269)
    (hb : ∀ t, 1 ≤ t → t < 1 + 134 → tsum 269 t c + tsum 269 t c = c.length * 269) :
    (rng 1 134).all (fun x => Nat.beq (cnt x c) (cnt (269 - x) c)) = true :=
  pairs_of_bal 268 134 20109983426558853810667242172693825805622189832099613427425042 d_ne A B len cert A_def delta c hr hb

end MailletCert269

#print axioms MailletCert269.A_def
#print axioms MailletCert269.len
#print axioms MailletCert269.cert
#print axioms MailletCert269.d_ne
#print axioms MailletCert269.kernel
#print axioms MailletCert269.delta
#print axioms MailletCert269.pairs
