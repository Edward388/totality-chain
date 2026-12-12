/-
  hodge/MailletCert389.lean — T41 (goals G849b, G849c, G849g): for p = 389 the 194 × 194 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 194) is invertible over ℚ: an integer matrix B (assembled from 13 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 1229089924982262881352794089585462484416804048249398837846888959076441031465924428846864763168870141522 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 389) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert389B0
import hodge.MailletCert389B1
import hodge.MailletCert389B2
import hodge.MailletCert389B3
import hodge.MailletCert389B4
import hodge.MailletCert389B5
import hodge.MailletCert389B6
import hodge.MailletCert389B7
import hodge.MailletCert389B8
import hodge.MailletCert389B9
import hodge.MailletCert389B10
import hodge.MailletCert389B11
import hodge.MailletCert389B12

set_option maxHeartbeats 0

namespace MailletCert389
open MailletLin MailletBridge

def A : List (List Int) := MailletCert389D.A
def B : List (List Int) := MailletCert389B0.B0 ++ (MailletCert389B1.B1 ++ (MailletCert389B2.B2 ++ (MailletCert389B3.B3 ++ (MailletCert389B4.B4 ++ (MailletCert389B5.B5 ++ (MailletCert389B6.B6 ++ (MailletCert389B7.B7 ++ (MailletCert389B8.B8 ++ (MailletCert389B9.B9 ++ (MailletCert389B10.B10 ++ (MailletCert389B11.B11 ++ (MailletCert389B12.B12))))))))))))

theorem A_def : A = (rng 1 194).map (fun t => rowA (388 + 1) t (rng 1 194)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 194 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 194 B A = sid 1229089924982262881352794089585462484416804048249398837846888959076441031465924428846864763168870141522 194 :=
  CertSplit2.cert_suffix 194 16 (sid 1229089924982262881352794089585462484416804048249398837846888959076441031465924428846864763168870141522 194) MailletCert389D.A MailletCert389B0.B0 (MailletCert389B1.B1 ++ (MailletCert389B2.B2 ++ (MailletCert389B3.B3 ++ (MailletCert389B4.B4 ++ (MailletCert389B5.B5 ++ (MailletCert389B6.B6 ++ (MailletCert389B7.B7 ++ (MailletCert389B8.B8 ++ (MailletCert389B9.B9 ++ (MailletCert389B10.B10 ++ (MailletCert389B11.B11 ++ (MailletCert389B12.B12)))))))))))) MailletCert389B0.blk
    (CertSplit2.cert_suffix 194 16 (List.drop 16 (sid 1229089924982262881352794089585462484416804048249398837846888959076441031465924428846864763168870141522 194)) MailletCert389D.A MailletCert389B1.B1 (MailletCert389B2.B2 ++ (MailletCert389B3.B3 ++ (MailletCert389B4.B4 ++ (MailletCert389B5.B5 ++ (MailletCert389B6.B6 ++ (MailletCert389B7.B7 ++ (MailletCert389B8.B8 ++ (MailletCert389B9.B9 ++ (MailletCert389B10.B10 ++ (MailletCert389B11.B11 ++ (MailletCert389B12.B12))))))))))) MailletCert389B1.blk
    (CertSplit2.cert_suffix 194 16 (List.drop 16 (List.drop 16 (sid 1229089924982262881352794089585462484416804048249398837846888959076441031465924428846864763168870141522 194))) MailletCert389D.A MailletCert389B2.B2 (MailletCert389B3.B3 ++ (MailletCert389B4.B4 ++ (MailletCert389B5.B5 ++ (MailletCert389B6.B6 ++ (MailletCert389B7.B7 ++ (MailletCert389B8.B8 ++ (MailletCert389B9.B9 ++ (MailletCert389B10.B10 ++ (MailletCert389B11.B11 ++ (MailletCert389B12.B12)))))))))) MailletCert389B2.blk
    (CertSplit2.cert_suffix 194 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 1229089924982262881352794089585462484416804048249398837846888959076441031465924428846864763168870141522 194)))) MailletCert389D.A MailletCert389B3.B3 (MailletCert389B4.B4 ++ (MailletCert389B5.B5 ++ (MailletCert389B6.B6 ++ (MailletCert389B7.B7 ++ (MailletCert389B8.B8 ++ (MailletCert389B9.B9 ++ (MailletCert389B10.B10 ++ (MailletCert389B11.B11 ++ (MailletCert389B12.B12))))))))) MailletCert389B3.blk
    (CertSplit2.cert_suffix 194 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 1229089924982262881352794089585462484416804048249398837846888959076441031465924428846864763168870141522 194))))) MailletCert389D.A MailletCert389B4.B4 (MailletCert389B5.B5 ++ (MailletCert389B6.B6 ++ (MailletCert389B7.B7 ++ (MailletCert389B8.B8 ++ (MailletCert389B9.B9 ++ (MailletCert389B10.B10 ++ (MailletCert389B11.B11 ++ (MailletCert389B12.B12)))))))) MailletCert389B4.blk
    (CertSplit2.cert_suffix 194 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 1229089924982262881352794089585462484416804048249398837846888959076441031465924428846864763168870141522 194)))))) MailletCert389D.A MailletCert389B5.B5 (MailletCert389B6.B6 ++ (MailletCert389B7.B7 ++ (MailletCert389B8.B8 ++ (MailletCert389B9.B9 ++ (MailletCert389B10.B10 ++ (MailletCert389B11.B11 ++ (MailletCert389B12.B12))))))) MailletCert389B5.blk
    (CertSplit2.cert_suffix 194 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 1229089924982262881352794089585462484416804048249398837846888959076441031465924428846864763168870141522 194))))))) MailletCert389D.A MailletCert389B6.B6 (MailletCert389B7.B7 ++ (MailletCert389B8.B8 ++ (MailletCert389B9.B9 ++ (MailletCert389B10.B10 ++ (MailletCert389B11.B11 ++ (MailletCert389B12.B12)))))) MailletCert389B6.blk
    (CertSplit2.cert_suffix 194 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 1229089924982262881352794089585462484416804048249398837846888959076441031465924428846864763168870141522 194)))))))) MailletCert389D.A MailletCert389B7.B7 (MailletCert389B8.B8 ++ (MailletCert389B9.B9 ++ (MailletCert389B10.B10 ++ (MailletCert389B11.B11 ++ (MailletCert389B12.B12))))) MailletCert389B7.blk
    (CertSplit2.cert_suffix 194 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 1229089924982262881352794089585462484416804048249398837846888959076441031465924428846864763168870141522 194))))))))) MailletCert389D.A MailletCert389B8.B8 (MailletCert389B9.B9 ++ (MailletCert389B10.B10 ++ (MailletCert389B11.B11 ++ (MailletCert389B12.B12)))) MailletCert389B8.blk
    (CertSplit2.cert_suffix 194 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 1229089924982262881352794089585462484416804048249398837846888959076441031465924428846864763168870141522 194)))))))))) MailletCert389D.A MailletCert389B9.B9 (MailletCert389B10.B10 ++ (MailletCert389B11.B11 ++ (MailletCert389B12.B12))) MailletCert389B9.blk
    (CertSplit2.cert_suffix 194 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 1229089924982262881352794089585462484416804048249398837846888959076441031465924428846864763168870141522 194))))))))))) MailletCert389D.A MailletCert389B10.B10 (MailletCert389B11.B11 ++ (MailletCert389B12.B12)) MailletCert389B10.blk
    (CertSplit2.cert_suffix 194 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 1229089924982262881352794089585462484416804048249398837846888959076441031465924428846864763168870141522 194)))))))))))) MailletCert389D.A MailletCert389B11.B11 (MailletCert389B12.B12) MailletCert389B11.blk
    (CertSplit2.cert_last 194 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 1229089924982262881352794089585462484416804048249398837846888959076441031465924428846864763168870141522 194))))))))))))) MailletCert389D.A MailletCert389B12.B12 MailletCert389B12.blk rfl))))))))))))

theorem d_ne : (1229089924982262881352794089585462484416804048249398837846888959076441031465924428846864763168870141522 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 194 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 194) (h0 : mv A g = zeros 194) : g = zeros 194 :=
  kernel_zero 194 1229089924982262881352794089585462484416804048249398837846888959076441031465924428846864763168870141522 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 388 194 = true := rfl

/-- **Balanced ⇒ pairs for p = 389.** A list with entries in (0, 389) that is balanced for 1 ≤ t ≤ 194
    has as many copies of x as of 389 − x for every 1 ≤ x ≤ 194 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 389)
    (hb : ∀ t, 1 ≤ t → t < 1 + 194 → tsum 389 t c + tsum 389 t c = c.length * 389) :
    (rng 1 194).all (fun x => Nat.beq (cnt x c) (cnt (389 - x) c)) = true :=
  pairs_of_bal 388 194 1229089924982262881352794089585462484416804048249398837846888959076441031465924428846864763168870141522 d_ne A B len cert A_def delta c hr hb

end MailletCert389

#print axioms MailletCert389.A_def
#print axioms MailletCert389.len
#print axioms MailletCert389.cert
#print axioms MailletCert389.d_ne
#print axioms MailletCert389.kernel
#print axioms MailletCert389.delta
#print axioms MailletCert389.pairs
