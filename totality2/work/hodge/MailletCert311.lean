/-
  hodge/MailletCert311.lean — T41 (goals G849b, G849c, G849g): for p = 311 the 155 × 155 matrix A[t][x] = 2⟨t x⟩ − p
  (1 ≤ t, x ≤ 155) is invertible over ℚ: an integer matrix B (assembled from 10 row blocks, hodge/CertSplit2) with
  B · A = d · I, d = 2561566951129807895236906456811793990564026617579636602633665286714312476 (tools/maillet_cert_blk.py). With the finite check deltaOK and hodge/MailletBridge: every
  balanced list with entries in (0, 311) is a union of complementary pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletCert311B0
import hodge.MailletCert311B1
import hodge.MailletCert311B2
import hodge.MailletCert311B3
import hodge.MailletCert311B4
import hodge.MailletCert311B5
import hodge.MailletCert311B6
import hodge.MailletCert311B7
import hodge.MailletCert311B8
import hodge.MailletCert311B9

set_option maxHeartbeats 0

namespace MailletCert311
open MailletLin MailletBridge

def A : List (List Int) := MailletCert311D.A
def B : List (List Int) := MailletCert311B0.B0 ++ (MailletCert311B1.B1 ++ (MailletCert311B2.B2 ++ (MailletCert311B3.B3 ++ (MailletCert311B4.B4 ++ (MailletCert311B5.B5 ++ (MailletCert311B6.B6 ++ (MailletCert311B7.B7 ++ (MailletCert311B8.B8 ++ (MailletCert311B9.B9)))))))))

theorem A_def : A = (rng 1 155).map (fun t => rowA (310 + 1) t (rng 1 155)) := rfl
set_option maxRecDepth 100000 in
theorem len : allLen 155 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 155 B A = sid 2561566951129807895236906456811793990564026617579636602633665286714312476 155 :=
  CertSplit2.cert_suffix 155 16 (sid 2561566951129807895236906456811793990564026617579636602633665286714312476 155) MailletCert311D.A MailletCert311B0.B0 (MailletCert311B1.B1 ++ (MailletCert311B2.B2 ++ (MailletCert311B3.B3 ++ (MailletCert311B4.B4 ++ (MailletCert311B5.B5 ++ (MailletCert311B6.B6 ++ (MailletCert311B7.B7 ++ (MailletCert311B8.B8 ++ (MailletCert311B9.B9))))))))) MailletCert311B0.blk
    (CertSplit2.cert_suffix 155 16 (List.drop 16 (sid 2561566951129807895236906456811793990564026617579636602633665286714312476 155)) MailletCert311D.A MailletCert311B1.B1 (MailletCert311B2.B2 ++ (MailletCert311B3.B3 ++ (MailletCert311B4.B4 ++ (MailletCert311B5.B5 ++ (MailletCert311B6.B6 ++ (MailletCert311B7.B7 ++ (MailletCert311B8.B8 ++ (MailletCert311B9.B9)))))))) MailletCert311B1.blk
    (CertSplit2.cert_suffix 155 16 (List.drop 16 (List.drop 16 (sid 2561566951129807895236906456811793990564026617579636602633665286714312476 155))) MailletCert311D.A MailletCert311B2.B2 (MailletCert311B3.B3 ++ (MailletCert311B4.B4 ++ (MailletCert311B5.B5 ++ (MailletCert311B6.B6 ++ (MailletCert311B7.B7 ++ (MailletCert311B8.B8 ++ (MailletCert311B9.B9))))))) MailletCert311B2.blk
    (CertSplit2.cert_suffix 155 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2561566951129807895236906456811793990564026617579636602633665286714312476 155)))) MailletCert311D.A MailletCert311B3.B3 (MailletCert311B4.B4 ++ (MailletCert311B5.B5 ++ (MailletCert311B6.B6 ++ (MailletCert311B7.B7 ++ (MailletCert311B8.B8 ++ (MailletCert311B9.B9)))))) MailletCert311B3.blk
    (CertSplit2.cert_suffix 155 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2561566951129807895236906456811793990564026617579636602633665286714312476 155))))) MailletCert311D.A MailletCert311B4.B4 (MailletCert311B5.B5 ++ (MailletCert311B6.B6 ++ (MailletCert311B7.B7 ++ (MailletCert311B8.B8 ++ (MailletCert311B9.B9))))) MailletCert311B4.blk
    (CertSplit2.cert_suffix 155 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2561566951129807895236906456811793990564026617579636602633665286714312476 155)))))) MailletCert311D.A MailletCert311B5.B5 (MailletCert311B6.B6 ++ (MailletCert311B7.B7 ++ (MailletCert311B8.B8 ++ (MailletCert311B9.B9)))) MailletCert311B5.blk
    (CertSplit2.cert_suffix 155 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2561566951129807895236906456811793990564026617579636602633665286714312476 155))))))) MailletCert311D.A MailletCert311B6.B6 (MailletCert311B7.B7 ++ (MailletCert311B8.B8 ++ (MailletCert311B9.B9))) MailletCert311B6.blk
    (CertSplit2.cert_suffix 155 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2561566951129807895236906456811793990564026617579636602633665286714312476 155)))))))) MailletCert311D.A MailletCert311B7.B7 (MailletCert311B8.B8 ++ (MailletCert311B9.B9)) MailletCert311B7.blk
    (CertSplit2.cert_suffix 155 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2561566951129807895236906456811793990564026617579636602633665286714312476 155))))))))) MailletCert311D.A MailletCert311B8.B8 (MailletCert311B9.B9) MailletCert311B8.blk
    (CertSplit2.cert_last 155 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (List.drop 16 (sid 2561566951129807895236906456811793990564026617579636602633665286714312476 155)))))))))) MailletCert311D.A MailletCert311B9.B9 MailletCert311B9.blk rfl)))))))))

theorem d_ne : (2561566951129807895236906456811793990564026617579636602633665286714312476 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 155 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 155) (h0 : mv A g = zeros 155) : g = zeros 155 :=
  kernel_zero 155 2561566951129807895236906456811793990564026617579636602633665286714312476 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 310 155 = true := rfl

/-- **Balanced ⇒ pairs for p = 311.** A list with entries in (0, 311) that is balanced for 1 ≤ t ≤ 155
    has as many copies of x as of 311 − x for every 1 ≤ x ≤ 155 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 311)
    (hb : ∀ t, 1 ≤ t → t < 1 + 155 → tsum 311 t c + tsum 311 t c = c.length * 311) :
    (rng 1 155).all (fun x => Nat.beq (cnt x c) (cnt (311 - x) c)) = true :=
  pairs_of_bal 310 155 2561566951129807895236906456811793990564026617579636602633665286714312476 d_ne A B len cert A_def delta c hr hb

end MailletCert311

#print axioms MailletCert311.A_def
#print axioms MailletCert311.len
#print axioms MailletCert311.cert
#print axioms MailletCert311.d_ne
#print axioms MailletCert311.kernel
#print axioms MailletCert311.delta
#print axioms MailletCert311.pairs
