/-
  hodge/MailletCert13.lean — T41 (goals G849b, G849c): for p = 13 the 6 × 6 matrix A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 6)
  is invertible over ℚ: an integer matrix B with B · A = d · I, d = 26 (tools/maillet_cert.py). With the finite
  check deltaOK and hodge/MailletBridge: every balanced list with entries in (0, 13) is a union of complementary
  pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletBridge

set_option maxHeartbeats 0

namespace MailletCert13
open MailletLin MailletBridge

def A : List (List Int) := [
  [-11, -9, -7, -5, -3, -1],
  [-9, -5, -1, 3, 7, 11],
  [-7, -1, 5, 11, -9, -3],
  [-5, 3, 11, -7, 1, 9],
  [-3, 7, -9, 1, 11, -5],
  [-1, 11, -3, 9, -5, 7]]

def B : List (List Int) := [
  [-1, 0, -1, -1, -1, 0],
  [0, -1, 0, 1, 1, 1],
  [-1, 0, 1, 1, 0, -1],
  [-1, 1, 1, -1, 0, 0],
  [-1, 1, 0, 0, 1, -1],
  [0, 1, -1, 0, -1, 1]]

theorem A_def : A = (rng 1 6).map (fun t => rowA (12 + 1) t (rng 1 6)) := rfl
theorem len : allLen 6 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 6 B A = sid 26 6 := rfl

theorem d_ne : (26 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 6 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 6) (h0 : mv A g = zeros 6) : g = zeros 6 :=
  kernel_zero 6 26 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 12 6 = true := rfl

/-- **Balanced ⇒ pairs for p = 13.** A list with entries in (0, 13) that is balanced for 1 ≤ t ≤ 6
    has as many copies of x as of 13 − x for every 1 ≤ x ≤ 6 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 13)
    (hb : ∀ t, 1 ≤ t → t < 1 + 6 → tsum 13 t c + tsum 13 t c = c.length * 13) :
    (rng 1 6).all (fun x => Nat.beq (cnt x c) (cnt (13 - x) c)) = true :=
  pairs_of_bal 12 6 26 d_ne A B len cert A_def delta c hr hb

end MailletCert13

#print axioms MailletCert13.A_def
#print axioms MailletCert13.len
#print axioms MailletCert13.cert
#print axioms MailletCert13.d_ne
#print axioms MailletCert13.kernel
#print axioms MailletCert13.delta
#print axioms MailletCert13.pairs
