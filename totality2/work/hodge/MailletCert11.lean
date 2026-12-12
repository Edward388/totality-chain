/-
  hodge/MailletCert11.lean — T41 (goals G849b, G849c): for p = 11 the 5 × 5 matrix A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 5)
  is invertible over ℚ: an integer matrix B with B · A = d · I, d = 22 (tools/maillet_cert.py). With the finite
  check deltaOK and hodge/MailletBridge: every balanced list with entries in (0, 11) is a union of complementary
  pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletBridge

set_option maxHeartbeats 0

namespace MailletCert11
open MailletLin MailletBridge

def A : List (List Int) := [
  [-9, -7, -5, -3, -1],
  [-7, -3, 1, 5, 9],
  [-5, 1, 7, -9, -3],
  [-3, 5, -9, -1, 7],
  [-1, 9, -3, 7, -5]]

def B : List (List Int) := [
  [-1, -1, -1, 0, -1],
  [-1, 0, 1, 1, 1],
  [-1, 1, 1, -1, 0],
  [0, 1, -1, -1, 1],
  [-1, 1, 0, 1, -1]]

theorem A_def : A = (rng 1 5).map (fun t => rowA (10 + 1) t (rng 1 5)) := rfl
theorem len : allLen 5 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 5 B A = sid 22 5 := rfl

theorem d_ne : (22 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 5 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 5) (h0 : mv A g = zeros 5) : g = zeros 5 :=
  kernel_zero 5 22 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 10 5 = true := rfl

/-- **Balanced ⇒ pairs for p = 11.** A list with entries in (0, 11) that is balanced for 1 ≤ t ≤ 5
    has as many copies of x as of 11 − x for every 1 ≤ x ≤ 5 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 11)
    (hb : ∀ t, 1 ≤ t → t < 1 + 5 → tsum 11 t c + tsum 11 t c = c.length * 11) :
    (rng 1 5).all (fun x => Nat.beq (cnt x c) (cnt (11 - x) c)) = true :=
  pairs_of_bal 10 5 22 d_ne A B len cert A_def delta c hr hb

end MailletCert11

#print axioms MailletCert11.A_def
#print axioms MailletCert11.len
#print axioms MailletCert11.cert
#print axioms MailletCert11.d_ne
#print axioms MailletCert11.kernel
#print axioms MailletCert11.delta
#print axioms MailletCert11.pairs
