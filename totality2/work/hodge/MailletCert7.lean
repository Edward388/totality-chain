/-
  hodge/MailletCert7.lean — T41 (goals G849b, G849c): for p = 7 the 3 × 3 matrix A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 3)
  is invertible over ℚ: an integer matrix B with B · A = d · I, d = 14 (tools/maillet_cert.py). With the finite
  check deltaOK and hodge/MailletBridge: every balanced list with entries in (0, 7) is a union of complementary
  pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletBridge

set_option maxHeartbeats 0

namespace MailletCert7
open MailletLin MailletBridge

def A : List (List Int) := [
  [-5, -3, -1],
  [-3, 1, 5],
  [-1, 5, -3]]

def B : List (List Int) := [
  [-2, -1, -1],
  [-1, 1, 2],
  [-1, 2, -1]]

theorem A_def : A = (rng 1 3).map (fun t => rowA (6 + 1) t (rng 1 3)) := rfl
theorem len : allLen 3 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 3 B A = sid 14 3 := rfl

theorem d_ne : (14 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 3 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 3) (h0 : mv A g = zeros 3) : g = zeros 3 :=
  kernel_zero 3 14 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 6 3 = true := rfl

/-- **Balanced ⇒ pairs for p = 7.** A list with entries in (0, 7) that is balanced for 1 ≤ t ≤ 3
    has as many copies of x as of 7 − x for every 1 ≤ x ≤ 3 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 7)
    (hb : ∀ t, 1 ≤ t → t < 1 + 3 → tsum 7 t c + tsum 7 t c = c.length * 7) :
    (rng 1 3).all (fun x => Nat.beq (cnt x c) (cnt (7 - x) c)) = true :=
  pairs_of_bal 6 3 14 d_ne A B len cert A_def delta c hr hb

end MailletCert7

#print axioms MailletCert7.A_def
#print axioms MailletCert7.len
#print axioms MailletCert7.cert
#print axioms MailletCert7.d_ne
#print axioms MailletCert7.kernel
#print axioms MailletCert7.delta
#print axioms MailletCert7.pairs
