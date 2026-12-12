/-
  hodge/MailletCert3.lean — T41 (goals G849b, G849c): for p = 3 the 1 × 1 matrix A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 1)
  is invertible over ℚ: an integer matrix B with B · A = d · I, d = 1 (tools/maillet_cert.py). With the finite
  check deltaOK and hodge/MailletBridge: every balanced list with entries in (0, 3) is a union of complementary
  pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletBridge

set_option maxHeartbeats 0

namespace MailletCert3
open MailletLin MailletBridge

def A : List (List Int) := [
  [-1]]

def B : List (List Int) := [
  [-1]]

theorem A_def : A = (rng 1 1).map (fun t => rowA (2 + 1) t (rng 1 1)) := rfl
theorem len : allLen 1 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 1 B A = sid 1 1 := rfl

theorem d_ne : (1 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 1 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 1) (h0 : mv A g = zeros 1) : g = zeros 1 :=
  kernel_zero 1 1 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 2 1 = true := rfl

/-- **Balanced ⇒ pairs for p = 3.** A list with entries in (0, 3) that is balanced for 1 ≤ t ≤ 1
    has as many copies of x as of 3 − x for every 1 ≤ x ≤ 1 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 3)
    (hb : ∀ t, 1 ≤ t → t < 1 + 1 → tsum 3 t c + tsum 3 t c = c.length * 3) :
    (rng 1 1).all (fun x => Nat.beq (cnt x c) (cnt (3 - x) c)) = true :=
  pairs_of_bal 2 1 1 d_ne A B len cert A_def delta c hr hb

end MailletCert3

#print axioms MailletCert3.A_def
#print axioms MailletCert3.len
#print axioms MailletCert3.cert
#print axioms MailletCert3.d_ne
#print axioms MailletCert3.kernel
#print axioms MailletCert3.delta
#print axioms MailletCert3.pairs
