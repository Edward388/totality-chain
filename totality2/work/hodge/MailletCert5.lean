/-
  hodge/MailletCert5.lean — T41 (goals G849b, G849c): for p = 5 the 2 × 2 matrix A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 2)
  is invertible over ℚ: an integer matrix B with B · A = d · I, d = 10 (tools/maillet_cert.py). With the finite
  check deltaOK and hodge/MailletBridge: every balanced list with entries in (0, 5) is a union of complementary
  pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletBridge

set_option maxHeartbeats 0

namespace MailletCert5
open MailletLin MailletBridge

def A : List (List Int) := [
  [-3, -1],
  [-1, 3]]

def B : List (List Int) := [
  [-3, -1],
  [-1, 3]]

theorem A_def : A = (rng 1 2).map (fun t => rowA (4 + 1) t (rng 1 2)) := rfl
theorem len : allLen 2 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 2 B A = sid 10 2 := rfl

theorem d_ne : (10 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 2 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 2) (h0 : mv A g = zeros 2) : g = zeros 2 :=
  kernel_zero 2 10 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 4 2 = true := rfl

/-- **Balanced ⇒ pairs for p = 5.** A list with entries in (0, 5) that is balanced for 1 ≤ t ≤ 2
    has as many copies of x as of 5 − x for every 1 ≤ x ≤ 2 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 5)
    (hb : ∀ t, 1 ≤ t → t < 1 + 2 → tsum 5 t c + tsum 5 t c = c.length * 5) :
    (rng 1 2).all (fun x => Nat.beq (cnt x c) (cnt (5 - x) c)) = true :=
  pairs_of_bal 4 2 10 d_ne A B len cert A_def delta c hr hb

end MailletCert5

#print axioms MailletCert5.A_def
#print axioms MailletCert5.len
#print axioms MailletCert5.cert
#print axioms MailletCert5.d_ne
#print axioms MailletCert5.kernel
#print axioms MailletCert5.delta
#print axioms MailletCert5.pairs
