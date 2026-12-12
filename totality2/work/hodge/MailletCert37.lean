/-
  hodge/MailletCert37.lean — T41 (goals G849b, G849c): for p = 37 the 18 × 18 matrix A[t][x] = 2⟨t x⟩ − p (1 ≤ t, x ≤ 18)
  is invertible over ℚ: an integer matrix B with B · A = d · I, d = 2738 (tools/maillet_cert.py). With the finite
  check deltaOK and hodge/MailletBridge: every balanced list with entries in (0, 37) is a union of complementary
  pairs, at every length. Lean 4 core, rfl.
-/
import hodge.MailletBridge

set_option maxHeartbeats 0

namespace MailletCert37
open MailletLin MailletBridge

def A : List (List Int) := [
  [-35, -33, -31, -29, -27, -25, -23, -21, -19, -17, -15, -13, -11, -9, -7, -5, -3, -1],
  [-33, -29, -25, -21, -17, -13, -9, -5, -1, 3, 7, 11, 15, 19, 23, 27, 31, 35],
  [-31, -25, -19, -13, -7, -1, 5, 11, 17, 23, 29, 35, -33, -27, -21, -15, -9, -3],
  [-29, -21, -13, -5, 3, 11, 19, 27, 35, -31, -23, -15, -7, 1, 9, 17, 25, 33],
  [-27, -17, -7, 3, 13, 23, 33, -31, -21, -11, -1, 9, 19, 29, -35, -25, -15, -5],
  [-25, -13, -1, 11, 23, 35, -27, -15, -3, 9, 21, 33, -29, -17, -5, 7, 19, 31],
  [-23, -9, 5, 19, 33, -27, -13, 1, 15, 29, -31, -17, -3, 11, 25, -35, -21, -7],
  [-21, -5, 11, 27, -31, -15, 1, 17, 33, -25, -9, 7, 23, -35, -19, -3, 13, 29],
  [-19, -1, 17, 35, -21, -3, 15, 33, -23, -5, 13, 31, -25, -7, 11, 29, -27, -9],
  [-17, 3, 23, -31, -11, 9, 29, -25, -5, 15, 35, -19, 1, 21, -33, -13, 7, 27],
  [-15, 7, 29, -23, -1, 21, -31, -9, 13, 35, -17, 5, 27, -25, -3, 19, -33, -11],
  [-13, 11, 35, -15, 9, 33, -17, 7, 31, -19, 5, 29, -21, 3, 27, -23, 1, 25],
  [-11, 15, -33, -7, 19, -29, -3, 23, -25, 1, 27, -21, 5, 31, -17, 9, 35, -13],
  [-9, 19, -27, 1, 29, -17, 11, -35, -7, 21, -25, 3, 31, -15, 13, -33, -5, 23],
  [-7, 23, -21, 9, -35, -5, 25, -19, 11, -33, -3, 27, -17, 13, -31, -1, 29, -15],
  [-5, 27, -15, 17, -25, 7, -35, -3, 29, -13, 19, -23, 9, -33, -1, 31, -11, 21],
  [-3, 31, -9, 25, -15, 19, -21, 13, -27, 7, -33, 1, 35, -5, 29, -11, 23, -17],
  [-1, 35, -3, 33, -5, 31, -7, 29, -9, 27, -11, 25, -13, 23, -15, 21, -17, 19]]

def B : List (List Int) := [
  [-5, 1, -2, -15, -9, -7, -17, 3, -23, -13, -18, -6, -16, -4, -11, -8, -10, 12],
  [1, -15, -7, 3, -13, -6, -4, -8, 12, 10, 11, 16, 18, 23, 17, 9, 2, 5],
  [-2, -7, -23, -6, -11, 12, 8, 16, 13, 17, 15, 5, 1, -9, 3, -18, -4, -10],
  [-15, 3, -6, -8, 10, 16, 23, 9, 5, -2, -17, -18, -11, -12, 4, 13, 7, -1],
  [-9, -13, -11, 10, 6, 17, -1, -2, 3, -16, 12, 4, 23, 15, -5, -7, -18, -8],
  [-7, -6, 12, 16, 17, 5, -9, -18, -10, 4, -3, -1, -15, -13, -8, 11, 23, 2],
  [-17, -4, 8, 23, -1, -9, -6, -12, 18, 15, -2, -13, -10, 16, 7, -5, 3, -11],
  [3, -8, 16, 9, -2, -18, -12, 13, -1, -7, -4, 11, 17, -5, -23, -10, 6, 15],
  [-23, 12, 13, 5, 3, -10, 18, -1, -17, -8, 6, 2, -7, -11, 16, 15, -9, -4],
  [-13, 10, 17, -2, -16, 4, 15, -7, -8, 18, 5, -23, -12, -3, 1, -6, 11, 9],
  [-18, 11, 15, -17, 12, -3, -2, -4, 6, 5, -13, 8, 9, -7, -10, 23, 1, -16],
  [-6, 16, 5, -18, 4, -1, -13, 11, 2, -23, 8, 15, 3, 10, 9, -17, -12, 7],
  [-16, 18, 1, -11, 23, -15, -10, 17, -7, -12, 9, 3, 8, 2, -13, 4, 5, -6],
  [-4, 23, -9, -12, 15, -13, 16, -5, -11, -3, -7, 10, 2, -18, 6, 1, -8, 17],
  [-11, 17, 3, 4, -5, -8, 7, -23, 16, 1, -10, 9, -13, 6, -2, 12, 15, -18],
  [-8, 9, -18, 13, -7, 11, -5, -10, 15, -6, 23, -17, 4, 1, 12, 2, -16, -3],
  [-10, 2, -4, 7, -18, 23, 3, 6, -9, 11, 1, -12, 5, -8, 15, -16, 17, -13],
  [12, 5, -10, -1, -8, 2, -11, 15, -4, 9, -16, 7, -6, 17, -18, -3, -13, 23]]

theorem A_def : A = (rng 1 18).map (fun t => rowA (36 + 1) t (rng 1 18)) := rfl
theorem len : allLen 18 A = true := rfl
set_option maxRecDepth 100000 in
theorem cert : lcs 18 B A = sid 2738 18 := rfl

theorem d_ne : (2738 : Int) ≠ 0 := by
  intro h
  have h' : false = true := congrArg (fun z : Int => Nat.beq z.natAbs 0) h
  exact Bool.noConfusion h'

/-- Every g of length 18 with A g = 0 is zero. -/
theorem kernel (g : List Int) (hg : g.length = 18) (h0 : mv A g = zeros 18) : g = zeros 18 :=
  kernel_zero 18 2738 d_ne A B len cert g hg h0

set_option maxRecDepth 100000 in
theorem delta : deltaOK 36 18 = true := rfl

/-- **Balanced ⇒ pairs for p = 37.** A list with entries in (0, 37) that is balanced for 1 ≤ t ≤ 18
    has as many copies of x as of 37 − x for every 1 ≤ x ≤ 18 (any length). -/
theorem pairs (c : List Nat) (hr : ∀ y, y ∈ c → 0 < y ∧ y < 37)
    (hb : ∀ t, 1 ≤ t → t < 1 + 18 → tsum 37 t c + tsum 37 t c = c.length * 37) :
    (rng 1 18).all (fun x => Nat.beq (cnt x c) (cnt (37 - x) c)) = true :=
  pairs_of_bal 36 18 2738 d_ne A B len cert A_def delta c hr hb

end MailletCert37

#print axioms MailletCert37.A_def
#print axioms MailletCert37.len
#print axioms MailletCert37.cert
#print axioms MailletCert37.d_ne
#print axioms MailletCert37.kernel
#print axioms MailletCert37.delta
#print axioms MailletCert37.pairs
