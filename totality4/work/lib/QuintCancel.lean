/-
  lib/QuintCancel.lean — T46 shared library (G1087p): the 27a-eta identity without the factors 2 and (X⁴;X⁴).

  In R[X]/(X^{2r₀+2}) (r₀ ≥ 1), Y = X⁴, when R has no 2-torsion (a + a = 0 ⇒ a = 0, e.g. R = ℤ):
    eta27_cancel   (X²;X²)_{2(n+r₀)}·Π_{k<n+r₀}(1 − X^{2k+1})² · (Y;Y)_{r₀}² = Σ_{|t|≤n+1} (3t+1) X^{t(3t+2)}      (n = 2r₀+2)
  i.e. φ(−X)·(X⁴;X⁴)² = Σ_{t∈ℤ} (3t+1) X^{3t²+2t} in every truncation (agent1 OPEN 27a-eta with X = q³, times q).
  (QuintProd.eta27, (Y;Y) has constant term 1 so it is a unit (TPInv), JTPSum.qp_tail, coefficientwise 2-cancellation.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuintProd
import lib.TPInv

namespace LibQuintCancel
open DetChain LibRing LibSum LibSemi LibTPoly LibTPChar LibQPoch LibJTPFinite LibQBinom LibQuintProd LibQuintCore LibTPInv LibNewton LibCvAlg

variable {R : Type} (K : CRing R)

theorem coeff0_mul (N : Nat) (A B : TP R N) : coeff K N ((tpR K N).mul A B) 0 = K.mul (coeff K N A 0) (coeff K N B 0) :=
  coeff_mul K N A B 0 (Nat.zero_le N)

theorem coeff0_one (N : Nat) : coeff K N (tpR K N).one 0 = K.one := coeff_build K N _ 0 (Nat.zero_le N)

theorem coeff0_qp4 (N : Nat) : ∀ m, coeff K N (qp (tpR K N) (pw (tpR K N) (X K N) 4) m) 0 = K.one
  | 0 => coeff0_one K N
  | m + 1 => by
    show coeff K N ((tpR K N).mul (qp (tpR K N) (pw (tpR K N) (X K N) 4) m)
      ((tpR K N).add (tpR K N).one ((tpR K N).neg (pw (tpR K N) (pw (tpR K N) (X K N) 4) (m + 1))))) 0 = K.one
    rw [coeff0_mul, coeff0_qp4 N m, coeff_add K N _ _ 0 (Nat.zero_le N), coeff0_one, LibMacMahon.pw_pw]
    have hneg : coeff K N ((tpR K N).neg (pw (tpR K N) (X K N) (4 * (m + 1)))) 0 = K.neg (coeff K N (pw (tpR K N) (X K N) (4 * (m + 1))) 0) := by
      have e : (tpR K N).neg (pw (tpR K N) (X K N) (4 * (m + 1))) = (tpR K N).mul (iota K N (K.neg K.one)) (pw (tpR K N) (X K N) (4 * (m + 1))) := by
        rw [iota_neg, iota_one]; lib_ring
      rw [e, coeff_iota_mul K N _ _ 0 (Nat.zero_le N)]; lib_ring
    rw [hneg, coeff_X_pow K N _ 0 (Nat.zero_le N)]
    show K.mul K.one (K.add K.one (K.neg (LibLegSum.indK (toSemi K) (decide (0 = 4 * (m + 1)))))) = K.one
    rw [show decide (0 = 4 * (m + 1)) = false from rfl]
    show K.mul K.one (K.add K.one (K.neg K.zero)) = K.one
    lib_ring

theorem two_cancel (N : Nat) (h2 : ∀ a : R, K.add a a = K.zero → a = K.zero) (A B : TP R N)
    (h : (tpR K N).add A A = (tpR K N).add B B) : A = B := by
  apply tp_ext K N
  intro d hd
  have hc : coeff K N ((tpR K N).add A A) d = coeff K N ((tpR K N).add B B) d := congrArg (fun C => coeff K N C d) h
  rw [coeff_add K N _ _ d hd, coeff_add K N _ _ d hd] at hc
  have z := h2 (K.add (coeff K N A d) (K.neg (coeff K N B d))) (by
    rw [show K.add (K.add (coeff K N A d) (K.neg (coeff K N B d))) (K.add (coeff K N A d) (K.neg (coeff K N B d)))
        = K.add (K.add (coeff K N A d) (coeff K N A d)) (K.neg (K.add (coeff K N B d) (coeff K N B d))) by lib_ring, hc]; lib_ring)
  calc coeff K N A d = K.add (K.add (coeff K N A d) (K.neg (coeff K N B d))) (coeff K N B d) := by lib_ring
    _ = coeff K N B d := by rw [z]; lib_ring

theorem Y_nil (r0 : Nat) : ∀ n, r0 < n → pw (tpR K (r0 + r0 + 1)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) 4) n = (tpR K (r0 + r0 + 1)).zero := by
  intro n hn
  rw [LibMacMahon.pw_pw]
  apply X_pow_high K
  have h4 : 4 * (r0 + 1) ≤ 4 * n := Nat.mul_le_mul_left 4 hn
  exact Nat.lt_of_lt_of_le (by
    show r0 + r0 + 1 < 4 * (r0 + 1)
    rw [show 4 * (r0 + 1) = (r0 + r0 + 1) + (r0 + r0 + 3) by lib_nat]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos _)) h4

/-- **27a-eta, truncated, without the factors 2 and (X⁴;X⁴).** -/
theorem eta27_cancel (r0 : Nat) (h1 : 1 ≤ r0) (h2 : ∀ a : R, K.add a a = K.zero → a = K.zero) :
    (tpR K (r0 + r0 + 1)).mul
      ((tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) ((r0 + r0 + 2 + r0) + (r0 + r0 + 2 + r0)))
          (prodF (tpR K (r0 + r0 + 1)) (fun k => (tpR K (r0 + r0 + 1)).mul
            ((tpR K (r0 + r0 + 1)).add (tpR K (r0 + r0 + 1)).one ((tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (k + k + 1)) ((tpR K (r0 + r0 + 1)).neg (tpR K (r0 + r0 + 1)).one)))
            ((tpR K (r0 + r0 + 1)).add (tpR K (r0 + r0 + 1)).one ((tpR K (r0 + r0 + 1)).mul (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (k + k + 1)) ((tpR K (r0 + r0 + 1)).neg (tpR K (r0 + r0 + 1)).one))))
            (r0 + r0 + 2 + r0)))
      ((tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) 4) r0)
        (qp (tpR K (r0 + r0 + 1)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) 4) r0))
    = Wt (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (r0 + r0 + 2 + 1) := by
  let T := tpR K (r0 + r0 + 1)
  let Y := pw T (X K (r0 + r0 + 1)) 4
  have e := eta27 K r0 h1
  have hQ : qp T Y ((r0 + r0 + 1) + (r0 + r0 + 1) + (r0 + r0 + 1)) = qp T Y r0 := by
    rw [show (r0 + r0 + 1) + (r0 + r0 + 1) + (r0 + r0 + 1) = r0 + (r0 + r0 + r0 + r0 + r0 + 3) by lib_nat]
    exact LibJTPSum.qp_tail T Y r0 (Y_nil K r0) _
  have huv := mul_tinv K (r0 + r0 + 1) (qp T Y r0) (coeff0_qp4 K (r0 + r0 + 1) r0)
  rw [hQ] at e
  apply two_cancel K (r0 + r0 + 1) h2
  generalize tinv K (r0 + r0 + 1) (qp T Y r0) = v at huv
  generalize qp T Y r0 = u at e huv ⊢
  generalize Wt T (X K (r0 + r0 + 1)) (r0 + r0 + 2 + 1) = W at e ⊢
  generalize (tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) ((tpR K (r0 + r0 + 1)).mul (X K (r0 + r0 + 1)) (X K (r0 + r0 + 1))) ((r0 + r0 + 2 + r0) + (r0 + r0 + 2 + r0))) _ = Th at e ⊢
  lib_lcz T [e, huv] [v, T.neg (T.add (T.add (T.mul Th (T.mul u u)) (T.mul Th (T.mul u u))) (T.neg (T.add W W)))]

end LibQuintCancel

#print axioms LibQuintCancel.coeff0_qp4
#print axioms LibQuintCancel.two_cancel
#print axioms LibQuintCancel.eta27_cancel

#print axioms LibQuintCancel.coeff0_mul
#print axioms LibQuintCancel.coeff0_one
#print axioms LibQuintCancel.Y_nil
