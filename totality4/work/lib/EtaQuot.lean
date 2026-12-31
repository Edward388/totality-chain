/-
  lib/EtaQuot.lean — T46 shared library (G1089): even/odd split of (t;t) and the eta-quotient form of 27a's weight-3/2 factor.

    even_split     (t;t)_{2T} = (t²;t²)_T · Π_{k<T}(1 − t^{2k+1})                (any commutative ring)
    eta27_quot     R without 2-torsion, r₀ ≥ 1, in R[X]/(X^{2r₀+2}), M = 3r₀ + 2:
                   (X;X)_{2M}² · (X⁴;X⁴)_{r₀}² = (X²;X²)_M · Σ_{|t|≤n+1} (3t+1) X^{t(3t+2)}
  i.e. Σ_{t∈ℤ}(3t+1)x^{3t²+2t} = (x;x)²(x⁴;x⁴)²/(x²;x²) — agent1's measured A1 (LANGLANDS_LOG cycle 666), proved.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuintCancel

namespace LibEtaQuot
open DetChain LibRing LibSum LibSemi LibQBinom LibJTPFinite LibTPoly LibTPChar LibQPoch LibMacMahon LibQuintCore LibQuintCancel

variable {R : Type} (K : CRing R)

def oddP (t : R) (T : Nat) : R := prodF K (fun k => sub K K.one (pw K t (k + k + 1))) T

theorem even_split (t : R) : ∀ T, qp K t (T + T) = K.mul (qp K (pw K t 2) T) (oddP K t T)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | T + 1 => by
    have ih := even_split t T
    rw [show T + 1 + (T + 1) = (T + T) + 1 + 1 by lib_nat]
    show K.mul (K.mul (qp K t (T + T)) (sub K K.one (pw K t (T + T + 1)))) (sub K K.one (pw K t (T + T + 1 + 1)))
      = K.mul (K.mul (qp K (pw K t 2) T) (sub K K.one (pw K (pw K t 2) (T + 1)))) (K.mul (oddP K t T) (sub K K.one (pw K t (T + T + 1))))
    rw [ih, pw_pw, show 2 * (T + 1) = T + T + 1 + 1 by lib_nat]
    generalize qp K (pw K t 2) T = A; generalize oddP K t T = B
    generalize pw K t (T + T + 1) = a; generalize pw K t (T + T + 1 + 1) = c
    lib_ring

theorem X2_nil (r0 : Nat) : ∀ n, r0 < n → pw (tpR K (r0 + r0 + 1)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) 2) n = (tpR K (r0 + r0 + 1)).zero := by
  intro n hn
  rw [pw_pw]
  apply X_pow_high K
  show r0 + r0 + 1 < 2 * n
  have h2 : 2 * (r0 + 1) ≤ 2 * n := Nat.mul_le_mul_left 2 hn
  exact Nat.lt_of_lt_of_le (by rw [show 2 * (r0 + 1) = (r0 + r0 + 1) + 1 by lib_nat]; exact Nat.lt_succ_self _) h2

/-- **η-quotient form**: (X;X)² (X⁴;X⁴)² = (X²;X²) · Σ (3t+1) X^{t(3t+2)}, truncated. -/
theorem eta27_quot (r0 : Nat) (h1 : 1 ≤ r0) (h2 : ∀ a : R, K.add a a = K.zero → a = K.zero) :
    (tpR K (r0 + r0 + 1)).mul
      ((tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) ((r0 + r0 + 2 + r0) + (r0 + r0 + 2 + r0)))
        (qp (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) ((r0 + r0 + 2 + r0) + (r0 + r0 + 2 + r0))))
      ((tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) 4) r0)
        (qp (tpR K (r0 + r0 + 1)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) 4) r0))
    = (tpR K (r0 + r0 + 1)).mul (qp (tpR K (r0 + r0 + 1)) (pw (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) 2) (r0 + r0 + 2 + r0))
        (Wt (tpR K (r0 + r0 + 1)) (X K (r0 + r0 + 1)) (r0 + r0 + 2 + 1)) := by
  let T := tpR K (r0 + r0 + 1)
  let Xx := X K (r0 + r0 + 1)
  let M := r0 + r0 + 2 + r0
  have hc := eta27_cancel K r0 h1 h2
  have hXX : T.mul Xx Xx = pw T Xx 2 := by show _ = T.mul (T.mul T.one Xx) Xx; lib_ring
  have hQ2 : qp T (T.mul Xx Xx) ((r0 + r0 + 2 + r0) + (r0 + r0 + 2 + r0)) = qp T (pw T Xx 2) (r0 + r0 + 2 + r0) := by
    rw [hXX]
    rw [show (r0 + r0 + 2 + r0) + (r0 + r0 + 2 + r0) = r0 + (r0 + r0 + r0 + r0 + r0 + 4) by lib_nat, show r0 + r0 + 2 + r0 = r0 + (r0 + r0 + 2) by lib_nat,
      LibJTPSum.qp_tail T (pw T Xx 2) r0 (X2_nil K r0), LibJTPSum.qp_tail T (pw T Xx 2) r0 (X2_nil K r0)]
  have hPr : prodF T (fun k => T.mul (T.add T.one (T.mul (pw T Xx (k + k + 1)) (T.neg T.one))) (T.add T.one (T.mul (pw T Xx (k + k + 1)) (T.neg T.one)))) M
      = T.mul (oddP T Xx M) (oddP T Xx M) := by
    rw [prodF_mul]
    unfold oddP
    rw [prodF_ext T _ (fun k => sub T T.one (pw T Xx (k + k + 1))) (fun k => by show _ = T.add T.one (T.neg _); lib_ring) M]
  rw [hQ2, hPr] at hc
  rw [even_split, ← hc]
  generalize qp T (pw T Xx 2) M = E
  generalize oddP T Xx M = A
  generalize qp T (pw T Xx 4) r0 = u
  lib_ring

end LibEtaQuot

#print axioms LibEtaQuot.even_split
#print axioms LibEtaQuot.eta27_quot

#print axioms LibEtaQuot.X2_nil
