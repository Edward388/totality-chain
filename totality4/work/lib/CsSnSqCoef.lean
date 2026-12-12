/-
  lib/CsSnSqCoef.lean — T46 shared library: the Cauchy-product coefficients of cos² + sin² vanish past degree 0
  (ordered field, 1 ≠ 0).  u_k = (−1)^k x^{2k}/(2k)!,  v_k = (−1)^k x^{2k+1}/(2k+1)!.
    conv_congr              termwise equal factors give equal Cauchy products (no funext)
    conv_sgn, conv_neg       Σ_{i+j=n} (s (−1)^i f_i)((−1)^j g_j) = s (−1)^n Σ_{i+j=n} f_i g_j
    cs_sq_zero              Σ_{i+j=0} u_i u_j = 1
    cs_sn_sq_coef           Σ_{i+j=T+1} u_i u_j + Σ_{i+j=T} v_i v_j = 0
  (exp(x) exp(−x) = 1 coefficientwise, ExpNeg.exp_neg_succ, split by parity, ConvParity.conv_parity.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ConvParity
import lib.ExpNeg
import lib.CsSnSym

namespace LibCsSnSqCoef
open DetChain LibRing LibCS LibConvAnti LibExpCauchy LibExpNeg LibLeibnizTest LibCsSnSym LibConvParity

variable {R : Type} (K : CRing R) (P : Pos K) (F : LibOF.OF K P) (h10 : K.one ≠ K.zero)

theorem conv_congr : ∀ n {c c' h h' : Nat → R}, (∀ i, c i = c' i) → (∀ j, h j = h' j) → conv K c h n = conv K c' h' n
  | 0, c, c', h, h', hc, hh => by show K.mul (c 0) (h 0) = K.mul (c' 0) (h' 0); rw [hc 0, hh 0]
  | n + 1, c, c', h, h', hc, hh => by
    show K.add (K.mul (c 0) (h (n + 1))) (conv K (fun i => c (i + 1)) h n)
      = K.add (K.mul (c' 0) (h' (n + 1))) (conv K (fun i => c' (i + 1)) h' n)
    rw [hc 0, hh (n + 1), conv_congr n (fun i => hc (i + 1)) hh]

theorem conv_sgn (g : Nat → R) : ∀ n (f : Nat → R) (s : R),
    conv K (fun i => K.mul (K.mul s (sgn K i)) (f i)) (fun j => K.mul (sgn K j) (g j)) n
      = K.mul (K.mul s (sgn K n)) (conv K f g n)
  | 0, f, s => by
    show K.mul (K.mul (K.mul s K.one) (f 0)) (K.mul K.one (g 0)) = K.mul (K.mul s K.one) (K.mul (f 0) (g 0))
    lib_ring
  | n + 1, f, s => by
    have e := conv_congr K n (c := fun i => K.mul (K.mul s (sgn K (i + 1))) (f (i + 1)))
      (c' := fun i => K.mul (K.mul (K.neg s) (sgn K i)) (f (i + 1)))
      (h := fun j => K.mul (sgn K j) (g j)) (h' := fun j => K.mul (sgn K j) (g j))
      (fun i => by show K.mul (K.mul s (K.neg (sgn K i))) (f (i + 1)) = _; lib_ring) (fun _ => rfl)
    have ih := conv_sgn g n (fun i => f (i + 1)) (K.neg s)
    show K.add (K.mul (K.mul (K.mul s K.one) (f 0)) (K.mul (K.neg (sgn K n)) (g (n + 1))))
        (conv K (fun i => K.mul (K.mul s (sgn K (i + 1))) (f (i + 1))) (fun j => K.mul (sgn K j) (g j)) n)
      = K.mul (K.mul s (K.neg (sgn K n))) (K.add (K.mul (f 0) (g (n + 1))) (conv K (fun i => f (i + 1)) g n))
    rw [e, ih]; lib_ring

theorem conv_neg (g : Nat → R) : ∀ n (c : Nat → R), conv K c (fun j => K.neg (g j)) n = K.neg (conv K c g n)
  | 0, c => by show K.mul (c 0) (K.neg (g 0)) = K.neg (K.mul (c 0) (g 0)); lib_ring
  | n + 1, c => by
    show K.add (K.mul (c 0) (K.neg (g (n + 1)))) (conv K (fun i => c (i + 1)) (fun j => K.neg (g j)) n)
      = K.neg (K.add (K.mul (c 0) (g (n + 1))) (conv K (fun i => c (i + 1)) g n))
    rw [conv_neg g n (fun i => c (i + 1))]; lib_ring

/-- Cosine terms. -/
def u (x : R) (k : Nat) : R := K.mul (sgn K k) (et K P F x (2 * k))
/-- Sine terms. -/
def v (x : R) (k : Nat) : R := K.mul (sgn K k) (et K P F x (2 * k + 1))

theorem cs_sq_zero (x : R) : conv K (u K P F x) (u K P F x) 0 = K.one := by
  show K.mul (K.mul K.one K.one) (K.mul K.one K.one) = K.one; lib_ring

theorem conv_u (x : R) (n : Nat) :
    conv K (u K P F x) (u K P F x) n = K.mul (sgn K n) (conv K (fun a => et K P F x (2 * a)) (fun b => et K P F x (2 * b)) n) := by
  have e := conv_sgn K (fun b => et K P F x (2 * b)) n (fun a => et K P F x (2 * a)) K.one
  rw [show K.mul K.one (sgn K n) = sgn K n by lib_ring] at e
  rw [← e]
  exact conv_congr K n (fun i => by show K.mul (sgn K i) (et K P F x (2 * i)) = K.mul (K.mul K.one (sgn K i)) _; lib_ring)
    (fun _ => rfl)

theorem conv_v (x : R) (n : Nat) :
    conv K (v K P F x) (v K P F x) n
      = K.mul (sgn K n) (conv K (fun a => et K P F x (2 * a + 1)) (fun b => et K P F x (2 * b + 1)) n) := by
  have e := conv_sgn K (fun b => et K P F x (2 * b + 1)) n (fun a => et K P F x (2 * a + 1)) K.one
  rw [show K.mul K.one (sgn K n) = sgn K n by lib_ring] at e
  rw [← e]
  exact conv_congr K n (fun i => by show K.mul (sgn K i) (et K P F x (2 * i + 1)) = K.mul (K.mul K.one (sgn K i)) _; lib_ring)
    (fun _ => rfl)

include h10 in
/-- **cos² + sin² = 1 coefficientwise.** -/
theorem cs_sn_sq_coef (x : R) (T : Nat) :
    K.add (conv K (u K P F x) (u K P F x) (T + 1)) (conv K (v K P F x) (v K P F x) T) = K.zero := by
  have z := exp_neg_succ K P F h10 x (2 * T + 1)
  rw [show 2 * T + 1 + 1 = 2 * T + 2 by lib_nat, conv_parity K (et K P F (K.neg x)) T (et K P F x)] at z
  have ee := conv_congr K (T + 1) (c := fun a => et K P F x (2 * a)) (c' := fun a => et K P F x (2 * a))
    (h := fun b => et K P F (K.neg x) (2 * b)) (h' := fun b => et K P F x (2 * b)) (fun _ => rfl)
    (fun j => by rw [et_neg K P F x (2 * j), sgn_even K j]; lib_ring)
  have oo := conv_congr K T (c := fun a => et K P F x (2 * a + 1)) (c' := fun a => et K P F x (2 * a + 1))
    (h := fun b => et K P F (K.neg x) (2 * b + 1)) (h' := fun b => K.neg (et K P F x (2 * b + 1))) (fun _ => rfl)
    (fun j => by rw [et_neg K P F x (2 * j + 1), sgn_odd K j]; lib_ring)
  rw [ee, oo, conv_neg K (fun b => et K P F x (2 * b + 1)) T] at z
  rw [conv_u K P F x (T + 1), conv_v K P F x T]
  show K.add (K.mul (K.neg (sgn K T)) (conv K (fun a => et K P F x (2 * a)) (fun b => et K P F x (2 * b)) (T + 1)))
    (K.mul (sgn K T) (conv K (fun a => et K P F x (2 * a + 1)) (fun b => et K P F x (2 * b + 1)) T)) = K.zero
  lib_lc K [z] [K.neg (sgn K T)]

end LibCsSnSqCoef

#print axioms LibCsSnSqCoef.conv_congr
#print axioms LibCsSnSqCoef.conv_sgn
#print axioms LibCsSnSqCoef.conv_neg
#print axioms LibCsSnSqCoef.cs_sq_zero
#print axioms LibCsSnSqCoef.conv_u
#print axioms LibCsSnSqCoef.conv_v
#print axioms LibCsSnSqCoef.cs_sn_sq_coef
