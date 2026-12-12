/-
  ym/TruncNum320 — T45: base Kk = 320 for β ≤ 64. For 0 ≤ t ≤ 32: bnd(t, n, 320) = t^{n+640}/(n! 320! 320!) ≤ 2^-1001, from
  32^{n+640}·2⁵⁰¹ ≤ n!·320!², so cS(320) ≤ cS(320 + m) ≤ cS(320) + 2^-1000 for every m. Lean 4 core only, no axioms.
-/
import ym.TruncTail
import ym.GapInputs
import ym.CertSound

set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

namespace TruncNum320

open YMChain LinkIntegral SU2Char SU2CharExp

theorem step (A B C T n : Nat) (ih : A * T ≤ B * C * C) : A * 32 * T ≤ B * (n + 32 + 1) * C * C := by
  have e1 : A * 32 * T = 32 * (A * T) := by lib_nat
  have e2 : B * (n + 32 + 1) * C * C = (n + 32 + 1) * (B * C * C) := by lib_nat
  rw [e1, e2]
  exact Nat.mul_le_mul (Nat.le_add_left 32 (n + 1)) ih

theorem fs (m : Nat) : fact (m + 1) = fact m * (m + 1) := rfl

theorem nat8 : ∀ n, 32 ^ (n + 32 + 640) * 2 ^ 1001 ≤ fact (n + 32) * fact 320 * fact 320
  | 0 => by decide
  | n + 1 => by
    have x1 : n + 1 + 32 + 640 = (n + 32 + 640) + 1 := by lib_nat
    have x2 : n + 1 + 32 = (n + 32) + 1 := by lib_nat
    rw [x1, x2, Nat.pow_succ, fs]
    exact step _ _ _ _ n (nat8 n)

theorem nat_all : ∀ n, 32 ^ (n + 640) * 2 ^ 1001 ≤ fact n * fact 320 * fact 320
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | 5 => by decide
  | 6 => by decide
  | 7 => by decide
  | 8 => by decide
  | 9 => by decide
  | 10 => by decide
  | 11 => by decide
  | 12 => by decide
  | 13 => by decide
  | 14 => by decide
  | 15 => by decide
  | 16 => by decide
  | 17 => by decide
  | 18 => by decide
  | 19 => by decide
  | 20 => by decide
  | 21 => by decide
  | 22 => by decide
  | 23 => by decide
  | 24 => by decide
  | 25 => by decide
  | 26 => by decide
  | 27 => by decide
  | 28 => by decide
  | 29 => by decide
  | 30 => by decide
  | 31 => by decide
  | n + 32 => nat8 n

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **bnd(t, n, 320) ≤ 2^-1001 for 0 ≤ t ≤ 32.** -/
theorem bnd320 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (ht : O.le t (cN K 32)) (n : Nat) :
    O.le (bnd K O F t n 320) (pwR K h 1001) := by
  let D := fact n * fact 320 * fact 320
  have pD := pos_of_ge_one K O h1 h10 D (Nat.mul_le_mul (Nat.mul_le_mul (fact_pos n) (fact_pos _)) (fact_pos _))
  have iD := F.inv_pos _ pD.1 pD.2
  -- t^{n+640} ≤ cN(32^{n+640})
  have p1 : O.le (pwR K t (n + 640)) (cN K (32 ^ (n + 640))) := by
    rw [CertSound.cN_pow]; exact SU2Strong4D.pw_mono K O h1 t (cN K 32) ht0 ht (n + 640)
  -- cN(32^{n+640}) · cN(2^1001) ≤ cN D
  have p2 : O.le (K.mul (cN K (32 ^ (n + 640))) (cN K (2 ^ 1001))) (cN K D) := by
    rw [← cN_mul]; exact cN_mono K O h1 _ _ (nat_all n)
  have hp := AreaLower.pw_nn K O h h0 h1 1001
  have one : K.mul (cN K (2 ^ 1001)) (pwR K h 1001) = K.one := by
    rw [GapInputs.cN_pow2]; exact GapInputs.pow2_h K h hh 1001
  -- X·D⁻¹ = (X·2^1001)·D⁻¹·h^1001 ≤ h^1001
  have a1 := O.mul_le_mul_right _ _ (F.inv (cN K D)) (O.le_trans _ _ _
    (O.mul_le_mul_right _ _ _ p1 (SU2CharExp.cN_nn K O h1 _)) p2) iD
  have a2 := O.mul_le_mul_right _ _ (pwR K h 1001) a1 hp
  rw [F.mul_inv _ pD.2, K.one_mul] at a2
  have e : bnd K O F t n 320 = K.mul (K.mul (K.mul (pwR K t (n + 640)) (cN K (2 ^ 1001))) (F.inv (cN K D))) (pwR K h 1001) := by
    show K.mul (pwR K t (n + 2 * 320)) (F.inv (cN K D)) = _
    have e' : K.mul (K.mul (K.mul (pwR K t (n + 640)) (cN K (2 ^ 1001))) (F.inv (cN K D))) (pwR K h 1001)
        = K.mul (K.mul (pwR K t (n + 640)) (F.inv (cN K D))) (K.mul (cN K (2 ^ 1001)) (pwR K h 1001)) := by lib_ring
    rw [e', one, K.mul_comm _ K.one, K.one_mul]
  rw [e]; exact a2

/-- **Truncation error at Kk = 320, β ≤ 64:** cS(320) ≤ cS(320 + m) ≤ cS(320) + 2^-1000. -/
theorem trunc320 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (ht : O.le t (cN K 32)) (n m : Nat) :
    O.le (cS K O F t n 320) (cS K O F t n (320 + m)) ∧
      O.le (cS K O F t n (320 + m)) (K.add (cS K O F t n 320) (K.add (pwR K h 1001) (pwR K h 1001))) := by
  have hK : O.le (K.add (K.mul t t) (K.mul t t)) (cN K ((320 + 1) * (320 + 1))) := by
    have tt := O.le_trans _ _ _ (O.mul_le_mul_right _ _ t ht ht0)
      (by rw [K.mul_comm]; exact O.mul_le_mul_right _ _ (cN K 32) ht (SU2CharExp.cN_nn K O h1 32))
    have s := O.add_le_add _ _ _ _ tt tt
    refine O.le_trans _ _ _ s ?_
    rw [← cN_mul, ← SU2Char.cN_add]
    exact cN_mono K O h1 _ _ (by decide)
  obtain ⟨l, u⟩ := TruncTail.tail K O F h1 h10 t ht0 n 320 hK m
  refine ⟨l, ?_⟩
  have b := bnd320 K O F h1 h10 h hh h0 t ht0 ht n
  have bnn : O.le K.zero (K.add (bnd K O F t n (320 + m)) (bnd K O F t n (320 + m))) := by
    have := O.add_le_add _ _ _ _ (O.le_trans _ _ _ (term_nn K O F h1 h10 t ht0 n (320 + m)) (term_le K O F h1 h10 t ht0 n (320 + m)))
      (O.le_trans _ _ _ (term_nn K O F h1 h10 t ht0 n (320 + m)) (term_le K O F h1 h10 t ht0 n (320 + m)))
    rw [K.zero_add] at this; exact this
  have u2 : O.le (cS K O F t n (320 + m)) (K.add (cS K O F t n 320) (K.add (bnd K O F t n 320) (bnd K O F t n 320))) := by
    have := O.add_le_add _ _ _ _ (O.le_refl (cS K O F t n (320 + m))) bnn
    rw [DetChain.add_zero'] at this; exact O.le_trans _ _ _ this u
  exact O.le_trans _ _ _ u2 (O.add_le_add _ _ _ _ (O.le_refl _) (O.add_le_add _ _ _ _ b b))

end TruncNum320

#print axioms TruncNum320.nat8
#print axioms TruncNum320.nat_all
#print axioms TruncNum320.bnd320
#print axioms TruncNum320.trunc320
