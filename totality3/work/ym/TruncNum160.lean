/-
  ym/TruncNum160 — T45: base Kk = 160 for β ≤ 32. For 0 ≤ t ≤ 16: bnd(t, n, 160) = t^{n+320}/(n! 160! 160!) ≤ 2⁻⁵⁰¹, from
  16^{n+320}·2⁵⁰¹ ≤ n!·160!², so cS(160) ≤ cS(160 + m) ≤ cS(160) + 2⁻⁵⁰⁰ for every m. Lean 4 core only, no axioms.
-/
import ym.TruncTail
import ym.GapInputs
import ym.CertSound

set_option maxRecDepth 100000
set_option exponentiation.threshold 4096

namespace TruncNum160

open YMChain LinkIntegral SU2Char SU2CharExp

theorem step (A B C T n : Nat) (ih : A * T ≤ B * C * C) : A * 16 * T ≤ B * (n + 16 + 1) * C * C := by
  have e1 : A * 16 * T = 16 * (A * T) := by lib_nat
  have e2 : B * (n + 16 + 1) * C * C = (n + 16 + 1) * (B * C * C) := by lib_nat
  rw [e1, e2]
  exact Nat.mul_le_mul (Nat.le_add_left 16 (n + 1)) ih

theorem fs (m : Nat) : fact (m + 1) = fact m * (m + 1) := rfl

theorem nat8 : ∀ n, 16 ^ (n + 16 + 320) * 2 ^ 501 ≤ fact (n + 16) * fact 160 * fact 160
  | 0 => by decide
  | n + 1 => by
    have x1 : n + 1 + 16 + 320 = (n + 16 + 320) + 1 := by lib_nat
    have x2 : n + 1 + 16 = (n + 16) + 1 := by lib_nat
    rw [x1, x2, Nat.pow_succ, fs]
    exact step _ _ _ _ n (nat8 n)

theorem nat_all : ∀ n, 16 ^ (n + 320) * 2 ^ 501 ≤ fact n * fact 160 * fact 160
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
  | n + 16 => nat8 n

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **bnd(t, n, 160) ≤ 2⁻⁵⁰¹ for 0 ≤ t ≤ 16.** -/
theorem bnd160 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (ht : O.le t (cN K 16)) (n : Nat) :
    O.le (bnd K O F t n 160) (pwR K h 501) := by
  let D := fact n * fact 160 * fact 160
  have pD := pos_of_ge_one K O h1 h10 D (Nat.mul_le_mul (Nat.mul_le_mul (fact_pos n) (fact_pos _)) (fact_pos _))
  have iD := F.inv_pos _ pD.1 pD.2
  -- t^{n+320} ≤ cN(16^{n+320})
  have p1 : O.le (pwR K t (n + 320)) (cN K (16 ^ (n + 320))) := by
    rw [CertSound.cN_pow]; exact SU2Strong4D.pw_mono K O h1 t (cN K 16) ht0 ht (n + 320)
  -- cN(16^{n+320}) · cN(2^501) ≤ cN D
  have p2 : O.le (K.mul (cN K (16 ^ (n + 320))) (cN K (2 ^ 501))) (cN K D) := by
    rw [← cN_mul]; exact cN_mono K O h1 _ _ (nat_all n)
  have hp := AreaLower.pw_nn K O h h0 h1 501
  have one : K.mul (cN K (2 ^ 501)) (pwR K h 501) = K.one := by
    rw [GapInputs.cN_pow2]; exact GapInputs.pow2_h K h hh 501
  -- X·D⁻¹ = (X·2^501)·D⁻¹·h^501 ≤ h^501
  have a1 := O.mul_le_mul_right _ _ (F.inv (cN K D)) (O.le_trans _ _ _
    (O.mul_le_mul_right _ _ _ p1 (SU2CharExp.cN_nn K O h1 _)) p2) iD
  have a2 := O.mul_le_mul_right _ _ (pwR K h 501) a1 hp
  rw [F.mul_inv _ pD.2, K.one_mul] at a2
  have e : bnd K O F t n 160 = K.mul (K.mul (K.mul (pwR K t (n + 320)) (cN K (2 ^ 501))) (F.inv (cN K D))) (pwR K h 501) := by
    show K.mul (pwR K t (n + 2 * 160)) (F.inv (cN K D)) = _
    have e' : K.mul (K.mul (K.mul (pwR K t (n + 320)) (cN K (2 ^ 501))) (F.inv (cN K D))) (pwR K h 501)
        = K.mul (K.mul (pwR K t (n + 320)) (F.inv (cN K D))) (K.mul (cN K (2 ^ 501)) (pwR K h 501)) := by lib_ring
    rw [e', one, K.mul_comm _ K.one, K.one_mul]
  rw [e]; exact a2

/-- **Truncation error at Kk = 160, β ≤ 32:** cS(160) ≤ cS(160 + m) ≤ cS(160) + 2⁻⁵⁰⁰. -/
theorem trunc160 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (ht : O.le t (cN K 16)) (n m : Nat) :
    O.le (cS K O F t n 160) (cS K O F t n (160 + m)) ∧
      O.le (cS K O F t n (160 + m)) (K.add (cS K O F t n 160) (K.add (pwR K h 501) (pwR K h 501))) := by
  have hK : O.le (K.add (K.mul t t) (K.mul t t)) (cN K ((160 + 1) * (160 + 1))) := by
    have tt := O.le_trans _ _ _ (O.mul_le_mul_right _ _ t ht ht0)
      (by rw [K.mul_comm]; exact O.mul_le_mul_right _ _ (cN K 16) ht (SU2CharExp.cN_nn K O h1 16))
    have s := O.add_le_add _ _ _ _ tt tt
    refine O.le_trans _ _ _ s ?_
    rw [← cN_mul, ← SU2Char.cN_add]
    exact cN_mono K O h1 _ _ (by decide)
  obtain ⟨l, u⟩ := TruncTail.tail K O F h1 h10 t ht0 n 160 hK m
  refine ⟨l, ?_⟩
  have b := bnd160 K O F h1 h10 h hh h0 t ht0 ht n
  have bnn : O.le K.zero (K.add (bnd K O F t n (160 + m)) (bnd K O F t n (160 + m))) := by
    have := O.add_le_add _ _ _ _ (O.le_trans _ _ _ (term_nn K O F h1 h10 t ht0 n (160 + m)) (term_le K O F h1 h10 t ht0 n (160 + m)))
      (O.le_trans _ _ _ (term_nn K O F h1 h10 t ht0 n (160 + m)) (term_le K O F h1 h10 t ht0 n (160 + m)))
    rw [K.zero_add] at this; exact this
  have u2 : O.le (cS K O F t n (160 + m)) (K.add (cS K O F t n 160) (K.add (bnd K O F t n 160) (bnd K O F t n 160))) := by
    have := O.add_le_add _ _ _ _ (O.le_refl (cS K O F t n (160 + m))) bnn
    rw [DetChain.add_zero'] at this; exact O.le_trans _ _ _ this u
  exact O.le_trans _ _ _ u2 (O.add_le_add _ _ _ _ (O.le_refl _) (O.add_le_add _ _ _ _ b b))

end TruncNum160

#print axioms TruncNum160.nat8
#print axioms TruncNum160.nat_all
#print axioms TruncNum160.bnd160
#print axioms TruncNum160.trunc160
