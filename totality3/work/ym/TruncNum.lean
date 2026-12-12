/-
  ym/TruncNum — T45, G2b: for 0 ≤ t ≤ 4 (β ≤ 8) the truncation tail of every character coefficient at Kk = 29 is
  ≤ 2·2⁻⁸⁵: bnd(t, n, 29) = t^{n+58}/(n! 29! 29!) ≤ 2⁻⁸⁵, from 4^{n+58}·2⁸⁵ ≤ n!·29!² (all n).
  With TruncTail.tail: cS(29) ≤ cS(29 + m) ≤ cS(29) + 2⁻⁸⁴ for every m. Lean 4 core only, no axioms.
-/
import ym.TruncTail
import ym.GapInputs
import ym.CertSound

namespace TruncNum

open YMChain LinkIntegral SU2Char SU2CharExp

theorem step (A B C T n : Nat) (ih : A * T ≤ B * C * C) : A * 4 * T ≤ B * (n + 4 + 1) * C * C := by
  have e1 : A * 4 * T = 4 * (A * T) := by lib_nat
  have e2 : B * (n + 4 + 1) * C * C = (n + 4 + 1) * (B * C * C) := by lib_nat
  rw [e1, e2]
  exact Nat.mul_le_mul (Nat.le_add_left 4 (n + 1)) ih

theorem fs (m : Nat) : fact (m + 1) = fact m * (m + 1) := rfl

theorem nat4 : ∀ n, 4 ^ (n + 4 + 58) * 2 ^ 85 ≤ fact (n + 4) * fact 29 * fact 29
  | 0 => by decide
  | n + 1 => by
    have x1 : n + 1 + 4 + 58 = (n + 4 + 58) + 1 := by lib_nat
    have x2 : n + 1 + 4 = (n + 4) + 1 := by lib_nat
    rw [x1, x2, Nat.pow_succ, fs]
    exact step _ _ _ _ n (nat4 n)

theorem nat_all : ∀ n, 4 ^ (n + 58) * 2 ^ 85 ≤ fact n * fact 29 * fact 29
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | n + 4 => nat4 n

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **bnd(t, n, 29) ≤ 2⁻⁸⁵ for 0 ≤ t ≤ 4.** -/
theorem bnd29 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (ht : O.le t (cN K 4)) (n : Nat) :
    O.le (bnd K O F t n 29) (pwR K h 85) := by
  let D := fact n * fact 29 * fact 29
  have pD := pos_of_ge_one K O h1 h10 D (Nat.mul_le_mul (Nat.mul_le_mul (fact_pos n) (fact_pos _)) (fact_pos _))
  have iD := F.inv_pos _ pD.1 pD.2
  -- t^{n+58} ≤ cN(4^{n+58})
  have p1 : O.le (pwR K t (n + 58)) (cN K (4 ^ (n + 58))) := by
    rw [CertSound.cN_pow]; exact SU2Strong4D.pw_mono K O h1 t (cN K 4) ht0 ht (n + 58)
  -- cN(4^{n+58}) · cN(2^85) ≤ cN D
  have p2 : O.le (K.mul (cN K (4 ^ (n + 58))) (cN K (2 ^ 85))) (cN K D) := by
    rw [← cN_mul]; exact cN_mono K O h1 _ _ (nat_all n)
  have hp := AreaLower.pw_nn K O h h0 h1 85
  have one : K.mul (cN K (2 ^ 85)) (pwR K h 85) = K.one := by
    rw [GapInputs.cN_pow2]; exact GapInputs.pow2_h K h hh 85
  -- X·D⁻¹ = (X·2^85)·D⁻¹·h^85 ≤ D·D⁻¹·h^85 = h^85
  have a1 := O.mul_le_mul_right _ _ (F.inv (cN K D)) (O.le_trans _ _ _
    (O.mul_le_mul_right _ _ _ p1 (SU2CharExp.cN_nn K O h1 _)) p2) iD
  have a2 := O.mul_le_mul_right _ _ (pwR K h 85) a1 hp
  rw [F.mul_inv _ pD.2, K.one_mul] at a2
  have e : bnd K O F t n 29 = K.mul (K.mul (K.mul (pwR K t (n + 58)) (cN K (2 ^ 85))) (F.inv (cN K D))) (pwR K h 85) := by
    show K.mul (pwR K t (n + 2 * 29)) (F.inv (cN K D)) = _
    have e' : K.mul (K.mul (K.mul (pwR K t (n + 58)) (cN K (2 ^ 85))) (F.inv (cN K D))) (pwR K h 85)
        = K.mul (K.mul (pwR K t (n + 58)) (F.inv (cN K D))) (K.mul (cN K (2 ^ 85)) (pwR K h 85)) := by lib_ring
    rw [e', one, K.mul_comm _ K.one, K.one_mul]
  rw [e]; exact a2

/-- **Truncation error at Kk = 29, β ≤ 8:** cS(29) ≤ cS(29 + m) ≤ cS(29) + 2⁻⁸⁴. -/
theorem trunc29 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (ht : O.le t (cN K 4)) (n m : Nat) :
    O.le (cS K O F t n 29) (cS K O F t n (29 + m)) ∧
      O.le (cS K O F t n (29 + m)) (K.add (cS K O F t n 29) (K.add (pwR K h 85) (pwR K h 85))) := by
  have hK : O.le (K.add (K.mul t t) (K.mul t t)) (cN K ((29 + 1) * (29 + 1))) := by
    have tt := O.le_trans _ _ _ (O.mul_le_mul_right _ _ t ht ht0)
      (by rw [K.mul_comm]; exact O.mul_le_mul_right _ _ (cN K 4) ht (SU2CharExp.cN_nn K O h1 4))
    have s := O.add_le_add _ _ _ _ tt tt
    refine O.le_trans _ _ _ s ?_
    rw [← cN_mul, ← SU2Char.cN_add]
    exact cN_mono K O h1 _ _ (by decide)
  obtain ⟨l, u⟩ := TruncTail.tail K O F h1 h10 t ht0 n 29 hK m
  refine ⟨l, ?_⟩
  have b := bnd29 K O F h1 h10 h hh h0 t ht0 ht n
  have bnn : O.le K.zero (K.add (bnd K O F t n (29 + m)) (bnd K O F t n (29 + m))) := by
    have := O.add_le_add _ _ _ _ (O.le_trans _ _ _ (term_nn K O F h1 h10 t ht0 n (29 + m)) (term_le K O F h1 h10 t ht0 n (29 + m)))
      (O.le_trans _ _ _ (term_nn K O F h1 h10 t ht0 n (29 + m)) (term_le K O F h1 h10 t ht0 n (29 + m)))
    rw [K.zero_add] at this; exact this
  have u2 : O.le (cS K O F t n (29 + m)) (K.add (cS K O F t n 29) (K.add (bnd K O F t n 29) (bnd K O F t n 29))) := by
    have := O.add_le_add _ _ _ _ (O.le_refl (cS K O F t n (29 + m))) bnn
    rw [DetChain.add_zero'] at this; exact O.le_trans _ _ _ this u
  exact O.le_trans _ _ _ u2 (O.add_le_add _ _ _ _ (O.le_refl _) (O.add_le_add _ _ _ _ b b))

end TruncNum

#print axioms TruncNum.nat4
#print axioms TruncNum.nat_all
#print axioms TruncNum.bnd29
#print axioms TruncNum.trunc29
