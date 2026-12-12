/-
  ym/TruncNum60 — T45, G5: base Kk = 60 for β ≤ 16. For 0 ≤ t ≤ 8: bnd(t, n, 60) = t^{n+120}/(n! 60! 60!) ≤ 2⁻¹⁷¹, from
  8^{n+120}·2¹⁷¹ ≤ n!·60!², so cS(60) ≤ cS(60 + m) ≤ cS(60) + 2⁻¹⁷⁰ for every m. Lean 4 core only, no axioms.
-/
import ym.TruncTail
import ym.GapInputs
import ym.CertSound

namespace TruncNum60

open YMChain LinkIntegral SU2Char SU2CharExp

theorem step (A B C T n : Nat) (ih : A * T ≤ B * C * C) : A * 8 * T ≤ B * (n + 8 + 1) * C * C := by
  have e1 : A * 8 * T = 8 * (A * T) := by lib_nat
  have e2 : B * (n + 8 + 1) * C * C = (n + 8 + 1) * (B * C * C) := by lib_nat
  rw [e1, e2]
  exact Nat.mul_le_mul (Nat.le_add_left 8 (n + 1)) ih

theorem fs (m : Nat) : fact (m + 1) = fact m * (m + 1) := rfl

theorem nat8 : ∀ n, 8 ^ (n + 8 + 120) * 2 ^ 171 ≤ fact (n + 8) * fact 60 * fact 60
  | 0 => by decide
  | n + 1 => by
    have x1 : n + 1 + 8 + 120 = (n + 8 + 120) + 1 := by lib_nat
    have x2 : n + 1 + 8 = (n + 8) + 1 := by lib_nat
    rw [x1, x2, Nat.pow_succ, fs]
    exact step _ _ _ _ n (nat8 n)

theorem nat_all : ∀ n, 8 ^ (n + 120) * 2 ^ 171 ≤ fact n * fact 60 * fact 60
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | 5 => by decide
  | 6 => by decide
  | 7 => by decide
  | n + 8 => nat8 n

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **bnd(t, n, 60) ≤ 2⁻¹⁷¹ for 0 ≤ t ≤ 8.** -/
theorem bnd60 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (ht : O.le t (cN K 8)) (n : Nat) :
    O.le (bnd K O F t n 60) (pwR K h 171) := by
  let D := fact n * fact 60 * fact 60
  have pD := pos_of_ge_one K O h1 h10 D (Nat.mul_le_mul (Nat.mul_le_mul (fact_pos n) (fact_pos _)) (fact_pos _))
  have iD := F.inv_pos _ pD.1 pD.2
  -- t^{n+120} ≤ cN(8^{n+120})
  have p1 : O.le (pwR K t (n + 120)) (cN K (8 ^ (n + 120))) := by
    rw [CertSound.cN_pow]; exact SU2Strong4D.pw_mono K O h1 t (cN K 8) ht0 ht (n + 120)
  -- cN(8^{n+120}) · cN(2^171) ≤ cN D
  have p2 : O.le (K.mul (cN K (8 ^ (n + 120))) (cN K (2 ^ 171))) (cN K D) := by
    rw [← cN_mul]; exact cN_mono K O h1 _ _ (nat_all n)
  have hp := AreaLower.pw_nn K O h h0 h1 171
  have one : K.mul (cN K (2 ^ 171)) (pwR K h 171) = K.one := by
    rw [GapInputs.cN_pow2]; exact GapInputs.pow2_h K h hh 171
  -- X·D⁻¹ = (X·2^171)·D⁻¹·h^171 ≤ h^171
  have a1 := O.mul_le_mul_right _ _ (F.inv (cN K D)) (O.le_trans _ _ _
    (O.mul_le_mul_right _ _ _ p1 (SU2CharExp.cN_nn K O h1 _)) p2) iD
  have a2 := O.mul_le_mul_right _ _ (pwR K h 171) a1 hp
  rw [F.mul_inv _ pD.2, K.one_mul] at a2
  have e : bnd K O F t n 60 = K.mul (K.mul (K.mul (pwR K t (n + 120)) (cN K (2 ^ 171))) (F.inv (cN K D))) (pwR K h 171) := by
    show K.mul (pwR K t (n + 2 * 60)) (F.inv (cN K D)) = _
    have e' : K.mul (K.mul (K.mul (pwR K t (n + 120)) (cN K (2 ^ 171))) (F.inv (cN K D))) (pwR K h 171)
        = K.mul (K.mul (pwR K t (n + 120)) (F.inv (cN K D))) (K.mul (cN K (2 ^ 171)) (pwR K h 171)) := by lib_ring
    rw [e', one, K.mul_comm _ K.one, K.one_mul]
  rw [e]; exact a2

/-- **Truncation error at Kk = 60, β ≤ 16:** cS(60) ≤ cS(60 + m) ≤ cS(60) + 2⁻¹⁷⁰. -/
theorem trunc60 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (t : R) (ht0 : O.le K.zero t) (ht : O.le t (cN K 8)) (n m : Nat) :
    O.le (cS K O F t n 60) (cS K O F t n (60 + m)) ∧
      O.le (cS K O F t n (60 + m)) (K.add (cS K O F t n 60) (K.add (pwR K h 171) (pwR K h 171))) := by
  have hK : O.le (K.add (K.mul t t) (K.mul t t)) (cN K ((60 + 1) * (60 + 1))) := by
    have tt := O.le_trans _ _ _ (O.mul_le_mul_right _ _ t ht ht0)
      (by rw [K.mul_comm]; exact O.mul_le_mul_right _ _ (cN K 8) ht (SU2CharExp.cN_nn K O h1 8))
    have s := O.add_le_add _ _ _ _ tt tt
    refine O.le_trans _ _ _ s ?_
    rw [← cN_mul, ← SU2Char.cN_add]
    exact cN_mono K O h1 _ _ (by decide)
  obtain ⟨l, u⟩ := TruncTail.tail K O F h1 h10 t ht0 n 60 hK m
  refine ⟨l, ?_⟩
  have b := bnd60 K O F h1 h10 h hh h0 t ht0 ht n
  have bnn : O.le K.zero (K.add (bnd K O F t n (60 + m)) (bnd K O F t n (60 + m))) := by
    have := O.add_le_add _ _ _ _ (O.le_trans _ _ _ (term_nn K O F h1 h10 t ht0 n (60 + m)) (term_le K O F h1 h10 t ht0 n (60 + m)))
      (O.le_trans _ _ _ (term_nn K O F h1 h10 t ht0 n (60 + m)) (term_le K O F h1 h10 t ht0 n (60 + m)))
    rw [K.zero_add] at this; exact this
  have u2 : O.le (cS K O F t n (60 + m)) (K.add (cS K O F t n 60) (K.add (bnd K O F t n 60) (bnd K O F t n 60))) := by
    have := O.add_le_add _ _ _ _ (O.le_refl (cS K O F t n (60 + m))) bnn
    rw [DetChain.add_zero'] at this; exact O.le_trans _ _ _ this u
  exact O.le_trans _ _ _ u2 (O.add_le_add _ _ _ _ (O.le_refl _) (O.add_le_add _ _ _ _ b b))

end TruncNum60

#print axioms TruncNum60.nat8
#print axioms TruncNum60.nat_all
#print axioms TruncNum60.bnd60
#print axioms TruncNum60.trunc60
