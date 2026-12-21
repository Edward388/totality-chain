/-
  lib/BetaFF.lean — T46 shared library, cycle 254: beta sums over a finite field (mod p).

  Finite field data (LibFFSum), q − 1 = n + 1:
    beta_ff      1 ≤ a ≤ n + 1 ≤ a + b < 2(n + 1) ⇒ Σ_x x^a (1 − x)^b = −(−1)^(n+1−a) C(b, n + 1 − a)
    jacobi_ff    n + 1 = 2h ⇒ Σ_x (x(1 − x))^h = −(−1)^h          (mod p shadow of the Jacobi sum J(χ, χ))
  (Finite field version of B(a, b); expand (1 − x)^b binomially and keep only the coefficient of x^(q−1) — same method as LegHasse, a single sum.)
  Lean 4 core only, no axioms.
-/
import lib.QuartHasse
import lib.LegSymm

namespace LibBetaFF
open DetChain LibRing LibSum LibSemi LibBinom LibFFSum LibDist LibFFPoly LibPoly LibLegSum LibLegHasse

section
variable {R : Type} (K : CRing R)

theorem expandB (x : R) (a b : Nat) :
    K.mul (pw K x a) (pw K (sub K K.one x) b)
      = sum (toSemi K) (fun i => K.mul (K.mul (castN K (C b i)) (pw K (K.neg K.one) i)) (pw K x (a + i))) (rng (b + 1)) := by
  rw [show sub K K.one x = K.add (K.neg x) K.one by unfold sub; lib_ring, binom K (K.neg x) K.one b, mulS]
  apply sum_ext (toSemi K); intro i
  unfold LibBinom.T
  rw [LibLegSymm.pw_neg, LibFermat.pw_one, LibEuler.pw_add_r]
  lib_ring
end

variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)

include hK h10 hd hall hlen hfer hq in
/-- e ≠ n + 1, e < 2(n + 1) ⇒ Σ_x x^e = 0. -/
theorem powsum_ne (e : Nat) (hne : e ≠ n + 1) (hlt : e < 2 * (n + 1)) : sum (toSemi K) (fun x => pw K x e) els = K.zero := by
  cases Nat.lt_or_ge e (n + 1) with
  | inl l => exact powsum_low K hK h10 els hd hall n hlen hfer hq e l
  | inr g =>
    have g' : n + 1 < e := Nat.lt_of_le_of_ne g (fun x => hne x.symm)
    obtain ⟨u, eu⟩ := LibNatSub.le_ex (show n + 1 + 1 ≤ e from g')
    rw [show e = (n + 1) + (u + 1) by rw [eu]; lib_nat]
    apply LibQuartHasse.powsum_shift K hK h10 els hd hall n hlen hfer hq u
    have : n + 1 + 1 + u < (n + 1) + (n + 1) := by rw [← eu, show (n + 1) + (n + 1) = 2 * (n + 1) by lib_nat]; exact hlt
    exact LibQuartHasse.le_cancel_l (n + 1) (show n + 1 + (u + 1 + 1) ≤ n + 1 + (n + 1) by
      rw [show n + 1 + (u + 1 + 1) = n + 1 + 1 + u + 1 by lib_nat]; exact this)

include hK h10 hd hall hlen hfer hq in
/-- **Beta sum.** -/
theorem beta_ff (a b : Nat) (ha1 : 1 ≤ a) (ha : a ≤ n + 1) (hab : n + 1 ≤ a + b) (hab2 : a + b < 2 * (n + 1)) :
    sum (toSemi K) (fun x => K.mul (pw K x a) (pw K (sub K K.one x) b)) els
      = K.neg (K.mul (pw K (K.neg K.one) (n + 1 - a)) (castN K (C b (n + 1 - a)))) := by
  rw [sum_ext (toSemi K) _ _ (fun x => expandB K x a b), sum_swap (toSemi K)]
  rw [sum_ext (toSemi K) _ (fun i => K.mul (K.mul (castN K (C b i)) (pw K (K.neg K.one) i))
      (sum (toSemi K) (fun x => pw K x (a + i)) els)) (fun i => (mulS K _ _ _).symm)]
  obtain ⟨t, et⟩ := LibNatSub.le_ex ha
  have ht : n + 1 - a = t := by rw [et]; exact LibNatSub.add_sub_l a t
  have htb : t < b + 1 := by
    apply Nat.lt_succ_of_le
    have : a + t ≤ a + b := by rw [← et]; exact hab
    exact LibQuartHasse.le_cancel_l a this
  rw [sum_single K _ t (b + 1) htb (fun i hi hne => by
    rw [powsum_ne K hK h10 els hd hall n hlen hfer hq (a + i) (fun e => hne (by
        have : a + i = a + t := e.trans et
        exact Nat.le_antisymm (LibQuartHasse.le_cancel_l a (Nat.le_of_eq this)) (LibQuartHasse.le_cancel_l a (Nat.le_of_eq this.symm))))
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_of_lt_succ hi) a) hab2)]
    lib_ring)]
  rw [show a + t = (n + 1) * (0 + 1) by rw [← et]; lib_nat, powsum_div K els hd hall n hlen hfer hq 0, ht]
  lib_ring

include hK h10 hd hall hlen hfer hq in
/-- **Σ_x (x(1 − x))^h = −(−1)^h.** -/
theorem jacobi_ff (h : Nat) (hn : n + 1 = 2 * h) :
    sum (toSemi K) (fun x => pw K (K.mul x (sub K K.one x)) h) els = K.neg (pw K (K.neg K.one) h) := by
  have hh : 1 ≤ h := by
    cases h with
    | zero => exact Nat.noConfusion hn
    | succ d => exact Nat.succ_le_succ (Nat.zero_le d)
  rw [sum_ext (toSemi K) _ _ (fun x => LibCentralBinom2.pw_mul K x (sub K K.one x) h)]
  have e1 : h ≤ n + 1 := by rw [hn, show 2 * h = h + h by lib_nat]; exact Nat.le_add_right _ _
  rw [beta_ff K hK h10 els hd hall n hlen hfer hq h h hh e1 (by rw [hn, show 2 * h = h + h by lib_nat]; exact Nat.le_refl _)
    (by rw [hn, show 2 * (2 * h) = (h + h) + (h + h) by lib_nat]
        exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans hh (Nat.le_add_right h h))))]
  have : n + 1 - h = h := by rw [hn, show 2 * h = h + h by lib_nat]; exact LibNatSub.add_sub_l h h
  rw [this, LibFermat.C_self]; lib_ring

end LibBetaFF

#print axioms LibBetaFF.expandB
#print axioms LibBetaFF.powsum_ne
#print axioms LibBetaFF.beta_ff
#print axioms LibBetaFF.jacobi_ff
