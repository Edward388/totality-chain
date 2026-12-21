/-
  lib/QuartHasse.lean — T46 shared library, cycle 238: Hasse value of the quartic twist y² = x³ + Dx.

  Finite-field data (LibFFSum), q − 1 = n + 1 = 2h:
    powsum_shift    1 ≤ r < q − 1 ⇒ Σ_x x^((q−1) + r) = 0
    quart_even      h = 2j:     Σ_x (x(x² + D))^h = −C(2j, j) D^j
    quart_odd       h = 2j + 1: Σ_x (x(x² + D))^h = 0
  (a_q(y² = x³ + Dx) ≡ C(2j, j) D^j (mod p); the mod-p shadow of φ(D) in agent1 QuarticFamily/FamilyHD, general D.)
  Lean 4 core only, no axioms.
-/
import lib.LegHasse

namespace LibQuartHasse
open DetChain LibRing LibSum LibSemi LibBinom LibFFSum LibDist LibFFPoly LibPoly LibLegSum LibLegHasse

theorem even_ne_odd : ∀ i j : Nat, 2 * i ≠ 2 * j + 1
  | 0, j, h => Nat.noConfusion (show 0 = (2 * j) + 1 from h)
  | i + 1, 0, h => by
    have h' : (2 * i + 1) + 1 = 0 + 1 := (show 2 * (i + 1) = 2 * i + 1 + 1 by lib_nat).symm.trans h
    exact Nat.noConfusion (Nat.succ.inj h')
  | i + 1, j + 1, h => by
    have h' : (2 * i) + 1 + 1 = (2 * j + 1) + 1 + 1 :=
      (show 2 * (i + 1) = 2 * i + 1 + 1 by lib_nat).symm.trans (h.trans (by lib_nat))
    exact even_ne_odd i j (Nat.succ.inj (Nat.succ.inj h'))

theorem le_cancel_l : ∀ (h : Nat) {a b : Nat}, h + a ≤ h + b → a ≤ b
  | 0, a, b, H => by rw [Nat.zero_add, Nat.zero_add] at H; exact H
  | h + 1, a, b, H => by
    rw [show h + 1 + a = (h + a) + 1 by lib_nat, show h + 1 + b = (h + b) + 1 by lib_nat] at H
    exact le_cancel_l h (Nat.le_of_succ_le_succ H)

section
variable {R : Type} (K : CRing R)

def qF (D x : R) : R := K.mul x (K.add (K.mul x x) D)

theorem expandQ (D x : R) (h : Nat) :
    pw K (qF K D x) h = sum (toSemi K) (fun i => K.mul (K.mul (castN K (C h i)) (pw K D (h - i))) (pw K x (h + i + i))) (rng (h + 1)) := by
  unfold qF
  rw [LibCentralBinom2.pw_mul, binom K (K.mul x x) D h, mulS]
  apply sum_ext (toSemi K); intro i
  unfold LibBinom.T
  rw [LibCentralBinom2.pw_mul, LibEuler.pw_add_r K x (h + i), LibEuler.pw_add_r K x h]
  lib_ring
end

section FF
variable {R : Type} [DecidableEq R] (K : CRing R)
variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one) (hq : castN K (n + 2) = K.zero)

include hK h10 hd hall hlen hfer hq in
theorem powsum_shift (u : Nat) (hr : u + 1 < n + 1) : sum (toSemi K) (fun x => pw K x ((n + 1) + (u + 1))) els = K.zero := by
  rw [sum_ext (toSemi K) _ (fun x => pw K x (u + 1)) (fun x => by
    by_cases hx : x = K.zero
    · rw [hx, show n + 1 + (u + 1) = (n + 1 + u) + 1 by lib_nat, pw_zero_succ, pw_zero_succ]
    · rw [LibEuler.pw_add_r, hfer x hx]; exact K.one_mul _)]
  exact powsum_low K hK h10 els hd hall n hlen hfer hq (u + 1) hr

include hK h10 hd hall hlen hfer hq in
/-- i ≤ h, i + i ≠ h ⇒ Σ_x x^(h + 2i) = 0. -/
theorem powsum_q_off (h : Nat) (hn : n + 1 = 2 * h) (i : Nat) (hi : i ≤ h) (hne : i + i ≠ h) :
    sum (toSemi K) (fun x => pw K x (h + i + i)) els = K.zero := by
  cases Nat.lt_or_ge (i + i) h with
  | inl hlt =>
    obtain ⟨u, eu⟩ := LibNatSub.le_ex (show i + i + 1 ≤ h from hlt)
    apply powsum_low K hK h10 els hd hall n hlen hfer hq
    have k : 2 * h = (h + i + i + 1) + u :=
      (show 2 * h = h + h by lib_nat).trans ((congrArg (fun t => h + t) eu).trans (by lib_nat))
    rw [hn, k]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)
  | inr hge =>
    have hgt : h < i + i := Nat.lt_of_le_of_ne hge (fun e => hne e.symm)
    obtain ⟨u, eu⟩ := LibNatSub.le_ex (show h + 1 ≤ i + i from hgt)
    obtain ⟨d, ed⟩ := LibNatSub.le_ex hi
    have hE : h + i + i = (n + 1) + (u + 1) := by
      rw [hn]; exact (show h + i + i = h + (i + i) by lib_nat).trans ((congrArg (fun t => h + t) eu).trans (by lib_nat))
    rw [hE]
    apply powsum_shift K hK h10 els hd hall n hlen hfer hq u
    rw [hn]
    -- u + 1 ≤ h ≤ ... : i + i = h + 1 + u ≤ 2h ⇒ u + 1 ≤ h < 2h
    have h1 : h + 1 + u ≤ h + h := by rw [← eu, ed]; show i + i ≤ i + d + (i + d); rw [show i + d + (i + d) = (i + i) + (d + d) by lib_nat]; exact Nat.le_add_right _ _
    have h2 : u + 1 ≤ h := by
      have := le_cancel_l h (show h + (u + 1) ≤ h + h by rw [show h + (u + 1) = h + 1 + u by lib_nat]; exact h1)
      exact this
    show u + 1 + 1 ≤ 2 * h
    have hpos : 1 ≤ h := Nat.le_trans (Nat.le_add_left 1 u) h2
    rw [show 2 * h = h + h by lib_nat]
    exact Nat.add_le_add h2 hpos

include hK h10 hd hall hlen hfer hq in
/-- **h = 2j:** Σ_x (x(x² + D))^h = −C(2j, j) D^j. -/
theorem quart_even (j : Nat) (hn : n + 1 = 2 * (2 * j)) (D : R) :
    sum (toSemi K) (fun x => pw K (qF K D x) (2 * j)) els = K.neg (K.mul (castN K (C (2 * j) j)) (pw K D j)) := by
  rw [sum_ext (toSemi K) _ _ (fun x => expandQ K D x (2 * j)), sum_swap (toSemi K)]
  rw [sum_ext (toSemi K) _ (fun i => K.mul (K.mul (castN K (C (2 * j) i)) (pw K D (2 * j - i)))
      (sum (toSemi K) (fun x => pw K x (2 * j + i + i)) els)) (fun i => (mulS K _ _ _).symm)]
  have hj : j < 2 * j + 1 := Nat.lt_succ_of_le (show j ≤ 2 * j by rw [show 2 * j = j + j by lib_nat]; exact Nat.le_add_right _ _)
  rw [sum_single K _ j (2 * j + 1) hj (fun i hi hne => by
    rw [powsum_q_off K hK h10 els hd hall n hlen hfer hq (2 * j) hn i (Nat.le_of_lt_succ hi)
      (fun e => hne (by
        have : i + i = j + j := e.trans (by lib_nat)
        cases Nat.lt_trichotomy i j with
        | inl l => exact absurd this (Nat.ne_of_lt (Nat.add_lt_add l l))
        | inr r => cases r with
          | inl q => exact q
          | inr g => exact absurd this (Nat.ne_of_gt (Nat.add_lt_add g g))))]
    lib_ring)]
  have e1 : 2 * j + j + j = (n + 1) * (0 + 1) := by rw [hn]; lib_nat
  have e2 : 2 * j - j = j := by rw [show 2 * j = j + j by lib_nat]; exact LibNatSub.add_sub_l j j
  rw [e1, powsum_div K els hd hall n hlen hfer hq 0, e2]
  lib_ring

include hK h10 hd hall hlen hfer hq in
/-- **h = 2j + 1:** Σ_x (x(x² + D))^h = 0. -/
theorem quart_odd (j : Nat) (hn : n + 1 = 2 * (2 * j + 1)) (D : R) :
    sum (toSemi K) (fun x => pw K (qF K D x) (2 * j + 1)) els = K.zero := by
  rw [sum_ext (toSemi K) _ _ (fun x => expandQ K D x (2 * j + 1)), sum_swap (toSemi K)]
  rw [sum_ext_mem (toSemi K) _ (fun _ => K.zero) _ (fun i hi => by
    rw [← mulS, powsum_q_off K hK h10 els hd hall n hlen hfer hq (2 * j + 1) hn i (Nat.le_of_lt_succ (mem_rng hi))
      (fun e => by
        -- i + i = 2j + 1 has the wrong parity
        have : 2 * i = 2 * j + 1 := (show 2 * i = i + i by lib_nat).trans e
        exact even_ne_odd i j this)]
    lib_ring)]
  exact sum_zero (toSemi K) _
end FF

end LibQuartHasse

#print axioms LibQuartHasse.even_ne_odd
#print axioms LibQuartHasse.le_cancel_l
#print axioms LibQuartHasse.expandQ
#print axioms LibQuartHasse.powsum_shift
#print axioms LibQuartHasse.powsum_q_off
#print axioms LibQuartHasse.quart_even
#print axioms LibQuartHasse.quart_odd
