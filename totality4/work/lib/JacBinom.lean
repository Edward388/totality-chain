/-
  lib/JacBinom.lean — T46 shared library (G1850–G1854): the binomial value of finite-field Jacobi sums
  (LibKumTower.FFData, N = |K^×|).  Σ_x x^A (1 − x)^B through the binomial theorem and power sums.

    powsum_N        Σ_x x^N = −1
    powsum_off      0 < j < 2N, j ≠ N ⇒ Σ_x x^j = 0
    expand_ab       x^A (1 − x)^B = Σ_{k ≤ B} C(B,k) (−1)^k x^(A+k)
    sum_ab          Σ_x x^A (1 − x)^B = Σ_{k ≤ B} C(B,k) (−1)^k Σ_x x^(A+k)
    jac_binom       0 < A, A + B < 2N, A ≤ N ≤ A + B ⇒ Σ_x x^A (1 − x)^B = −C(B, N − A) (−1)^(N − A)
    jac_binom_lt    0 < A, A + B < N ⇒ Σ_x x^A (1 − x)^B = 0
    jac_val         N = ℓE, 0 < a < ℓ, b < ℓ, a + t = ℓ, t ≤ b ⇒ J(a,b) = −C(Eb, Et)(−1)^(Et)
    jac_val_lt      a + b < ℓ ⇒ J(a,b) = 0
  (For the residue character x^E with N = ℓE: J(a,b) ≡ −(−1)^(E(ℓ−a)) C(Eb, E(ℓ−a)) if a + b ≥ ℓ, 0 if a + b < ℓ.)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.JacMore
import lib.Binom
import lib.LegHasse
import lib.EulerEll

namespace LibJacBinom
open DetChain LibRing LibMod LibKumTower LibKumUnits LibSum LibOrd

variable {T : Type} (G : FFData T)

theorem units_succ : ∃ L, (erase G.dec G.K.zero G.els).length = L + 1 ∧ ∀ x, x ≠ G.K.zero → pw G.K x (L + 1) = G.K.one := by
  letI := G.dec
  obtain ⟨L, hL⟩ := LibSymFiber.len_pos (mem_erase G.dec G.K.zero G.one_ne (G.comp G.K.one))
  exact ⟨L, hL, fun x hx => by rw [← hL]; exact LibSymCrit.fer' G x hx⟩

/-- **Σ_x x^N = −1.** -/
theorem powsum_N : sum (toSemi G.K) (fun x => pw G.K x (erase G.dec G.K.zero G.els).length) G.els = G.K.neg G.K.one := by
  letI := G.dec
  obtain ⟨L, hL, hfer⟩ := units_succ G
  have hlen : G.els.length = L + 2 := by rw [LibSymCharTriv.ff_len, hL]
  have hq : castN G.K (L + 2) = G.K.zero := by rw [← hlen]; exact LibSymCharTriv.ff_card_zero G
  have e := LibFFSum.powsum_div G.K G.els G.dist G.comp L hlen hfer hq 0
  rw [hL]; rw [show (L + 1) * (0 + 1) = L + 1 by lib_nat] at e; exact e

/-- **Σ_x x^j = 0 for 0 < j < 2N, j ≠ N.** -/
theorem powsum_off (j : Nat) (hj0 : 0 < j) (hj : j < 2 * (erase G.dec G.K.zero G.els).length)
    (hne : j ≠ (erase G.dec G.K.zero G.els).length) : sum (toSemi G.K) (fun x => pw G.K x j) G.els = G.K.zero := by
  letI := G.dec
  obtain ⟨L, hL, hfer⟩ := units_succ G
  obtain ⟨g, hg, ho, _⟩ := LibSymCrit.ff_prim_root G
  generalize (erase G.dec G.K.zero G.els).length = N at hj hne ho hL
  have hgN : pw G.K g N = G.K.one := (LibPrimRoot.pw_eq G.K g N).symm.trans ho.2.1
  have hgj : pw G.K g j ≠ G.K.one := by
    cases Nat.lt_or_ge j N with
    | inl h => exact fun e => ho.2.2 j hj0 h ((LibPrimRoot.pw_eq G.K g j).trans e)
    | inr h =>
      obtain ⟨d, hd⟩ := Nat.le.dest h
      have hd0 : 0 < d := by
        cases d with
        | zero => exact absurd (by rw [← hd]; rfl : j = N) hne
        | succ d' => exact Nat.succ_pos d'
      have hdN : d < N := by
        have : N + d < N + N := by rw [hd]; rw [show N + N = 2 * N by lib_nat]; exact hj
        exact Nat.lt_of_add_lt_add_left this
      intro e
      rw [← hd, LibEuler.pw_add_r, hgN] at e
      have e2 : pw G.K g d = G.K.one := by rw [← e]; lib_ring
      exact ho.2.2 d hd0 hdN ((LibPrimRoot.pw_eq G.K g d).trans e2)
  exact LibFFSum.powsum_nontriv G.K G.nozd G.els G.dist G.comp L hfer j g hg hgj

theorem add_cancel_l : ∀ A k t : Nat, A + k = A + t → k = t
  | 0, k, t, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | A + 1, k, t, h => add_cancel_l A k t (Nat.succ.inj (by
      show A + k + 1 = A + t + 1
      rw [show A + k + 1 = A + 1 + k by lib_nat, h]; lib_nat))

theorem expand_ab (x : T) (A B : Nat) :
    G.K.mul (pw G.K x A) (pw G.K (G.K.add G.K.one (G.K.neg x)) B)
      = sum (toSemi G.K) (fun k => G.K.mul (G.K.mul (castN G.K (LibBinom.C B k)) (pw G.K (G.K.neg G.K.one) k))
          (pw G.K x (A + k))) (rng (B + 1)) := by
  letI := G.dec
  rw [show G.K.add G.K.one (G.K.neg x) = G.K.add (G.K.neg x) G.K.one by lib_ring, LibBinom.binom G.K (G.K.neg x) G.K.one B]
  refine (mul_sum (toSemi G.K) (pw G.K x A) _ _).trans ?_
  refine sum_ext (toSemi G.K) _ _ (fun k => ?_) _
  show G.K.mul (pw G.K x A) (G.K.mul (castN G.K (LibBinom.C B k)) (G.K.mul (pw G.K (G.K.neg x) k) (pw G.K G.K.one (B - k)))) = _
  rw [LibFermat.pw_one, show G.K.neg x = G.K.mul (G.K.neg G.K.one) x by lib_ring, LibEuler.mul_pw_r, LibEuler.pw_add_r]
  generalize castN G.K (LibBinom.C B k) = c; generalize pw G.K (G.K.neg G.K.one) k = s
  generalize pw G.K x A = u; generalize pw G.K x k = v; lib_ring

theorem sum_ab (A B : Nat) :
    sum (toSemi G.K) (fun x => G.K.mul (pw G.K x A) (pw G.K (G.K.add G.K.one (G.K.neg x)) B)) G.els
      = sum (toSemi G.K) (fun k => G.K.mul (G.K.mul (castN G.K (LibBinom.C B k)) (pw G.K (G.K.neg G.K.one) k))
          (sum (toSemi G.K) (fun x => pw G.K x (A + k)) G.els)) (rng (B + 1)) := by
  rw [sum_ext (toSemi G.K) _ _ (fun x => expand_ab G x A B) G.els, sum_swap (toSemi G.K)]
  exact sum_ext (toSemi G.K) _ _ (fun k => (mul_sum (toSemi G.K) _ (fun x => pw G.K x (A + k)) G.els).symm) _

/-- **Binomial value: Σ_x x^A (1 − x)^B = −C(B,t)(−1)^t where A + t = N.** -/
theorem jac_binom (A B t : Nat) (hA : 0 < A) (hAB : A + B < 2 * (erase G.dec G.K.zero G.els).length)
    (ht : A + t = (erase G.dec G.K.zero G.els).length) (htB : t ≤ B) :
    sum (toSemi G.K) (fun x => G.K.mul (pw G.K x A) (pw G.K (G.K.add G.K.one (G.K.neg x)) B)) G.els
      = G.K.neg (G.K.mul (castN G.K (LibBinom.C B t)) (pw G.K (G.K.neg G.K.one) t)) := by
  rw [sum_ab, LibLegHasse.sum_single G.K _ t (B + 1) (Nat.lt_succ_of_le htB) (fun k hk hkt => ?_), ht, powsum_N]
  · generalize G.K.mul (castN G.K (LibBinom.C B t)) (pw G.K (G.K.neg G.K.one) t) = u; lib_ring
  · rw [powsum_off G (A + k) (Nat.lt_of_lt_of_le hA (Nat.le_add_right A k))
      (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_of_lt_succ hk) A) hAB)
      (fun e => hkt (add_cancel_l A k t (e.trans ht.symm)))]
    generalize G.K.mul (castN G.K (LibBinom.C B k)) (pw G.K (G.K.neg G.K.one) k) = u; lib_ring

/-- **Σ_x x^A (1 − x)^B = 0 when 0 < A, A + B < N.** -/
theorem jac_binom_lt (A B : Nat) (hA : 0 < A) (hAB : A + B < (erase G.dec G.K.zero G.els).length) :
    sum (toSemi G.K) (fun x => G.K.mul (pw G.K x A) (pw G.K (G.K.add G.K.one (G.K.neg x)) B)) G.els = G.K.zero := by
  rw [sum_ab, sum_ext_mem (toSemi G.K) _ (fun _ => G.K.zero) _ (fun k hk => ?_)]
  · exact sum_zero (toSemi G.K) _
  · have hk' := LibBinom.mem_rng hk
    have hlt : A + k < (erase G.dec G.K.zero G.els).length :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_of_lt_succ hk') A) hAB
    rw [powsum_off G (A + k) (Nat.lt_of_lt_of_le hA (Nat.le_add_right A k))
      (Nat.lt_of_lt_of_le hlt (by rw [show 2 * (erase G.dec G.K.zero G.els).length
        = (erase G.dec G.K.zero G.els).length + (erase G.dec G.K.zero G.els).length by lib_nat]; exact Nat.le_add_right _ _))
      (fun e => Nat.lt_irrefl _ (e ▸ hlt))]
    generalize G.K.mul (castN G.K (LibBinom.C B k)) (pw G.K (G.K.neg G.K.one) k) = u; lib_ring

theorem jac_eq_ab (E a b : Nat) : LibJacFF.jac G E a b
    = sum (toSemi G.K) (fun x => G.K.mul (pw G.K x (E * a)) (pw G.K (G.K.add G.K.one (G.K.neg x)) (E * b))) G.els := by
  unfold LibJacFF.jac
  exact sum_ext (toSemi G.K) _ _ (fun x => by rw [LibEuler.pw_mul_r, LibEuler.pw_mul_r]) _

/-- **J(a,b) = −C(Eb, Et)(−1)^(Et) when a + t = ℓ, t ≤ b (a + b ≥ ℓ), 0 < a, b < ℓ.** -/
theorem jac_val (n E : Nat) (hU : (erase G.dec G.K.zero G.els).length = (n + 2) * E) (a b t : Nat) (ha : 0 < a)
    (ha' : a < n + 2) (hb : b < n + 2) (hat : a + t = n + 2) (htb : t ≤ b) :
    LibJacFF.jac G E a b = G.K.neg (G.K.mul (castN G.K (LibBinom.C (E * b) (E * t))) (pw G.K (G.K.neg G.K.one) (E * t))) := by
  have hE0 : 0 < E := by
    cases E with
    | zero =>
      letI := G.dec
      obtain ⟨L, hL⟩ := LibSymFiber.len_pos (mem_erase G.dec G.K.zero G.one_ne (G.comp G.K.one))
      rw [hL] at hU; exact Nat.noConfusion hU
    | succ e => exact Nat.succ_pos e
  have hab2 : a + b < 2 * (n + 2) := by
    rw [show 2 * (n + 2) = (n + 2) + (n + 2) by lib_nat]; exact Nat.add_lt_add ha' hb
  have hAB : E * a + E * b < 2 * (erase G.dec G.K.zero G.els).length := by
    rw [hU, show E * a + E * b = (a + b) * E by lib_nat, show 2 * ((n + 2) * E) = (2 * (n + 2)) * E by lib_nat]
    exact LibEulerEll.lt_mul_r (a + b) (2 * (n + 2)) hab2 E hE0
  rw [jac_eq_ab]
  exact jac_binom G (E * a) (E * b) (E * t) (Nat.mul_pos hE0 ha) hAB
    (by rw [hU, show E * a + E * t = E * (a + t) by lib_nat, hat]; lib_nat) (Nat.mul_le_mul_left E htb)

/-- **J(a,b) = 0 when a + b < ℓ, 0 < a.** -/
theorem jac_val_lt (n E : Nat) (hU : (erase G.dec G.K.zero G.els).length = (n + 2) * E) (a b : Nat) (ha : 0 < a)
    (hab : a + b < n + 2) : LibJacFF.jac G E a b = G.K.zero := by
  have hE0 : 0 < E := by
    cases E with
    | zero =>
      letI := G.dec
      obtain ⟨L, hL⟩ := LibSymFiber.len_pos (mem_erase G.dec G.K.zero G.one_ne (G.comp G.K.one))
      rw [hL] at hU; exact Nat.noConfusion hU
    | succ e => exact Nat.succ_pos e
  rw [jac_eq_ab]
  exact jac_binom_lt G (E * a) (E * b) (Nat.mul_pos hE0 ha) (by
    rw [hU, show E * a + E * b = (a + b) * E by lib_nat]; exact LibEulerEll.lt_mul_r (a + b) (n + 2) hab E hE0)

end LibJacBinom

#print axioms LibJacBinom.units_succ
#print axioms LibJacBinom.powsum_N
#print axioms LibJacBinom.powsum_off
#print axioms LibJacBinom.add_cancel_l
#print axioms LibJacBinom.expand_ab
#print axioms LibJacBinom.sum_ab
#print axioms LibJacBinom.jac_binom
#print axioms LibJacBinom.jac_binom_lt
#print axioms LibJacBinom.jac_eq_ab
#print axioms LibJacBinom.jac_val
#print axioms LibJacBinom.jac_val_lt
