/-
  lib/Lind17.lean — T46 shared library (G2147): the curve 2w² = u⁴ − 17v⁴ (Lind–Reichardt, an element of Sha[2]),
  first step: the local facts at 17.
    tab17          residue table: 2t⁴ ≡ u⁴ (mod 17) ⇒ 17 ∣ t, u   (2 is not a fourth power mod 17)
    quart17        the same for integers t, u
    w_notP, w_not17  2w² = u⁴ − P v⁴, su + rv = 1 (gcd(u, v) = 1) ⇒ P ∤ w (P prime, symbolic; then P = 17)
    final17        if moreover w ≡ s² (mod 17) for some s, contradiction
  So the whole proof reduces to: w is a square mod 17 (all odd prime factors p of w have (17/p) = 1, hence
  (p/17) = 1 by reciprocity; (2/17) = (−1/17) = 1).  Lean 4 core only, no axioms.
-/
import lib.LocalTern
import lib.LegTern

namespace LibLind17
open LibGcd LibMod LibNatMod LibNormPiA LibLocalTern LibLegTern

def row17 (t u : Nat) : Bool :=
  !(Nat.beq ((2 * (t * t * (t * t)) + 16 * (u * u * (u * u))) % 17) 0) || (Nat.beq (t % 17) 0 && Nat.beq (u % 17) 0)

def tab17 : Bool := allT (fun t => allT (fun u => row17 t u) 17) 17

theorem tab17_true : tab17 = true := by decide

theorem p17 : ∀ d, d ∣ 17 → d = 1 ∨ d = 17 := LibPrimeTest.isPrimeB_sound (by decide)

/-- **2t⁴ ≡ u⁴ (mod 17) ⇒ 17 ∣ t, u.** -/
theorem quart17 {t u : Int} (h : IDv (17 : Int) (2 * (t * t * (t * t)) - u * u * (u * u))) :
    IDv (17 : Int) t ∧ IDv (17 : Int) u := by
  obtain ⟨kt, x, hx, et⟩ := int_rem (m := 17) (by decide) t
  obtain ⟨ku, y, hy, eu⟩ := int_rem (m := 17) (by decide) u
  have gt := cg_of_rem et
  have gu := cg_of_rem eu
  have hred : Cg 17 (2 * (t * t * (t * t)) + 16 * (u * u * (u * u))) (((2 * (x * x * (x * x)) + 16 * (y * y * (y * y)) : Nat) : Int)) := by
    show Cg 17 _ ((2 : Int) * ((x : Int) * (x : Int) * ((x : Int) * (x : Int))) + 16 * ((y : Int) * (y : Int) * ((y : Int) * (y : Int))))
    exact cg_add (cg_mul (cg_refl 17 2) (cg_mul (cg_mul gt gt) (cg_mul gt gt)))
      (cg_mul (cg_refl 17 16) (cg_mul (cg_mul gu gu) (cg_mul gu gu)))
  have hN : IDv ((17 : Nat) : Int) (2 * (t * t * (t * t)) + 16 * (u * u * (u * u))) := by
    obtain ⟨c, hc⟩ := h
    exact ⟨c + u * u * (u * u), by
      have e : 2 * (t * t * (t * t)) + 16 * (u * u * (u * u)) = (2 * (t * t * (t * t)) - u * u * (u * u)) + 17 * (u * u * (u * u)) := by lib_int
      show _ = (17 : Int) * _
      rw [e, hc]; lib_int⟩
  have h0 := LibLocalTern.beq_of_eq (mod_zero (m := 17) (by decide) (idv_sub_cg hred hN))
  have hrow := allT_spec _ 17 (allT_spec _ 17 tab17_true x hx) y hy
  unfold row17 at hrow
  rw [h0] at hrow
  have hb : (Nat.beq (x % 17) 0 && Nat.beq (y % 17) 0) = true := hrow
  exact ⟨idv_trans_cg (m := 17) ⟨1, rfl⟩ gt (idv_of_mod (by decide) (LibMod.beq_true (and_l hb))),
    idv_trans_cg (m := 17) ⟨1, rfl⟩ gu (idv_of_mod (by decide) (LibMod.beq_true (and_r hb)))⟩
where
  idv_sub_cg {m : Nat} {F : Int} {N : Nat} (hc : Cg m F N) (hF : IDv (m : Int) F) : IDv (m : Int) (N : Int) := by
    obtain ⟨c1, hc1⟩ := hc; obtain ⟨c0, hc0⟩ := hF
    refine ⟨c0 - c1, ?_⟩
    generalize ((N : Nat) : Int) = M at hc1
    have e2 : M = F - (F - M) := by lib_int
    rw [e2, hc1, hc0]; lib_int

theorem dvd_pow4P {P : Nat} (hP : ∀ d, d ∣ P → d = 1 ∨ d = P) {x : Int} (h : IDv (P : Int) (x * x * (x * x))) :
    IDv (P : Int) x := by
  cases euclid_int hP h with
  | inl h1 => cases euclid_int hP h1 with
    | inl h2 => exact h2
    | inr h2 => exact h2
  | inr h1 => cases euclid_int hP h1 with
    | inl h2 => exact h2
    | inr h2 => exact h2

/-- **P ∤ w** for 2w² = u⁴ − P v⁴ with gcd(u, v) = 1, any prime P (symbolic, so lib_int sees P as an atom). -/
theorem w_notP {P : Nat} (hP : ∀ d, d ∣ P → d = 1 ∨ d = P) (hP2 : 2 ≤ P) {u v w s r : Int} (huv : s * u + r * v = 1)
    (e : 2 * (w * w) = u * u * (u * u) - (P : Int) * (v * v * (v * v))) : ¬ IDv (P : Int) w := fun ⟨w1, hw⟩ => by
  have hu4 : IDv (P : Int) (u * u * (u * u)) := ⟨v * v * (v * v) + 2 * (P : Int) * (w1 * w1), by
    have e2 : u * u * (u * u) = 2 * (w * w) + (P : Int) * (v * v * (v * v)) := by rw [e]; lib_int
    rw [e2, hw]; lib_int⟩
  obtain ⟨u1, hu⟩ := dvd_pow4P hP hu4
  have e5 : (P : Int) * (v * v * (v * v) - (P : Int) * ((P : Int) * (P : Int) * (u1 * u1 * (u1 * u1)) - 2 * (w1 * w1))) = 0 := by
    have e4 : (P : Int) * (v * v * (v * v)) = u * u * (u * u) - 2 * (w * w) := by rw [e]; lib_int
    have e6 : (P : Int) * (v * v * (v * v) - (P : Int) * ((P : Int) * (P : Int) * (u1 * u1 * (u1 * u1)) - 2 * (w1 * w1)))
        = (P : Int) * (v * v * (v * v)) - (P : Int) * ((P : Int) * ((P : Int) * (P : Int) * (u1 * u1 * (u1 * u1)) - 2 * (w1 * w1))) := by lib_int
    rw [e6, e4, hu, hw]; lib_int
  have e7 := int_cancel (Nat.lt_of_lt_of_le (by decide) hP2) e5
  have hv4 : IDv (P : Int) (v * v * (v * v)) := ⟨(P : Int) * (P : Int) * (u1 * u1 * (u1 * u1)) - 2 * (w1 * w1), by
    have e8 : v * v * (v * v) = (v * v * (v * v) - (P : Int) * ((P : Int) * (P : Int) * (u1 * u1 * (u1 * u1)) - 2 * (w1 * w1)))
      + (P : Int) * ((P : Int) * (P : Int) * (u1 * u1 * (u1 * u1)) - 2 * (w1 * w1)) := by lib_int
    rw [e8, e7]; lib_int⟩
  obtain ⟨v1, hv⟩ := dvd_pow4P hP hv4
  exact prim_contra hP2 (S := u) (R := v) (u := s) (v := r) huv ⟨u1, hu⟩ ⟨v1, hv⟩

/-- **17 ∤ w.** -/
theorem w_not17 {u v w s r : Int} (huv : s * u + r * v = 1) (e : 2 * (w * w) = u * u * (u * u) - 17 * (v * v * (v * v))) :
    ¬ IDv (17 : Int) w :=
  w_notP (P := 17) p17 (by decide) huv e

/-- **If w is a square mod P and 2 is not a fourth power mod P, contradiction** (P symbolic). -/
theorem finalP {P : Nat} (hP : ∀ d, d ∣ P → d = 1 ∨ d = P) (hP2 : 2 ≤ P)
    (hq4 : ∀ t u : Int, IDv (P : Int) (2 * (t * t * (t * t)) - u * u * (u * u)) → IDv (P : Int) t ∧ IDv (P : Int) u)
    {u v w s r q k : Int} (huv : s * u + r * v = 1)
    (e : 2 * (w * w) = u * u * (u * u) - (P : Int) * (v * v * (v * v))) (hsq : w = q * q + (P : Int) * k) : False := by
  have h : IDv (P : Int) (2 * (q * q * (q * q)) - u * u * (u * u)) :=
    ⟨-(v * v * (v * v)) - 2 * (2 * q * q * k + (P : Int) * k * k), by
      have e2 : 2 * (q * q * (q * q)) - u * u * (u * u) = 2 * (w * w) - u * u * (u * u) - 2 * (w * w - q * q * (q * q)) := by lib_int
      rw [e2, e, hsq]; lib_int⟩
  obtain ⟨⟨q1, hq⟩, _⟩ := hq4 q u h
  exact w_notP hP hP2 huv e ⟨(P : Int) * q1 * q1 + k, by rw [hsq, hq]; lib_int⟩

/-- **If w is a square mod 17, contradiction.** -/
theorem final17 {u v w s r q k : Int} (huv : s * u + r * v = 1)
    (e : 2 * (w * w) = u * u * (u * u) - 17 * (v * v * (v * v))) (hsq : w = q * q + 17 * k) : False :=
  finalP (P := 17) p17 (by decide) (fun _ _ h => quart17 h) huv e hsq

end LibLind17

#print axioms LibLind17.tab17_true
#print axioms LibLind17.quart17
#print axioms LibLind17.dvd_pow4P
#print axioms LibLind17.w_notP
#print axioms LibLind17.w_not17
#print axioms LibLind17.finalP
#print axioms LibLind17.final17

#print axioms LibLind17.p17
