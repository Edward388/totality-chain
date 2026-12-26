/-
  bsd/MinDescent.lean — BSD goal T39F-E4 (existence of a minimal model): every Weierstrass curve E over Z with
  disc E /= 0 is isomorphic over Z to a minimal model,
      forall E, disc E /= 0 -> exists E', Minimal E' /\ IsoZ E' E                       (min_model)
  by descent on |disc E|: the finite search anyN over q < |disc E| for lowB E (q + 2) (bsd/LowDec) either finds a
  lowering at p = q + 2, which gives an integral model E1 with p^12 disc E1 = disc E (bsd/LowerModel.lower_model,
  bsd/DiscIso.disc_iso with the proved shift identity bsd/D4ShiftPf.d4_shift), so |disc E1| < |disc E|, and the
  changes of variables compose (bsd/IsoTrans.iso_trans); or finds none, and then no prime lowers E: a prime p with a
  lowering has p <= |disc E| (p^12 divides disc E), so p - 2 is in the searched range (bsd/LowerOne.minimal_of).
    absH_mul2, dabsH_pos, au_eq, dge_self, dtwo_dest, big_lt, big_ge, dmul0, done_ne, iso_refl, dstep, descent, min_model
  Lean 4 core plus the modules above. Proofs by hand.
-/
import bsd.IsoTrans
import bsd.LowDec
import bsd.LowerModel
import bsd.D4ShiftPf

namespace MinDescent
open LibInt Open.BSDF LowDec

/-- |x y| = |x| |y|. -/
theorem absH_mul2 : ∀ x y : Int, absH (x * y) = absH x * absH y
  | Int.ofNat _, Int.ofNat _ => rfl
  | Int.ofNat m, Int.negSucc n => absH_neg (m * Nat.succ n)
  | Int.negSucc m, Int.ofNat n => absH_neg (Nat.succ m * n)
  | Int.negSucc _, Int.negSucc _ => rfl

theorem dabsH_pos : ∀ x : Int, x ≠ 0 → 1 ≤ absH x
  | Int.ofNat 0, hx => absurd rfl hx
  | Int.ofNat (n + 1), _ => Nat.succ_le_succ (Nat.zero_le n)
  | Int.negSucc n, _ => Nat.succ_le_succ (Nat.zero_le n)

theorem au_eq (p : Nat) : absH (ipow (Int.ofNat p) 1) = p := by
  show absH (1 * Int.ofNat p) = p
  rw [absH_mul2]
  exact Nat.one_mul p

theorem dge_self (x y : Nat) (hy : 1 ≤ y) : x ≤ x * y := by
  cases y with
  | zero => exact absurd hy (Nat.not_succ_le_zero 0)
  | succ k => exact Nat.le_add_left x (x * k)

theorem dtwo_dest : ∀ a : Nat, 2 ≤ a → ∃ c, a = c + 2
  | 0, h => absurd h (Nat.not_succ_le_zero 1)
  | 1, h => absurd h (Nat.not_succ_le_self 1)
  | c + 2, _ => ⟨c, rfl⟩

theorem done_le_two {p : Nat} (hp : 2 ≤ p) : 1 ≤ p := Nat.le_trans (Nat.le_succ 1) hp

/-- p <= p^12. -/
theorem big_ge (p : Nat) (hp : 2 ≤ p) : p ≤ p * p * p * p * p * p * (p * p * p * p * p * p) := by
  have h1 := done_le_two hp
  have s1 : p ≤ p * p * p * p * p * p :=
    Nat.le_trans (dge_self p p h1) (Nat.le_trans (dge_self _ p h1) (Nat.le_trans (dge_self _ p h1)
      (Nat.le_trans (dge_self _ p h1) (dge_self _ p h1))))
  exact Nat.le_trans s1 (dge_self _ _ (Nat.le_trans h1 s1))

/-- b < b Y when Y >= 2 and b >= 1. -/
theorem big_lt (b Y : Nat) (hb : 1 ≤ b) (hY : 2 ≤ Y) : b < b * Y := by
  obtain ⟨c, hc⟩ := dtwo_dest Y hY
  rw [hc]
  show b + 1 ≤ b * c + b + b
  exact Nat.le_trans (Nat.add_le_add_left hb b) (Nat.add_le_add_right (Nat.le_add_left b (b * c)) b)

theorem dmul0 (X : Int) : X * 0 = 0 := by lib_int

theorem done_ne : (1 : Int) ≠ 0 := fun h => Nat.noConfusion (Int.ofNat.inj h)

/-- **The identity change of variables.** -/
theorem iso_refl (E : WCurve) : IsoZ E E :=
  ⟨1, 0, 0, 0, done_ne, by lib_int, by lib_int, by lib_int, by lib_int, by lib_int⟩

/-- **One descent step.** -/
theorem dstep (E : WCurve) (p : Nat) (hp : 2 ≤ p) (hl : LowerAt E p 1) (hd : disc E ≠ 0) :
    ∃ E1 : WCurve, IsoZ E1 E ∧ absH (disc E1) < absH (disc E) ∧ disc E1 ≠ 0 ∧ p ≤ absH (disc E) := by
  obtain ⟨E1, r, s, t, hu, h1, h2, h3, h4, h6⟩ := LowerModel.lower_model E p 1 hp hl
  have hD := DiscIso.disc_iso D4ShiftPf.d4_shift E1 E _ r s t h1 h2 h3 h4 h6
  have hd1 : disc E1 ≠ 0 := fun h0 => by
    rw [h0, dmul0] at hD
    exact hd hD.symm
  have ec : ipow (Int.ofNat p) 1 * ipow (Int.ofNat p) 1 * ipow (Int.ofNat p) 1 * ipow (Int.ofNat p) 1 * ipow (Int.ofNat p) 1 * ipow (Int.ofNat p) 1 * (ipow (Int.ofNat p) 1 * ipow (Int.ofNat p) 1 * ipow (Int.ofNat p) 1 * ipow (Int.ofNat p) 1 * ipow (Int.ofNat p) 1 * ipow (Int.ofNat p) 1) * disc E1 = disc E1 * (ipow (Int.ofNat p) 1 * ipow (Int.ofNat p) 1 * ipow (Int.ofNat p) 1 * ipow (Int.ofNat p) 1 * ipow (Int.ofNat p) 1 * ipow (Int.ofNat p) 1 * (ipow (Int.ofNat p) 1 * ipow (Int.ofNat p) 1 * ipow (Int.ofNat p) 1 * ipow (Int.ofNat p) 1 * ipow (Int.ofNat p) 1 * ipow (Int.ofNat p) 1)) := by
    generalize ipow (Int.ofNat p) 1 = u
    lib_int
  have eA : absH (disc E) = absH (disc E1) * (p * p * p * p * p * p * (p * p * p * p * p * p)) := by
    rw [← hD, ec]
    repeat rw [absH_mul2]
    rw [au_eq]
  have hb := dabsH_pos _ hd1
  have hY := big_ge p hp
  refine ⟨E1, ⟨_, r, s, t, hu, h1, h2, h3, h4, h6⟩, ?_, hd1, ?_⟩
  · rw [eA]
    exact big_lt _ _ hb (Nat.le_trans hp hY)
  · rw [eA, Nat.mul_comm (absH (disc E1))]
    exact Nat.le_trans hY (dge_self _ _ hb)

/-- **Descent on |disc E|.** -/
theorem descent : ∀ (n : Nat) (E : WCurve), absH (disc E) < n → disc E ≠ 0 → ∃ E' : WCurve, Minimal E' ∧ IsoZ E' E
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, E, h, hd => by
    cases hb : anyN (absH (disc E)) (fun q => lowB E (q + 2)) with
    | true =>
      obtain ⟨q, _, hl⟩ := anyN_ex _ _ hb
      obtain ⟨E1, hiso, hlt, hd1, _⟩ :=
        dstep E (q + 2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le q))) (lowB_sound E (q + 2) hl) hd
      obtain ⟨E2, hm, h21⟩ := descent n E1 (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ h)) hd1
      exact ⟨E2, hm, IsoTrans.iso_trans E2 E1 E h21 hiso⟩
    | false =>
      refine ⟨E, LowerOne.minimal_of E (fun p hp hl => ?_), iso_refl E⟩
      obtain ⟨c, hc⟩ := dtwo_dest p hp.1
      rw [hc] at hl
      obtain ⟨_, _, _, _, hle⟩ := dstep E (c + 2) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le c))) hl hd
      have hin : c < absH (disc E) := Nat.lt_of_lt_of_le (Nat.lt_succ_self c) (Nat.le_trans (Nat.le_succ _) hle)
      have ht := anyN_intro _ (fun q => lowB E (q + 2)) c hin (lowB_complete E (c + 2) (Nat.zero_lt_succ _) hl)
      exact Bool.noConfusion (hb.symm.trans ht)

/-- **Every curve with nonzero discriminant has a minimal model.** -/
theorem min_model (E : WCurve) (hd : disc E ≠ 0) : ∃ E' : WCurve, Minimal E' ∧ IsoZ E' E :=
  descent (absH (disc E) + 1) E (Nat.lt_succ_self _) hd

end MinDescent

#print axioms MinDescent.absH_mul2
#print axioms MinDescent.dabsH_pos
#print axioms MinDescent.au_eq
#print axioms MinDescent.dge_self
#print axioms MinDescent.dtwo_dest
#print axioms MinDescent.done_le_two
#print axioms MinDescent.big_ge
#print axioms MinDescent.big_lt
#print axioms MinDescent.dmul0
#print axioms MinDescent.done_ne
#print axioms MinDescent.iso_refl
#print axioms MinDescent.dstep
#print axioms MinDescent.descent
#print axioms MinDescent.min_model
