/-
  hodge/HalfUnits.lean — T41 cycle 723 (goal G436): balance can be checked on the units t with 2t ≤ m only,
  every m.

  Lean 4 core plus hodge/UnitSym (unit_sym), hodge/UnitMul (gcd_dvd, one_of_dvd_one), hodge/APPair1 (dvd_gcd),
  hodge/TwistBal (all_fr_elim, all_fr_intro), hodge/GcdHand (sub_add'), hodge/ModHand (add_sub').
    dvd_of_add  x + g·i = g·j ⇒ g ∣ x
    gcd_sub     gcd t m = 1, t ≤ m ⇒ gcd (m − t) m = 1
    balH        the balance test restricted to units t with 2t ≤ m
    bal_half    balH m c ⇒ bal m c     (entries of c in (0, m))
-/
import hodge.UnitSym

namespace HalfUnits
open FTAChain Indecomp HalfGeneral BalAppend PairBal GcdHand ModHand TwistBal UnitSym UnitMul

theorem dvd_of_add (g : Nat) : ∀ (i j x : Nat), x + g * i = g * j → ∃ c, x = g * c
  | 0, j, x, h => ⟨j, h⟩
  | i + 1, 0, x, h => by
    have e : x + g * (i + 1) = (x + g * i) + g := by lib_nat
    rw [e] at h
    have h0 : (x + g * i) + g = 0 := h
    cases g with
    | zero =>
      have h1 : x + 0 * i = 0 := h0
      rw [Nat.zero_mul] at h1
      exact ⟨0, h1⟩
    | succ g => exact Nat.noConfusion h0
  | i + 1, j + 1, x, h => by
    have e : x + g * (i + 1) = (x + g * i) + g := by lib_nat
    have e2 : g * (j + 1) = g * j + g := rfl
    rw [e, e2, Nat.add_comm (x + g * i), Nat.add_comm (g * j)] at h
    exact dvd_of_add g i j x (add_cancel g _ _ h)

theorem gcd_sub (t m : Nat) (ht : Nat.gcd t m = 1) (hle : t ≤ m) : Nat.gcd (m - t) m = 1 := by
  have ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := gcd_dvd (m - t) m
  generalize Nat.gcd (m - t) m = g at hi hj ⊢
  have hs : t + (m - t) = m := by rw [Nat.add_comm]; exact sub_add' t m hle
  have ht' : ∃ c, t = g * c := by
    apply dvd_of_add g i j t
    rw [← hi, ← hj]; exact hs
  have ⟨c, hc⟩ := APPair1.dvd_gcd g t m ht' ⟨j, hj⟩
  rw [ht] at hc
  exact one_of_dvd_one g c hc

theorem sub_sub' (m t : Nat) (h : t ≤ m) : m - (m - t) = t := by
  have e : m = (m - t) + t := (sub_add' t m h).symm
  have e2 : m - (m - t) = ((m - t) + t) - (m - t) := by rw [← e]
  rw [e2, Nat.add_comm, add_sub']

def balH (m : Nat) (A : List Nat) : Bool :=
  ((List.range m).filter (fun t => Nat.beq (Nat.gcd t m) 1 && Nat.ble (t + t) m)).all
    (fun t => Nat.beq (tsum m t A + tsum m t A) (A.length * m))

theorem bal_half (m' : Nat) (c : List Nat) (hc : ∀ x, x ∈ c → 0 < x ∧ x < m' + 1)
    (hb : balH (m' + 1) c = true) : bal (m' + 1) c = true := by
  unfold bal FermatPrime.units
  apply all_fr_intro
  intro t htm hp
  have hg : Nat.gcd t (m' + 1) = 1 := Nat.eq_of_beq_eq_true hp
  cases hl : Nat.ble (t + t) (m' + 1) with
  | true =>
    exact all_fr_elim _ _ (m' + 1) hb t htm (by rw [hp, hl]; rfl)
  | false =>
    have nle : ¬ (t + t ≤ m' + 1) := fun q => by rw [Nat.ble_eq_true_of_le q] at hl; exact Bool.noConfusion hl
    have hle : t ≤ m' + 1 := Nat.le_of_lt htm
    have hs : (m' + 1 - t) + t = m' + 1 := sub_add' t (m' + 1) hle
    generalize ht' : m' + 1 - t = u at hs
    have hlt : u < t := by
      cases Nat.lt_or_ge u t with
      | inl q => exact q
      | inr q => exact absurd (by rw [← hs]; exact Nat.add_le_add_right q t) nle
    have huu : u + u ≤ m' + 1 := by rw [← hs]; exact Nat.add_le_add_left (Nat.le_of_lt hlt) u
    have hum : u < m' + 1 := Nat.lt_of_lt_of_le hlt hle
    have hgu : Nat.gcd u (m' + 1) = 1 := by rw [← ht']; exact gcd_sub t (m' + 1) hg hle
    have hbu := Nat.eq_of_beq_eq_true (all_fr_elim _ _ (m' + 1) hb u hum
      (by show (Nat.beq (Nat.gcd u (m' + 1)) 1 && Nat.ble (u + u) (m' + 1)) = true
          rw [hgu, Nat.ble_eq_true_of_le huu]; rfl))
    have hsym := (unit_sym m' u hgu hum c hc).1 hbu
    have hmu : m' + 1 - u = t := by rw [← ht']; exact sub_sub' (m' + 1) t hle
    rw [hmu] at hsym
    rw [hsym]; exact beq_self _

end HalfUnits

#print axioms HalfUnits.dvd_of_add
#print axioms HalfUnits.gcd_sub
#print axioms HalfUnits.sub_sub'
#print axioms HalfUnits.bal_half
