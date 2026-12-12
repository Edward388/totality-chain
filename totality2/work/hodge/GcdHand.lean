/-
  hodge/GcdHand.lean — T41 cycle 254 (goal G10): the units of an even m are odd, for every m, axiom-free; with
  HalfGeneral this gives the m/2 split for every even m with no hypothesis.

  Lean 4 core plus hodge/HalfGeneral (isOdd, half_bal, rest_bal), hodge/ModHand (mod_lt', add_mod', add_sub'),
  bsd/TorsionImage (parity, odd_ne_even), lib/Semi (lib_nat). Core's Nat.gcd is WellFounded.Nat.fix.go with fuel;
  its unfolding lemmas (Nat.gcd.eq_def, Nat.gcd_rec, Nat.dvd_gcd) depend on Quot.sound, but the definition itself
  matches GH/GF below by rfl, and the fuel recursion can be followed by hand.
    gcd_go        Nat.gcd m n = go GH GF (eager (m + 1)) ⟨m, n⟩          (rfl after delta)
    div_mod       n = n % m + m·q for some q                               (fuel induction, ModHand)
    even_mod      2 ∣ n, 2 ∣ m ⇒ 2 ∣ n % m
    two_dvd_gcd   2 ∣ m, 2 ∣ n ⇒ 2 ∣ gcd m n                               (fuel induction on go)
    units_odd     every unit of an even m is odd
    half_bal_even, rest_bal_even   HalfGeneral without the hypothesis (units m).all isOdd
-/
import hodge.HalfGeneral
import bsd.TorsionImage

namespace GcdHand
open ModHand HalfGeneral TorsionImage Indecomp

def GH : (_ : Nat) ×' Nat → Nat := fun x => PSigma.casesOn x fun m _ => m

def GF : (x : (_ : Nat) ×' Nat) → ((y : (_ : Nat) ×' Nat) → InvImage (fun x1 x2 => x1 < x2) GH y x → Nat) → Nat :=
  fun x a => PSigma.casesOn (motive := fun x =>
      ((y : (_ : Nat) ×' Nat) → InvImage (fun x1 x2 => x1 < x2) GH y x → Nat) → Nat)
    x (fun m n a => if h : m = 0 then n else a ⟨n % m, m⟩ (Nat.mod_lt n (Nat.pos_of_ne_zero h))) a

theorem eager_gt (m : Nat) : m < WellFounded.Nat.eager (m + 1) := by
  unfold WellFounded.Nat.eager
  split <;> exact Nat.lt_succ_self m

theorem gcd_go (m n : Nat) : Nat.gcd m n = WellFounded.Nat.fix.go GH GF (WellFounded.Nat.eager (m + 1)) ⟨m, n⟩ (eager_gt m) := by
  delta Nat.gcd Nat.gcd._unary WellFounded.Nat.fix
  rfl

theorem sub_add' : ∀ m n : Nat, m ≤ n → n - m + m = n
  | 0, n, _ => rfl
  | m + 1, 0, h => absurd h (Nat.not_succ_le_zero m)
  | m + 1, n + 1, h => by
    rw [Nat.succ_sub_succ, show n - m + (m + 1) = (n - m + m) + 1 from rfl, sub_add' m n (Nat.le_of_succ_le_succ h)]

theorem div_mod (m : Nat) (hm : 0 < m) : ∀ F n, n < F → ∃ q, n = n % m + m * q
  | 0, n, h => absurd h (Nat.not_lt_zero n)
  | F + 1, n, h => by
    by_cases hnm : n < m
    · exact ⟨0, by rw [mod_lt' n m hnm, Nat.mul_zero, Nat.add_zero]⟩
    · have hle : m ≤ n := Nat.le_of_not_lt hnm
      have e : n - m + m = n := sub_add' m n hle
      have hlt : n - m < F := by
        have this : n - m + 1 ≤ n := by
          have a := Nat.add_le_add_left hm (n - m)
          rw [e] at a; exact a
        exact Nat.lt_of_lt_of_le (Nat.lt_of_succ_le this) (Nat.le_of_lt_succ h)
      have ⟨q, hq⟩ := div_mod m hm F (n - m) hlt
      refine ⟨q + 1, ?_⟩
      have hmod : n % m = (n - m) % m := by rw [← add_mod' (n - m) m hm, e]
      rw [hmod]
      calc n = (n - m) + m := e.symm
        _ = ((n - m) % m + m * q) + m := by rw [← hq]
        _ = (n - m) % m + m * (q + 1) := by rw [Nat.mul_succ, Nat.add_assoc]

theorem even_mod (n m : Nat) (hm : 0 < m) (hn : ∃ a, n = 2 * a) (hm2 : ∃ b, m = 2 * b) : ∃ c, n % m = 2 * c := by
  have ⟨q, hq⟩ := div_mod m hm (n + 1) n (Nat.lt_succ_self n)
  have ⟨a, ha⟩ := hn
  have ⟨b, hb⟩ := hm2
  have ⟨c, hc⟩ := parity (n % m)
  cases hc with
  | inl e => exact ⟨c, e⟩
  | inr e =>
    rw [e, hb, ha, show 2 * c + 1 + 2 * b * q = 2 * (c + b * q) + 1 by lib_nat] at hq
    exact absurd hq.symm (odd_ne_even _ _)

theorem two_dvd_go : ∀ (f : Nat) (x : (_ : Nat) ×' Nat) (hf : GH x < f),
    (∃ a, x.1 = 2 * a) → (∃ b, x.2 = 2 * b) → ∃ c, WellFounded.Nat.fix.go GH GF f x hf = 2 * c
  | 0, _, hf, _, _ => absurd hf (Nat.not_lt_zero _)
  | f + 1, ⟨m, n⟩, hf, hm, hn => by
    show ∃ c, (if h : m = 0 then n else WellFounded.Nat.fix.go GH GF f ⟨n % m, m⟩ _) = 2 * c
    by_cases h0 : m = 0
    · rw [dite_eq_left h0]; exact hn
    · rw [dite_eq_right h0]
      exact two_dvd_go f ⟨n % m, m⟩ _ (even_mod n m (Nat.pos_of_ne_zero h0) hn hm) hm

theorem two_dvd_gcd (m n : Nat) (hm : ∃ a, m = 2 * a) (hn : ∃ b, n = 2 * b) : ∃ c, Nat.gcd m n = 2 * c := by
  rw [gcd_go]; exact two_dvd_go _ ⟨m, n⟩ _ hm hn

theorem isOdd_odd : ∀ c, isOdd (2 * c + 1) = true
  | 0 => rfl
  | c + 1 => by rw [show 2 * (c + 1) + 1 = (2 * c + 1) + 2 by lib_nat]; exact isOdd_odd c

theorem unit_isOdd (h t : Nat) (hg : Nat.gcd t (h + h) = 1) : isOdd t = true := by
  have ⟨c, hc⟩ := parity t
  cases hc with
  | inr e => rw [e]; exact isOdd_odd c
  | inl e =>
    have ⟨d, hd⟩ := two_dvd_gcd t (h + h) ⟨c, e⟩ ⟨h, by lib_nat⟩
    rw [hg] at hd
    exact absurd (show 2 * 0 + 1 = 2 * d by rw [← hd]) (odd_ne_even 0 d)

theorem filter_all {α : Type} (q p : α → Bool) (hqp : ∀ x, q x = true → p x = true) :
    ∀ l : List α, (l.filter q).all p = true
  | [] => rfl
  | x :: l => by
    cases hq : q x with
    | false =>
      have e : (x :: l).filter q = l.filter q := by
        show (match q x with | true => x :: l.filter q | false => l.filter q) = _; rw [hq]
      rw [e]; exact filter_all q p hqp l
    | true =>
      have e : (x :: l).filter q = x :: l.filter q := by
        show (match q x with | true => x :: l.filter q | false => l.filter q) = _; rw [hq]
      rw [e]
      show (p x && (l.filter q).all p) = true
      rw [hqp x hq, filter_all q p hqp l]; rfl

/-- **The units of an even m are odd.** -/
theorem units_odd (h : Nat) : (FermatPrime.units (h + h)).all isOdd = true :=
  filter_all _ _ (fun t hg => unit_isOdd h t (Nat.eq_of_beq_eq_true hg)) _

theorem half_bal_even (h : Nat) (hh : 0 < h) : bal (h + h) [h] = true := half_bal h hh (units_odd h)

theorem rest_bal_even (h : Nat) (hh : 0 < h) (rest : List Nat) (hb : bal (h + h) (h :: rest) = true) :
    bal (h + h) rest = true := rest_bal h hh (units_odd h) rest hb

end GcdHand

#print axioms GcdHand.eager_gt
#print axioms GcdHand.gcd_go
#print axioms GcdHand.sub_add'
#print axioms GcdHand.div_mod
#print axioms GcdHand.even_mod
#print axioms GcdHand.two_dvd_go
#print axioms GcdHand.two_dvd_gcd
#print axioms GcdHand.isOdd_odd
#print axioms GcdHand.unit_isOdd
#print axioms GcdHand.filter_all
#print axioms GcdHand.units_odd
#print axioms GcdHand.half_bal_even
#print axioms GcdHand.rest_bal_even
