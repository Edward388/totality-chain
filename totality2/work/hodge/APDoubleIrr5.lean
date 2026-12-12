/-
  hodge/APDoubleIrr5.lean — T41 cycle 288 (goal G31): the d = 5 member of APDouble, a = 1,
  [1, 1+2p, 1+4p, 1+6p, 1+8p, 5+5p, 10p−10] in m = 10p, is irreducible for every p ≥ 9 (both parities).

  The t = 1 test of APPairIrrGen leaves some splittings; a second unit t₂ separates them: t₂ = 1 + 5p (p even),
  t₂ = 2 + 5p (p odd). With p = 10 + 2r resp. 9 + 2r every entry, every residue ⟨t₂·e⟩_m and every quotient is
  linear in r; a row (e, res, Q) is checked by coefficient comparison of t₂·e = res + Q·m (rowOK, rfl), and every
  splitting fails the Hodge condition at t = 1 or at t = t₂ (chk2, rfl over the 128 splittings).

  Lean 4 core plus hodge/APPairIrrGen (lin_bal_false, chk, small, splitsG, …), hodge/TwistBal (all_fr_elim),
  hodge/UnitMul (gcd_dvd, one_of_dvd_one), hodge/APPair1 (dvd_sub_form), lib/NatNorm.
-/
import hodge.APPairIrrGen
import hodge.TwistIndec

namespace APDoubleIrr5
open ModHand HalfGeneral Indecomp GcdHand APPair APPairIrrGen TwistBal UnitMul

abbrev Row := (Nat × Nat) × (Nat × Nat) × (Nat × Nat)

def rowOK (t0 t1 m0 m1 : Nat) (w : Row) : Bool :=
  Nat.beq (t0 * w.1.1) (w.2.1.1 + w.2.2.1 * m0) &&
  Nat.beq (t0 * w.1.2 + t1 * w.1.1) (w.2.1.2 + w.2.2.1 * m1 + w.2.2.2 * m0) &&
  Nat.beq (t1 * w.1.2) (w.2.2.2 * m1) && small m0 m1 w.2.1

theorem and4 {a b c d : Bool} (h : (a && b && c && d) = true) : a = true ∧ b = true ∧ c = true ∧ d = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> first | exact ⟨rfl, rfl, rfl, rfl⟩ | exact Bool.noConfusion h

theorem row_res (t0 t1 m0 m1 r : Nat) (w : Row) (h : rowOK t0 t1 m0 m1 w = true) :
    ((t0 + t1 * r) * ev r w.1) % (m0 + m1 * r) = ev r w.2.1 := by
  have ⟨h1, h2, h3, h4⟩ := and4 h
  have e1 := Nat.eq_of_beq_eq_true h1
  have e2 := Nat.eq_of_beq_eq_true h2
  have e3 := Nat.eq_of_beq_eq_true h3
  have hs : w.2.1.1 < m0 ∧ w.2.1.2 ≤ m1 := by
    have h4' : (Nat.blt w.2.1.1 m0 && Nat.ble w.2.1.2 m1) = true := h4
    cases b1 : Nat.blt w.2.1.1 m0 <;> cases b2 : Nat.ble w.2.1.2 m1 <;> rw [b1, b2] at h4'
    · exact Bool.noConfusion h4'
    · exact Bool.noConfusion h4'
    · exact Bool.noConfusion h4'
    · exact ⟨Nat.le_of_ble_eq_true b1, Nat.le_of_ble_eq_true b2⟩
  apply mod_rep _ _ _ (w.2.2.1 + w.2.2.2 * r) (lt_lin _ _ _ _ r hs.1 hs.2)
  show (t0 + t1 * r) * (w.1.1 + w.1.2 * r) = w.2.1.1 + w.2.1.2 * r + (w.2.2.1 + w.2.2.2 * r) * (m0 + m1 * r)
  rw [((show ((t0) + (t1)*(r))*((w.1.1) + (w.1.2)*(r)) = (t0)*(w.1.1) + ((t0)*(w.1.2) + (t1)*(w.1.1))*(r) + (t1)*(w.1.2)*(r)*(r) from NatNorm.sound [t0, t1, w.1.1, w.1.2, r] (.mul (.add (.var 0) (.mul (.var 1) (.var 4))) (.add (.var 2) (.mul (.var 3) (.var 4)))) (.add (.add (.mul (.var 0) (.var 2)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))) (.mul (.mul (.mul (.var 1) (.var 3)) (.var 4)) (.var 4))) rfl)), e1, e2, e3]
  exact ((show (w.2.1.1) + (w.2.2.1)*(m0) + ((w.2.1.2) + (w.2.2.1)*(m1) + (w.2.2.2)*(m0))*(r) + (w.2.2.2)*(m1)*(r)*(r) = (w.2.1.1) + (w.2.1.2)*(r) + ((w.2.2.1) + (w.2.2.2)*(r))*((m0) + (m1)*(r)) from NatNorm.sound [w.2.1.1, w.2.1.2, w.2.2.1, w.2.2.2, m0, m1, r] (.add (.add (.add (.var 0) (.mul (.var 2) (.var 4))) (.mul (.add (.add (.var 1) (.mul (.var 2) (.var 5))) (.mul (.var 3) (.var 4))) (.var 6))) (.mul (.mul (.mul (.var 3) (.var 5)) (.var 6)) (.var 6))) (.add (.add (.var 0) (.mul (.var 1) (.var 6))) (.mul (.add (.var 2) (.mul (.var 3) (.var 6))) (.add (.var 4) (.mul (.var 5) (.var 6))))) rfl))

def evE (r : Nat) (w : Row) : Nat := ev r w.1
def evR (r : Nat) (w : Row) : Nat := ev r w.2.1

theorem tsum_rows (t0 t1 m0 m1 r : Nat) : ∀ S : List Row, S.all (rowOK t0 t1 m0 m1) = true →
    tsum (m0 + m1 * r) (t0 + t1 * r) (S.map (evE r)) = sumL (S.map (evR r))
  | [], _ => rfl
  | w :: S, h => by
    have h' : (rowOK t0 t1 m0 m1 w && S.all (rowOK t0 t1 m0 m1)) = true := h
    cases a : rowOK t0 t1 m0 m1 w with
    | false => rw [a] at h'; exact Bool.noConfusion h'
    | true =>
      rw [a] at h'
      show ((t0 + t1 * r) * ev r w.1) % (m0 + m1 * r) + tsum _ _ (S.map (evE r)) = ev r w.2.1 + sumL (S.map (evR r))
      rw [row_res t0 t1 m0 m1 r w a, tsum_rows t0 t1 m0 m1 r S h']

theorem map_map' {α β γ : Type} (f : α → β) (g : β → γ) : ∀ l : List α, (l.map f).map g = l.map (fun x => g (f x))
  | [] => rfl
  | x :: l => by show g (f x) :: (l.map f).map g = g (f x) :: l.map _; rw [map_map' f g l]

/-- the linear contradiction: 2·Σ(α + βr) = |S|(m₀ + m₁r) is impossible when chk holds -/
theorem lin_contra (m0 m1 r : Nat) (S : List (Nat × Nat)) (hc : chk m0 m1 S = true)
    (e : sumL (S.map (ev r)) + sumL (S.map (ev r)) = S.length * (m0 + m1 * r)) : False := by
  rw [sumL_map] at e
  have e2 : 2 * sA S + 2 * sB S * r = S.length * m0 + S.length * m1 * r := by
    rw [((show 2*(sA S) + 2*(sB S)*(r) = (sA S) + (sB S)*(r) + ((sA S) + (sB S)*(r)) from NatNorm.sound [sA S, sB S, r] (.add (.mul (.lit 2) (.var 0)) (.mul (.mul (.lit 2) (.var 1)) (.var 2))) (.add (.add (.var 0) (.mul (.var 1) (.var 2))) (.add (.var 0) (.mul (.var 1) (.var 2)))) rfl)), e]
    exact ((show (S.length)*((m0) + (m1)*(r)) = (S.length)*(m0) + (S.length)*(m1)*(r) from NatNorm.sound [S.length, m0, m1, r] (.mul (.var 0) (.add (.var 1) (.mul (.var 2) (.var 3)))) (.add (.mul (.var 0) (.var 1)) (.mul (.mul (.var 0) (.var 2)) (.var 3))) rfl))
  have hc' : ((Nat.blt (2 * sA S) (S.length * m0) && Nat.ble (2 * sB S) (S.length * m1)) ||
      (Nat.blt (S.length * m0) (2 * sA S) && Nat.ble (S.length * m1) (2 * sB S))) = true := hc
  cases c1 : Nat.blt (2 * sA S) (S.length * m0) <;> cases c2 : Nat.ble (2 * sB S) (S.length * m1) <;>
    cases c3 : Nat.blt (S.length * m0) (2 * sA S) <;> cases c4 : Nat.ble (S.length * m1) (2 * sB S) <;>
    rw [c1, c2, c3, c4] at hc' <;> first
      | exact Bool.noConfusion hc'
      | exact absurd (e2 ▸ lt_lin _ _ _ _ r (Nat.le_of_ble_eq_true c1) (Nat.le_of_ble_eq_true c2)) (Nat.lt_irrefl _)
      | exact absurd (e2 ▸ lt_lin _ _ _ _ r (Nat.le_of_ble_eq_true c3) (Nat.le_of_ble_eq_true c4)) (Nat.lt_irrefl _)

theorem len_map {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).length = l.length := length_map' f

/-- bal fails when the residues under the unit t₂ fail the linear test -/
theorem bal_false_t2 (n t0 t1 m0 m1 r : Nat) (hm : m0 + m1 * r = n + 2)
    (hu : Nat.gcd (t0 + t1 * r) (n + 2) = 1) (hlt : t0 + t1 * r < n + 2) (S : List Row)
    (hrows : S.all (rowOK t0 t1 m0 m1) = true) (hc : chk m0 m1 (S.map (fun w => w.2.1)) = true) :
    bal (n + 2) (S.map (evE r)) = false := by
  cases hb : bal (n + 2) (S.map (evE r)) with
  | false => rfl
  | true =>
    unfold bal FermatPrime.units at hb
    have h := all_fr_elim _ _ (n + 2) hb (t0 + t1 * r) hlt (by rw [hu]; rfl)
    have e := Nat.eq_of_beq_eq_true h
    rw [← hm, tsum_rows t0 t1 m0 m1 r S hrows, len_map] at e
    exact (lin_contra m0 m1 r (S.map (fun w => w.2.1)) hc (by rw [map_map', len_map]; exact e)).elim

def chk2 (m0 m1 : Nat) (p : List Row × List Row) : Bool :=
  p.1.isEmpty || p.2.isEmpty || chk m0 m1 (p.1.map (fun w => w.1)) || chk m0 m1 (p.2.map (fun w => w.1)) ||
    chk m0 m1 (p.1.map (fun w => w.2.1)) || chk m0 m1 (p.2.map (fun w => w.2.1))

def okRow (t0 t1 m0 m1 : Nat) (w : Row) : Bool := rowOK t0 t1 m0 m1 w && small m0 m1 w.1

theorem okRow_parts (t0 t1 m0 m1 : Nat) : ∀ S : List Row, S.all (okRow t0 t1 m0 m1) = true →
    S.all (rowOK t0 t1 m0 m1) = true ∧ (S.map (fun w => w.1)).all (small m0 m1) = true
  | [], _ => ⟨rfl, rfl⟩
  | w :: S, h => by
    have h' : ((rowOK t0 t1 m0 m1 w && small m0 m1 w.1) && S.all (okRow t0 t1 m0 m1)) = true := h
    cases c : S.all (okRow t0 t1 m0 m1) with
    | false =>
      rw [c] at h'
      cases a : rowOK t0 t1 m0 m1 w <;> cases b : small m0 m1 w.1 <;> rw [a, b] at h' <;> exact Bool.noConfusion h'
    | true =>
      have ⟨i1, i2⟩ := okRow_parts t0 t1 m0 m1 S c
      rw [c] at h'
      cases a : rowOK t0 t1 m0 m1 w <;> cases b : small m0 m1 w.1 <;> rw [a, b] at h'
      · exact Bool.noConfusion h'
      · exact Bool.noConfusion h'
      · exact Bool.noConfusion h'
      · exact ⟨by show (rowOK t0 t1 m0 m1 w && S.all _) = true; rw [a, i1]; rfl,
               by show (small m0 m1 w.1 && (S.map _).all _) = true; rw [b, i2]; rfl⟩

/-- **Reflection with two units.** -/
theorem indec_two (n t0 t1 m0 m1 r : Nat) (hm : m0 + m1 * r = n + 2)
    (hu : Nat.gcd (t0 + t1 * r) (n + 2) = 1) (hlt : t0 + t1 * r < n + 2) (co : List Row)
    (hok : co.all (okRow t0 t1 m0 m1) = true) (hsp : (splitsG co).all (chk2 m0 m1) = true) :
    indec (n + 2) (co.map (evE r)) = true := by
  unfold indec
  rw [splits_eq, splits_map]
  have hb := all_and _ _ _ (TwistIndec.splits_all _ co hok) hsp
  rw [Reach49.all_map]
  apply all_imp _ _ _ _ hb
  intro p hp
  have hp' : ((p.1.all (okRow t0 t1 m0 m1) && p.2.all (okRow t0 t1 m0 m1)) && chk2 m0 m1 p) = true := hp
  cases s1 : p.1.all (okRow t0 t1 m0 m1) <;> cases s2 : p.2.all (okRow t0 t1 m0 m1) <;> rw [s1, s2] at hp'
  · exact Bool.noConfusion hp'
  · exact Bool.noConfusion hp'
  · exact Bool.noConfusion hp'
  · have ⟨r1, q1⟩ := okRow_parts _ _ _ _ p.1 s1
    have ⟨r2, q2⟩ := okRow_parts _ _ _ _ p.2 s2
    have em : ∀ l : List Row, (l.map (evE r)).isEmpty = l.isEmpty := fun l => by cases l <;> rfl
    have f1 : ∀ S : List Row, (S.map (fun w => w.1)).all (small m0 m1) = true →
        chk m0 m1 (S.map (fun w => w.1)) = true → bal (n + 2) (S.map (evE r)) = false := by
      intro S hs hc
      have := lin_bal_false n m0 m1 r hm _ hs hc
      rw [map_map'] at this; exact this
    have f2 : ∀ S : List Row, S.all (rowOK t0 t1 m0 m1) = true →
        chk m0 m1 (S.map (fun w => w.2.1)) = true → bal (n + 2) (S.map (evE r)) = false :=
      fun S hs hc => bal_false_t2 n t0 t1 m0 m1 r hm hu hlt S hs hc
    show ((p.1.map (evE r)).isEmpty || (p.2.map (evE r)).isEmpty ||
      !(bal (n + 2) (p.1.map (evE r)) && bal (n + 2) (p.2.map (evE r)))) = true
    rw [em, em]
    have hc : (p.1.isEmpty || p.2.isEmpty || chk m0 m1 (p.1.map (fun w => w.1)) || chk m0 m1 (p.2.map (fun w => w.1)) ||
      chk m0 m1 (p.1.map (fun w => w.2.1)) || chk m0 m1 (p.2.map (fun w => w.2.1))) = true := hp'
    cases e1 : p.1.isEmpty <;> cases e2 : p.2.isEmpty <;> rw [e1, e2] at hc <;> try rfl
    cases k1 : chk m0 m1 (p.1.map (fun w => w.1))
    · cases k2 : chk m0 m1 (p.2.map (fun w => w.1))
      · cases k3 : chk m0 m1 (p.1.map (fun w => w.2.1))
        · cases k4 : chk m0 m1 (p.2.map (fun w => w.2.1))
          · rw [k1, k2, k3, k4] at hc; exact Bool.noConfusion hc
          · rw [f2 p.2 r2 k4]; cases bal (n + 2) (p.1.map (evE r)) <;> rfl
        · rw [f2 p.1 r1 k3]; rfl
      · rw [f1 p.2 q2 k2]; cases bal (n + 2) (p.1.map (evE r)) <;> rfl
    · rw [f1 p.1 q1 k1]; rfl

def coE : List Row := [((1,0), (51,10), (0,0)), ((21,4), (71,14), (10,2)), ((41,8), (91,18), (20,4)), ((61,12), (11,2), (31,6)), ((81,16), (31,6), (41,8)), ((55,10), (5,0), (28,5)), ((90,20), (90,20), (45,10))]
def coO : List Row := [((1,0), (47,10), (0,0)), ((19,4), (83,18), (9,2)), ((37,8), (29,6), (19,4)), ((55,12), (65,14), (28,6)), ((73,16), (11,2), (38,8)), ((50,10), (10,0), (26,5)), ((80,20), (70,20), (41,10))]

set_option maxRecDepth 20000 in
theorem coE_ok : coE.all (okRow 51 10 100 20) = true ∧ (splitsG coE).all (chk2 100 20) = true := ⟨rfl, rfl⟩
set_option maxRecDepth 20000 in
theorem coO_ok : coO.all (okRow 47 10 90 20) = true ∧ (splitsG coO).all (chk2 90 20) = true := ⟨rfl, rfl⟩

/-- d ∣ 2·t − m with 2·t = m + c ⇒ d ∣ c -/
theorem unit_of_rel (t m c g : Nat) (hrel : t + t = m + c) (ht : ∃ i, t = g * i) (hm : ∃ j, m = g * j) :
    ∃ k, c = g * k := by
  have ⟨i, hi⟩ := ht
  have ⟨j, hj⟩ := hm
  apply APPair1.dvd_sub_form g c j (i + i)
  rw [((show (g)*((i) + (i)) = (g)*(i) + (g)*(i) from NatNorm.sound [g, i] (.mul (.var 0) (.add (.var 1) (.var 1))) (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) rfl)), ← hi, hrel, hj, Nat.add_comm]

theorem odd_not_even (x y : Nat) : 2 * x + 1 ≠ 2 * y := TorsionImage.odd_ne_even x y

/-- gcd(51 + 10r, 100 + 20r) = 1 -/
theorem unitE (r : Nat) : Nat.gcd (51 + 10 * r) (98 + 20 * r + 2) = 1 := by
  have ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := gcd_dvd (51 + 10 * r) (98 + 20 * r + 2)
  generalize Nat.gcd (51 + 10 * r) (98 + 20 * r + 2) = g at hi hj ⊢
  have ⟨k, hk⟩ := unit_of_rel _ _ 2 g (by exact ((show 51 + 10*(r) + (51 + 10*(r)) = 98 + 20*(r) + 2 + 2 from NatNorm.sound [r] (.add (.add (.lit 51) (.mul (.lit 10) (.var 0))) (.add (.lit 51) (.mul (.lit 10) (.var 0)))) (.add (.add (.add (.lit 98) (.mul (.lit 20) (.var 0))) (.lit 2)) (.lit 2)) rfl))) ⟨i, hi⟩ ⟨j, hj⟩
  -- g ∣ 2, g ∣ odd ⇒ g = 1
  cases g with
  | zero => rw [Nat.zero_mul] at hk; exact Nat.noConfusion hk
  | succ g =>
    cases g with
    | zero => rfl
    | succ g =>
      cases g with
      | zero =>
        exact absurd (show 2 * (25 + 5 * r) + 1 = 2 * i by rw [← hi]; exact ((show 2*(25 + 5*(r)) + 1 = 51 + 10*(r) from NatNorm.sound [r] (.add (.mul (.lit 2) (.add (.lit 25) (.mul (.lit 5) (.var 0)))) (.lit 1)) (.add (.lit 51) (.mul (.lit 10) (.var 0))) rfl))) (odd_not_even _ _)
      | succ g =>
        cases k with
        | zero => rw [Nat.mul_zero] at hk; exact Nat.noConfusion hk
        | succ k =>
          have : 2 = g + 3 + (g + 3) * k := by rw [hk]; exact ((show ((g) + 1 + 1 + 1)*((k) + 1) = (g) + 3 + ((g) + 3)*(k) from NatNorm.sound [g, k] (.mul (.add (.add (.add (.var 0) (.lit 1)) (.lit 1)) (.lit 1)) (.add (.var 1) (.lit 1))) (.add (.add (.var 0) (.lit 3)) (.mul (.add (.var 0) (.lit 3)) (.var 1))) rfl))
          exact absurd (this ▸ Nat.le_add_right (g + 3) _) (by exact fun h => Nat.lt_irrefl 2 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_left 3 g)) h))

/-- gcd(47 + 10r, 90 + 20r) = 1 -/
theorem unitO (r : Nat) : Nat.gcd (47 + 10 * r) (88 + 20 * r + 2) = 1 := by
  have ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := gcd_dvd (47 + 10 * r) (88 + 20 * r + 2)
  generalize Nat.gcd (47 + 10 * r) (88 + 20 * r + 2) = g at hi hj ⊢
  have ⟨k, hk⟩ := unit_of_rel _ _ 4 g (by exact ((show 47 + 10*(r) + (47 + 10*(r)) = 88 + 20*(r) + 2 + 4 from NatNorm.sound [r] (.add (.add (.lit 47) (.mul (.lit 10) (.var 0))) (.add (.lit 47) (.mul (.lit 10) (.var 0)))) (.add (.add (.add (.lit 88) (.mul (.lit 20) (.var 0))) (.lit 2)) (.lit 4)) rfl))) ⟨i, hi⟩ ⟨j, hj⟩
  have hodd : ∀ i', 47 + 10 * r ≠ 2 * i' := fun i' h =>
    odd_not_even (23 + 5 * r) i' (by rw [← h]; exact ((show 2*(23 + 5*(r)) + 1 = 47 + 10*(r) from NatNorm.sound [r] (.add (.mul (.lit 2) (.add (.lit 23) (.mul (.lit 5) (.var 0)))) (.lit 1)) (.add (.lit 47) (.mul (.lit 10) (.var 0))) rfl)))
  cases g with
  | zero => rw [Nat.zero_mul] at hk; exact Nat.noConfusion hk
  | succ g =>
    cases g with
    | zero => rfl
    | succ g =>
      cases g with
      | zero => exact absurd hi (hodd i)
      | succ g =>
        cases g with
        | zero =>
          -- g = 3: 3 k = 4 impossible
          cases k with
          | zero => exact Nat.noConfusion hk
          | succ k => cases k with
            | zero => exact Nat.noConfusion (Nat.succ.inj (Nat.succ.inj (Nat.succ.inj hk)))
            | succ k =>
              have : 4 = 6 + 3 * k := by rw [hk]; exact ((show (0 + 1 + 1 + 1)*((k) + 1 + 1) = 6 + 3*(k) from NatNorm.sound [k] (.mul (.add (.add (.add (.lit 0) (.lit 1)) (.lit 1)) (.lit 1)) (.add (.add (.var 0) (.lit 1)) (.lit 1))) (.add (.lit 6) (.mul (.lit 3) (.var 0))) rfl))
              exact absurd (this ▸ Nat.le_add_right 6 _) (fun h => Nat.lt_irrefl 4 (Nat.lt_of_lt_of_le (Nat.le_add_left 5 0 |> Nat.lt_of_lt_of_le (Nat.lt_succ_self 4)) (Nat.le_trans (Nat.le_add_left 5 1) h)))
        | succ g =>
          cases g with
          | zero => exact absurd (show 47 + 10 * r = 2 * (2 * i) by rw [hi]; exact ((show (0 + 1 + 1 + 1 + 1)*(i) = 2*(2*(i)) from NatNorm.sound [i] (.mul (.add (.add (.add (.add (.lit 0) (.lit 1)) (.lit 1)) (.lit 1)) (.lit 1)) (.var 0)) (.mul (.lit 2) (.mul (.lit 2) (.var 0))) rfl))) (hodd _)
          | succ g =>
            cases k with
            | zero => rw [Nat.mul_zero] at hk; exact Nat.noConfusion hk
            | succ k =>
              have : 4 = g + 5 + (g + 5) * k := by rw [hk]; exact ((show ((g) + 1 + 1 + 1 + 1 + 1)*((k) + 1) = (g) + 5 + ((g) + 5)*(k) from NatNorm.sound [g, k] (.mul (.add (.add (.add (.add (.add (.var 0) (.lit 1)) (.lit 1)) (.lit 1)) (.lit 1)) (.lit 1)) (.add (.var 1) (.lit 1))) (.add (.add (.var 0) (.lit 5)) (.mul (.add (.var 0) (.lit 5)) (.var 1))) rfl))
              exact absurd (this ▸ Nat.le_add_right (g + 5) _) (fun h => Nat.lt_irrefl 4 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self 4) (Nat.le_add_left 5 g)) h))

/-- **p = 10 + 2r (even): irreducible.** -/
theorem d5_even (r : Nat) : indec (98 + 20 * r + 2) (coE.map (evE r)) = true :=
  indec_two (98 + 20 * r) 51 10 100 20 r ((show 100 + 20*(r) = 98 + 20*(r) + 2 from NatNorm.sound [r] (.add (.lit 100) (.mul (.lit 20) (.var 0))) (.add (.add (.lit 98) (.mul (.lit 20) (.var 0))) (.lit 2)) rfl)) (unitE r)
    (by rw [((show 98 + 20*(r) + 2 = 51 + 10*(r) + (49 + 10*(r)) from NatNorm.sound [r] (.add (.add (.lit 98) (.mul (.lit 20) (.var 0))) (.lit 2)) (.add (.add (.lit 51) (.mul (.lit 10) (.var 0))) (.add (.lit 49) (.mul (.lit 10) (.var 0)))) rfl))]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos 48) (Nat.le_add_right 49 _)))
    coE coE_ok.1 coE_ok.2

/-- **p = 9 + 2r (odd): irreducible.** -/
theorem d5_odd (r : Nat) : indec (88 + 20 * r + 2) (coO.map (evE r)) = true :=
  indec_two (88 + 20 * r) 47 10 90 20 r ((show 90 + 20*(r) = 88 + 20*(r) + 2 from NatNorm.sound [r] (.add (.lit 90) (.mul (.lit 20) (.var 0))) (.add (.add (.lit 88) (.mul (.lit 20) (.var 0))) (.lit 2)) rfl)) (unitO r)
    (by rw [((show 88 + 20*(r) + 2 = 47 + 10*(r) + (43 + 10*(r)) from NatNorm.sound [r] (.add (.add (.lit 88) (.mul (.lit 20) (.var 0))) (.lit 2)) (.add (.add (.lit 47) (.mul (.lit 10) (.var 0))) (.add (.lit 43) (.mul (.lit 10) (.var 0)))) rfl))]; exact Nat.lt_add_of_pos_right (Nat.lt_of_lt_of_le (Nat.succ_pos 42) (Nat.le_add_right 43 _)))
    coO coO_ok.1 coO_ok.2

end APDoubleIrr5

#print axioms APDoubleIrr5.row_res
#print axioms APDoubleIrr5.bal_false_t2
#print axioms APDoubleIrr5.indec_two
#print axioms APDoubleIrr5.coE_ok
#print axioms APDoubleIrr5.coO_ok
#print axioms APDoubleIrr5.unitE
#print axioms APDoubleIrr5.unitO
#print axioms APDoubleIrr5.d5_even
#print axioms APDoubleIrr5.d5_odd
