/-
  T330 piece 1635. found/Pnp1635 -- the readout checks as a decision (route (a)-2, PNP_MAP note 91
  progress 277, completeness step D3b): out_stepCoD and out_allCoD are out_stepCo and out_allCo
  (Pnp1596) whose reject branch also says why: for some simulated register r the pre-check coRd is
  false, or it is true and the readout check okOC is false.

  out_stepCoD, out_allCoD.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1596
import found.Pnp1594
import found.Pnp1362

namespace Found.Pnp1635

open Found.Pnp1596 (iruns_same co_same hi_out co_oic)

open Found.Pnp1596 (coRd OutAllCo)

open Found.Pnp774 (IIns binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp70 (bsel)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1339 (fldA below)
open Found.Pnp1304 (Ab Be)
open Found.Pnp1305 (Cnt nb_lt nb_gt)
open Found.Pnp1341 (sep below2)
open Found.Pnp1361 (okOC OutAtC out_runC)
open Found.Pnp1362 (oC OIC e_oC)
open Found.Pnp1588 (coB)
open Found.Pnp1594 (CoE le_ex)







/-- One readout with its pre-check keeps the invariant. -/
theorem out_stepCoD (xs : List (List Bool)) (q : List IIns) (o D k R B T Nn m w W p0 s : Nat)
    (psCF psF Q0 Q1 Cl : Nat -> List Bool) (jv : List Bool) (c x0 : Nat -> List Bool)
    (he : OutAllCo q o D k R B T Nn psCF psF Q0 Q1 Cl) (hR : 3 * T + 1 <= R) (hRB : R + 92 <= B)
    (s12 : x0 (R + 24 + 12) = onesL s) (s5 : x0 (R + 24 + 5) = onesL W) (s6 : x0 (R + 24 + 6) = jv)
    (hB0 : forall i, B <= i -> i < B + 26 -> x0 i = [])
    (r : Nat) (x : Nat -> List Bool) (hr : r < T) (hI : OIC xs k R T m w W p0 psCF psF jv c x0 r x) :
    Exists fun N => Exists fun y =>
      (IRuns xs q N (o + D * r) x (o + D * (r + 1)) y /\ OIC xs k R T m w W p0 psCF psF jv c x0 (r + 1) y /\
          coRd xs k s w W p0 Q0 Q1 Cl jv r = true) \/
        (IRuns xs q N (o + D * r) x Nn y /\ (coRd xs k s w W p0 Q0 Q1 Cl jv r = false \/ (coRd xs k s w W p0 Q0 Q1 Cl jv r = true /\ okOC xs k (oC p0 w r) w W (psCF r) (psF r) jv (c r) = false))) := by
  obtain ⟨e, hco, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, hout⟩ := he r hr
  obtain ⟨N1, y1, R1, S1⟩ := co_oic xs q (o + D * r) k R B T Nn e m w W p0 s psCF psF jv c x0 (Q0 r) (Q1 r) (Cl r)
    hco hR hRB s12 s5 s6 hB0 r x hI
  cases hv : coRd xs k s w W p0 Q0 Q1 Cl jv r with
  | false =>
    unfold coRd at hv
    rw [hv] at R1
    exact ⟨N1, y1, Or.inr ⟨R1, Or.inl rfl⟩⟩
  | true =>
    have hv' := hv
    unfold coRd at hv'
    rw [hv'] at R1
    have R1x : IRuns xs q N1 (o + D * r) x e x := iruns_same xs q N1 _ _ x y1 R1 (S1 hv')
    obtain ⟨I1, I2, I3, I4, I5, I6, I7, I8, I9, J1, J2, J3, J4, J5, I11⟩ := hI
    obtain ⟨x0r, x0c⟩ := I2 r (Nat.le_refl r) hr
    obtain ⟨N, y, _, RN, okN⟩ := out_runC xs q e k R r T a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
      (o + D * (r + 1)) Nn (psCF r) (psF r) hout hr hR w W m (x (R + 16)) jv (c r) x
      (I3 0 (Nat.zero_le _)) (I3 1 (Nat.le_of_ble_eq_true rfl)) (I3 2 (Nat.le_of_ble_eq_true rfl))
      (I3 3 (Nat.le_of_ble_eq_true rfl)) (I3 4 (Nat.le_of_ble_eq_true rfl)) (I3 5 (Nat.le_of_ble_eq_true rfl))
      (I3 6 (Nat.le_of_ble_eq_true rfl)) (I3 7 (Nat.le_of_ble_eq_true rfl)) (I3 8 (Nat.le_of_ble_eq_true rfl))
      (I3 9 (Nat.le_of_ble_eq_true rfl)) (I3 10 (Nat.le_of_ble_eq_true rfl)) (I3 11 (Nat.le_refl 11))
      I4 I5 I6 rfl I7 I8 J1 J2 J3 J4 J5 x0r x0c
    rw [I9] at RN okN
    cases hok : okOC xs k (oC p0 w r) w W (psCF r) (psF r) jv (c r) with
    | false =>
      rw [hok] at RN
      exact ⟨_, y, Or.inr ⟨iruns_seq xs q _ _ _ _ _ _ _ _ R1x RN, Or.inr ⟨rfl, rfl⟩⟩⟩
    | true =>
      rw [hok] at RN
      obtain ⟨y11, yr, ya, yb, yp, y13, y18, y14, y15, y17, w19, w20, w21, w22, w23, kN⟩ := okN hok
      have keep : forall a, a < R -> Nat.beq a r = false -> Nat.beq a (Ab T r) = false -> Nat.beq a (Be T r) = false ->
          y a = x a := fun a h h1 h2 h3 => kN a (fun j _ => below R a j h) h1 h2 h3
      refine ⟨_, y, Or.inl ⟨iruns_seq xs q _ _ _ _ _ _ _ _ R1x RN,
        ⟨?_, ?_, y11, y13, y14, y15, y17, y18, ?_, w19, w20, w21, w22, w23, ?_⟩, rfl⟩⟩
      · intro r' hr'
        cases Nat.lt_or_ge r' r with
        | inl hlt =>
          have hT : r' < T := Nat.lt_trans hlt hr
          obtain ⟨s1, s2, s3⟩ := sep T r r' hr hT (Or.inl hlt)
          obtain ⟨rR', aR', bR'⟩ := below2 T R r' hT hR
          obtain ⟨c0, c1, c2, c3⟩ := I1 r' hlt
          refine ⟨c0, by rw [keep r' rR' s1.1 s1.2.1 s1.2.2]; exact c1, ?_, ?_⟩
          · rw [keep _ aR' s2.1 s2.2.1 s2.2.2]; exact c2
          · rw [keep _ bR' s3.1 s3.2.1 s3.2.2]; exact c3
        | inr hge =>
          have he' : r' = r := Nat.le_antisymm (Nat.le_of_lt_succ hr') hge
          rw [he']
          exact ⟨hok, yr, ya, yb⟩
      · intro r' h1 h2
        have hlt : r < r' := h1
        obtain ⟨s1, s2, s3⟩ := sep T r r' hr h2 (Or.inr hlt)
        obtain ⟨rR', aR', bR'⟩ := below2 T R r' h2 hR
        obtain ⟨c1, c2⟩ := I2 r' (Nat.le_of_lt hlt) h2
        refine ⟨by rw [keep r' rR' s1.1 s1.2.1 s1.2.2]; exact c1, ?_⟩
        rw [keep _ aR' s2.1 s2.2.1 s2.2.2, keep _ bR' s3.1 s3.2.1 s3.2.2]; exact c2
      · rw [yp, e_oC]
      · intro i hi hT
        obtain ⟨t1, t2, t3⟩ := hT r hr
        rw [kN i hi t1 t2 t3]; exact I11 i hi hT

/-- The readouts of all registers, each after its pre-check. -/
theorem out_allCoD (xs : List (List Bool)) (q : List IIns) (o D k R B T Nn m w W p0 s : Nat)
    (psCF psF Q0 Q1 Cl : Nat -> List Bool) (jv : List Bool) (c x0 : Nat -> List Bool)
    (he : OutAllCo q o D k R B T Nn psCF psF Q0 Q1 Cl) (hR : 3 * T + 1 <= R) (hRB : R + 92 <= B)
    (s12 : x0 (R + 24 + 12) = onesL s) (s5 : x0 (R + 24 + 5) = onesL W) (s6 : x0 (R + 24 + 6) = jv)
    (hB0 : forall i, B <= i -> i < B + 26 -> x0 i = [])
    (x : Nat -> List Bool) (h0 : OIC xs k R T m w W p0 psCF psF jv c x0 0 x) :
    forall n, n <= T -> Exists fun N => Exists fun y =>
      (IRuns xs q N o x (o + D * n) y /\ OIC xs k R T m w W p0 psCF psF jv c x0 n y /\
          forall r, r < n -> coRd xs k s w W p0 Q0 Q1 Cl jv r = true) \/
        (IRuns xs q N o x Nn y /\ Exists fun r => r < n /\ (coRd xs k s w W p0 Q0 Q1 Cl jv r = false \/ (coRd xs k s w W p0 Q0 Q1 Cl jv r = true /\ okOC xs k (oC p0 w r) w W (psCF r) (psF r) jv (c r) = false)))
  | 0, _ => ⟨0, x, Or.inl ⟨⟨rfl, fun _ => rfl⟩, h0, fun _ h => absurd h (Nat.not_lt_zero _)⟩⟩
  | n + 1, hn => by
    obtain ⟨N1, y1, H⟩ := out_allCoD xs q o D k R B T Nn m w W p0 s psCF psF Q0 Q1 Cl jv c x0 he hR hRB s12 s5 s6 hB0
      x h0 n (Nat.le_of_succ_le hn)
    cases H with
    | inr h =>
      obtain ⟨hR1, r, hr, hb⟩ := h
      exact ⟨N1, y1, Or.inr ⟨hR1, r, Nat.le_succ_of_le hr, hb⟩⟩
    | inl h =>
      obtain ⟨R1, I1, C1⟩ := h
      obtain ⟨N2, y2, H2⟩ := out_stepCoD xs q o D k R B T Nn m w W p0 s psCF psF Q0 Q1 Cl jv c x0 he hR hRB
        s12 s5 s6 hB0 n y1 hn I1
      cases H2 with
      | inr h2 => exact ⟨_, y2, Or.inr ⟨iruns_seq xs q _ _ _ _ _ _ _ _ R1 h2.1, n, Nat.lt_succ_self n, h2.2⟩⟩
      | inl h2 =>
        obtain ⟨R2, I2, c2⟩ := h2
        refine ⟨_, y2, Or.inl ⟨iruns_seq xs q _ _ _ _ _ _ _ _ R1 R2, I2, fun r hr => ?_⟩⟩
        cases Nat.lt_or_ge r n with
        | inl u => exact C1 r u
        | inr u =>
          have e : r = n := Nat.le_antisymm (Nat.le_of_lt_succ hr) u
          rw [e]; exact c2

end Found.Pnp1635

#print axioms Found.Pnp1635.out_stepCoD
#print axioms Found.Pnp1635.out_allCoD
