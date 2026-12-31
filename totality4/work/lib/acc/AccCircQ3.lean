/-
  lib/acc/AccCircQ3.lean — T46 shared library, P vs NP cell 5' (round 1603, route F12 for prime powers): the size
  (node count wz of AccT9Size) of the formulas of AccCircQ. With G = 18 q³: one gate whose S input weights are
  nonzero gives wz at most G · B · (S + 1) when every input carrier has wz at most B (wz_gFQ); after the layers L
  every output carrier has wz at most B · (G · (wC L + 1))^(len L) (wzQ_trQ).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCircQ2
import lib.acc.AccT9Size
import lib.acc.AccCircAF3

namespace LibAccCircQ3
open Found.Pnp815 LibMod LibAccGateAF LibAccGateQ LibAccCircQ LibAccCircAF2
open LibAccDep2Sep (gsum)
open LibAccDepGen (Lay)
open LibAccW5Par (strip lastK okC nz wl)
open LibAccW5Split (wC)
open LibAccT9Size (wz wzL)

theorem wz_repc (f : AF) : ∀ n l, wzL (repc f n l) = n * wz f + wzL l
  | 0, l => by show wzL l = 0 * wz f + wzL l; rw [Nat.zero_mul, Nat.zero_add]
  | n + 1, l => by
    show wz f + wzL (repc f n l) = (n + 1) * wz f + wzL l
    rw [wz_repc f n l, Nat.succ_mul]
    generalize wz f = a
    generalize wzL l = c
    lib_nat

theorem md_le_nz (q : Nat) (hq : 0 < q) (j : Nat) : ∀ a, md q (j * a) ≤ q * nz a
  | 0 => by rw [Nat.mul_zero, md_of_lt hq hq]; exact Nat.zero_le _
  | a + 1 => by
    show md q (j * (a + 1)) ≤ q * 1
    rw [Nat.mul_one]; exact Nat.le_of_lt (md_lt hq _)

theorem wz_cq (q : Nat) (hq : 0 < q) (B : Nat) (e : Nat → Nat → AF) (t a : Nat) (he : ∀ j, wz (e j t) ≤ B) :
    ∀ c l, wzL (cq q e t a c l) ≤ c * (q * nz a * B) + wzL l
  | 0, l => by rw [Nat.zero_mul, Nat.zero_add]; exact Nat.le_refl _
  | c + 1, l => by
    show wzL (repc (e (c + 1) t) (md q ((c + 1) * a)) (cq q e t a c l)) ≤ _
    rw [wz_repc]
    have h1 := Nat.mul_le_mul (md_le_nz q hq (c + 1) a) (he (c + 1))
    have ih := wz_cq q hq B e t a he c l
    have e2 : (c + 1) * (q * nz a * B) + wzL l = q * nz a * B + (c * (q * nz a * B) + wzL l) := by
      generalize q * nz a * B = u; generalize wzL l = v; lib_nat
    rw [e2]
    exact Nat.add_le_add h1 ih

theorem wz_cntQ (q : Nat) (hq : 0 < q) (B : Nat) (e : Nat → Nat → AF) (w : Nat → Nat) : ∀ N,
    (∀ t, t < N → ∀ j, wz (e j t) ≤ B) → wzL (cntQ q e w N) ≤ q * (q * B) * gsum (fun t => nz (w t)) N
  | 0, _ => Nat.zero_le _
  | N + 1, hN => by
    show wzL (cq q e N (w N) (q - 1) (cntQ q e w N)) ≤ q * (q * B) * (gsum (fun t => nz (w t)) N + nz (w N))
    have h1 := wz_cq q hq B e N (w N) (hN N (Nat.lt_succ_self N)) (q - 1) (cntQ q e w N)
    have ih := wz_cntQ q hq B e w N (fun t ht => hN t (Nat.lt_succ_of_lt ht))
    have h2 : (q - 1) * (q * nz (w N) * B) ≤ q * (q * B) * nz (w N) := by
      have e3 : q * (q * B) * nz (w N) = q * (q * nz (w N) * B) := by
        generalize nz (w N) = u; lib_nat
      rw [e3]; exact Nat.mul_le_mul_right _ (Nat.sub_le q 1)
    have e4 : q * (q * B) * (gsum (fun t => nz (w t)) N + nz (w N)) =
        q * (q * B) * nz (w N) + q * (q * B) * gsum (fun t => nz (w t)) N := by
      generalize gsum (fun t => nz (w t)) N = s; generalize nz (w N) = u; lib_nat
    rw [e4]
    exact Nat.le_trans h1 (Nat.add_le_add h2 ih)

theorem wz_sTQ (q : Nat) (hq : 0 < q) (B : Nat) (e : Nat → Nat → AF) (w : Nat → Nat) (N r : Nat) (hr : r < q)
    (hN : ∀ t, t < N → ∀ j, wz (e j t) ≤ B) :
    wz (sTQ q e w N r) ≤ q * q + q * (q * B) * gsum (fun t => nz (w t)) N + 2 := by
  show wzL (repc ttF ((q - 1) * r) (cntQ q e w N)) + 1 + 1 ≤ _
  rw [wz_repc]
  show (q - 1) * r * 1 + wzL (cntQ q e w N) + 1 + 1 ≤ _
  rw [Nat.mul_one]
  have h1 : (q - 1) * r ≤ q * q := Nat.mul_le_mul (Nat.sub_le q 1) (Nat.le_of_lt hr)
  exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.add_le_add h1 (wz_cntQ q hq B e w N hN)))

theorem wz_nzL2 (B : Nat) (en : Nat → AF) (w : Nat → Nat) : ∀ N, (∀ t, t < N → wz (en t) ≤ B) →
    wzL (nzL2 en w N) ≤ B * gsum (fun t => nz (w t)) N
  | 0, _ => Nat.zero_le _
  | N + 1, hN => by
    have ih := wz_nzL2 B en w N (fun t ht => hN t (Nat.lt_succ_of_lt ht))
    show wzL (match Nat.beq (w N) 0 with | true => nzL2 en w N | false => .cons (en N) (nzL2 en w N)) ≤
      B * (gsum (fun t => nz (w t)) N + cond (Nat.beq (w N) 0) 0 1)
    cases Nat.beq (w N) 0 with
    | true => show wzL (nzL2 en w N) ≤ B * (gsum (fun t => nz (w t)) N + 0); exact ih
    | false =>
      show wz (en N) + wzL (nzL2 en w N) ≤ B * (gsum (fun t => nz (w t)) N + 1)
      rw [Nat.mul_succ, Nat.add_comm (wz (en N))]
      exact Nat.add_le_add ih (hN N (Nat.lt_succ_self N))

theorem wz_cB (b : Bool) : wz (cB b) = 1 := by cases b <;> rfl

theorem wz_osL (P : Nat → Bool) (g : Nat → Bool → Nat) (s : Nat → AF) (z : AF) (X Y : Nat) (hz : wz z ≤ Y) :
    ∀ R, (∀ r, r < R → wz (s r) ≤ X) → wzL (osL P g s z R) ≤ R * (2 * X + 2 * Y + 7)
  | 0, _ => Nat.zero_le _
  | R + 1, hs => by
    show (wzL (.cons (cB (P (g R true))) (.cons (s R) (.cons z .nil))) + 1) +
      ((wzL (.cons (cB (P (g R false))) (.cons (s R) (.cons (.neg z) .nil))) + 1) + wzL (osL P g s z R)) ≤ _
    show (wz (cB (P (g R true))) + (wz (s R) + (wz z + 0)) + 1) +
      ((wz (cB (P (g R false))) + (wz (s R) + (wz z + 1 + 0)) + 1) + wzL (osL P g s z R)) ≤ _
    rw [wz_cB, wz_cB]
    have ih := wz_osL P g s z X Y hz R (fun r hr => hs r (Nat.lt_succ_of_lt hr))
    have h1 := hs R (Nat.lt_succ_self R)
    generalize wz (s R) = a at h1 ⊢
    generalize wz z = b at hz ⊢
    generalize wzL (osL P g s z R) = c at ih ⊢
    have e : (R + 1) * (2 * X + 2 * Y + 7) = (2 * X + 2 * Y + 7) + R * (2 * X + 2 * Y + 7) := by lib_nat
    rw [e]
    have e2 : (1 + (a + (b + 0)) + 1) + ((1 + (a + (b + 1 + 0)) + 1) + c) = (2 * a + 2 * b + 5) + c := by lib_nat
    rw [e2]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 h1)
      (Nat.mul_le_mul_left 2 hz)) (by decide : 5 ≤ 7)) ih

theorem gate_ineq (q B S : Nat) (hq : 1 ≤ q) (hB : 1 ≤ B) :
    q * (2 * (q * q + q * (q * B) * S + 2) + 2 * (B * S + 2) + 7) + 1 ≤ 18 * q * q * q * B * (S + 1) := by
  have hqq : 1 ≤ q * q := Nat.mul_le_mul hq hq
  have hQ1 : 1 ≤ q * q * q := Nat.mul_le_mul hqq hq
  have hqQ : q ≤ q * q * q := Nat.le_trans (Nat.le_of_eq (Nat.one_mul q).symm) (Nat.mul_le_mul_right q hqq)
  have hQB : q * q * q ≤ q * q * q * B := Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hB)
  have e1 : q * (2 * (q * q + q * (q * B) * S + 2) + 2 * (B * S + 2) + 7) + 1 =
      (2 * (q * q * q) + 15 * q + 1) + (2 * (q * q * q * (B * S)) + 2 * (q * (B * S))) := by lib_nat
  have e2 : 18 * q * q * q * B * (S + 1) = 18 * (q * q * q * B) + 18 * (q * q * q * (B * S)) := by lib_nat
  rw [e1, e2]
  have hBS := Nat.mul_le_mul_right (B * S) hqQ
  generalize q * q * q * (B * S) = U at hBS ⊢
  generalize q * (B * S) = u at hBS ⊢
  generalize q * q * q * B = V at hQB ⊢
  generalize q * q * q = Q at hQ1 hqQ hQB ⊢
  refine Nat.add_le_add ?_ ?_
  · have h1 : 2 * Q ≤ 2 * V := Nat.mul_le_mul_left 2 hQB
    have h2 : 15 * q ≤ 15 * V := Nat.mul_le_mul_left 15 (Nat.le_trans hqQ hQB)
    have h3 : 1 ≤ V := Nat.le_trans hQ1 hQB
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add h1 h2) h3) (Nat.le_of_eq (by lib_nat : 2 * V + 15 * V + V = 18 * V))
  · have h1 : 2 * u ≤ 2 * U := Nat.mul_le_mul_left 2 hBS
    exact Nat.le_trans (Nat.add_le_add_left h1 _)
      (Nat.le_trans (Nat.le_of_eq (by lib_nat : 2 * U + 2 * U = 4 * U)) (Nat.mul_le_mul_right U (by decide : 4 ≤ 18)))

/-- **one gate.** -/
theorem wz_gFQ (q : Nat) (hq : 0 < q) (B : Nat) (hB : 1 ≤ B) (P : Nat → Bool) (g : Nat → Bool → Nat)
    (e : Nat → Nat → AF) (en : Nat → AF) (w : Nat → Nat) (N : Nat)
    (hN : ∀ t, t < N → (∀ j, wz (e j t) ≤ B) ∧ wz (en t) ≤ B) :
    wz (gFQ q P g e en w N) ≤ 18 * q * q * q * B * (gsum (fun t => nz (w t)) N + 1) := by
  have hz : wz (zT2 en w N) ≤ B * gsum (fun t => nz (w t)) N + 2 :=
    Nat.succ_le_succ (Nat.succ_le_succ (wz_nzL2 B en w N (fun t ht => (hN t ht).2)))
  have h := wz_osL P g (fun r => sTQ q e w N r) (zT2 en w N) _ _ hz q
    (fun r hr => wz_sTQ q hq B e w N r hr (fun t ht => (hN t ht).1))
  show wzL (osL P g (fun r => sTQ q e w N r) (zT2 en w N) q) + 1 ≤ _
  exact Nat.le_trans (Nat.succ_le_succ h) (gate_ineq q B _ hq hB)

/-- the carriers below K have node count at most B. -/
def SzQ (B K : Nat) (c : Car) : Prop := ∀ t, t < K → (∀ j, wz (c.1 j t) ≤ B) ∧ wz (c.2 t) ≤ B

theorem szQ_mono (B B' K : Nat) (c : Car) (hB : B ≤ B') (h : SzQ B K c) : SzQ B' K c := fun t ht =>
  ⟨fun j => Nat.le_trans ((h t ht).1 j) hB, Nat.le_trans (h t ht).2 hB⟩

theorem trLQ_wz (q : Nat) (hq : 0 < q) (R Kp K B : Nat) (w h : Nat → Nat → Nat) (c : Car) (hR : R ≤ Kp) (hB : 1 ≤ B)
    (hc : SzQ B Kp c) : SzQ (18 * q * q * q * B * (wl K (R, w, h) + 1)) K (trLQ q R w h c) := by
  intro i hi
  have hN : ∀ t, t < R → (∀ j, wz (c.1 j t) ≤ B) ∧ wz (c.2 t) ≤ B := fun t ht => hc t (Nat.lt_of_lt_of_le ht hR)
  have hS : gsum (fun t => nz (w i t)) R + 1 ≤ wl K (R, w, h) + 1 :=
    Nat.succ_le_succ (LibAccM2M3And.le_gsum (fun i => gsum (fun t => nz (w i t)) R) K i hi)
  have hm := Nat.mul_le_mul_left (18 * q * q * q * B) hS
  exact ⟨fun _ => Nat.le_trans (wz_gFQ q hq B hB _ _ _ _ (w i) R hN) hm,
    Nat.le_trans (wz_gFQ q hq B hB _ _ _ _ (w i) R hN) hm⟩

/-- **the node count of the formulas of a layered circuit of modulus q.** -/
theorem wzQ_trQ (q : Nat) (hq : 0 < q) : ∀ (L : List (Lay × Nat)) (Kp B : Nat) (c : Car), okC Kp L → 1 ≤ B →
    SzQ B Kp c → SzQ (B * (18 * q * q * q * (wC L + 1)) ^ lenC L) (lastK Kp L) (trQ q L c)
  | [], _, B, _, _, _, hc => by
    show SzQ (B * 1) _ _
    rw [Nat.mul_one]; exact hc
  | ((R, w, h), K) :: L, Kp, B, c, hok, hB, hc => by
    have hG : 1 ≤ 18 * q * q * q := Nat.le_trans (by decide : 1 ≤ 18 * 1 * 1 * 1)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 18 hq) hq) hq)
    have hB1 : 1 ≤ 18 * q * q * q * B * (wl K (R, w, h) + 1) :=
      Nat.le_trans (Nat.mul_le_mul hG hB) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
        (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le _))))
    have ih := wzQ_trQ q hq L K _ (trLQ q R w h c) hok.2.2 hB1 (trLQ_wz q hq R Kp K B w h c hok.2.1 hB hc)
    show SzQ (B * (18 * q * q * q * (wl K (R, w, h) + wC L + 1)) ^ (lenC L + 1)) (lastK K L) (trQ q L (trLQ q R w h c))
    apply szQ_mono _ _ _ _ _ ih
    generalize 18 * q * q * q = G at hG ⊢
    have hX : G * (wC L + 1) ≤ G * (wl K (R, w, h) + wC L + 1) :=
      Nat.mul_le_mul_left G (Nat.succ_le_succ (Nat.le_add_left _ _))
    have hY : G * (wl K (R, w, h) + 1) ≤ G * (wl K (R, w, h) + wC L + 1) :=
      Nat.mul_le_mul_left G (Nat.succ_le_succ (Nat.le_add_right _ _))
    have hp := LibAccSig3Poly.powL hX (lenC L)
    rw [Nat.pow_succ]
    generalize G * (wl K (R, w, h) + wC L + 1) = Y at hX hY hp ⊢
    generalize G * (wC L + 1) = X at hX hp ⊢
    generalize wl K (R, w, h) + 1 = u at hY ⊢
    have e : G * B * u = B * (G * u) := by lib_nat
    rw [e]
    have e2 : B * (Y ^ lenC L * Y) = B * Y * Y ^ lenC L := by
      generalize Y ^ lenC L = P; lib_nat
    rw [e2]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left B hY) hp

end LibAccCircQ3

#print axioms LibAccCircQ3.wz_repc
#print axioms LibAccCircQ3.md_le_nz
#print axioms LibAccCircQ3.wz_cq
#print axioms LibAccCircQ3.wz_cntQ
#print axioms LibAccCircQ3.wz_sTQ
#print axioms LibAccCircQ3.wz_nzL2
#print axioms LibAccCircQ3.wz_cB
#print axioms LibAccCircQ3.wz_osL
#print axioms LibAccCircQ3.gate_ineq
#print axioms LibAccCircQ3.wz_gFQ
#print axioms LibAccCircQ3.szQ_mono
#print axioms LibAccCircQ3.trLQ_wz
#print axioms LibAccCircQ3.wzQ_trQ
