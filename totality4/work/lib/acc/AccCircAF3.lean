/-
  lib/acc/AccCircAF3.lean — T46 shared library, P vs NP cell 5' (round 1597, route F12 step 4): the size of the
  formulas of AccCircAF2. If the input carriers have size at most B (1 ≤ B) below Kp, then after the layers L every
  output carrier has size at most B · (67 · (wC L + 1))^(len L) (sz_tr2): one gate with S nonzero input weights
  gives size at most 67 · B · (S + 1) (sz_gF2), and S is at most the layer's wire count.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccCircAF2
import lib.acc.AccM2M3And
import lib.acc.AccSig3Poly

namespace LibAccCircAF3
open Found.Pnp815 LibMod LibAccPnpBridge LibAccGateAF LibAccCircAF LibAccCircAF2
open LibAccDep2Sep (gsum)
open LibAccDepGen (Lay)
open LibAccW5Par (strip lastK okC nz wl)
open LibAccW5Split (wC)

theorem sz_repc (f : AF) : ∀ k l, szL (repc f k l) = k * szA f + szL l
  | 0, l => by show szL l = 0 * szA f + szL l; rw [Nat.zero_mul, Nat.zero_add]
  | k + 1, l => by
    show szA f + szL (repc f k l) = (k + 1) * szA f + szL l
    rw [sz_repc f k l, Nat.succ_mul]
    generalize szA f = a
    generalize szL l = c
    lib_nat

theorem md3_le2 (a : Nat) : md 3 a ≤ 2 := Nat.le_of_lt_succ (md_lt (Nat.zero_lt_succ 2) a)

theorem two_md (a : Nat) : md 3 a + md 3 (2 * a) ≤ 4 * nz a := by
  match a with
  | 0 => exact Nat.le_refl 0
  | a + 1 =>
    show md 3 (a + 1) + md 3 (2 * (a + 1)) ≤ 4 * 1
    exact Nat.le_trans (Nat.add_le_add (md3_le2 _) (md3_le2 _)) (Nat.le_of_eq rfl)

theorem sz_cntL (B : Nat) (e1 e2 : Nat → AF) (w : Nat → Nat) : ∀ N,
    (∀ t, t < N → szA (e1 t) ≤ B ∧ szA (e2 t) ≤ B) →
    szL (cntL e1 e2 w N) ≤ 4 * B * gsum (fun t => nz (w t)) N
  | 0, _ => Nat.zero_le _
  | N + 1, hN => by
    show szL (repc (e1 N) (md 3 (w N)) (repc (e2 N) (md 3 (2 * w N)) (cntL e1 e2 w N))) ≤
      4 * B * (gsum (fun t => nz (w t)) N + nz (w N))
    rw [sz_repc, sz_repc]
    have ih := sz_cntL B e1 e2 w N (fun t ht => hN t (Nat.lt_succ_of_lt ht))
    have h1 := Nat.mul_le_mul_left (md 3 (w N)) (hN N (Nat.lt_succ_self N)).1
    have h2 := Nat.mul_le_mul_left (md 3 (2 * w N)) (hN N (Nat.lt_succ_self N)).2
    have h3 : md 3 (w N) * B + md 3 (2 * w N) * B ≤ 4 * nz (w N) * B := by
      have e0 : md 3 (w N) * B + md 3 (2 * w N) * B = (md 3 (w N) + md 3 (2 * w N)) * B := by
        generalize md 3 (w N) = p
        generalize md 3 (2 * w N) = q
        lib_nat
      rw [e0]; exact Nat.mul_le_mul_right B (two_md (w N))
    have e : 4 * B * (gsum (fun t => nz (w t)) N + nz (w N)) =
        4 * B * gsum (fun t => nz (w t)) N + 4 * nz (w N) * B := by
      generalize gsum (fun t => nz (w t)) N = s
      generalize nz (w N) = q
      lib_nat
    rw [e]
    generalize szL (cntL e1 e2 w N) = c at ih ⊢
    generalize md 3 (w N) * szA (e1 N) = a at h1 ⊢
    generalize md 3 (2 * w N) * szA (e2 N) = b at h2 ⊢
    exact Nat.le_trans (Nat.le_of_eq (Nat.add_assoc a b c).symm)
      (Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.add_le_add h1 h2) h3) ih)
        (Nat.le_of_eq (Nat.add_comm _ _)))

theorem sz_sT (B : Nat) (e1 e2 : Nat → AF) (w : Nat → Nat) (N r : Nat) (hr : r ≤ 2)
    (hN : ∀ t, t < N → szA (e1 t) ≤ B ∧ szA (e2 t) ≤ B) :
    szA (sT e1 e2 w N r) ≤ 4 * B * gsum (fun t => nz (w t)) N + 6 := by
  show szL (repc ttF (2 * r) (cntL e1 e2 w N)) + 1 + 1 ≤ _
  rw [sz_repc]
  show 2 * r * 1 + szL (cntL e1 e2 w N) + 1 + 1 ≤ _
  have h := sz_cntL B e1 e2 w N hN
  have h2r : 2 * r * 1 ≤ 4 := by rw [Nat.mul_one]; exact Nat.mul_le_mul_left 2 hr
  generalize szL (cntL e1 e2 w N) = c at h ⊢
  generalize 4 * B * gsum (fun t => nz (w t)) N = s at h ⊢
  generalize 2 * r * 1 = q at h2r ⊢
  have e : s + 6 = (4 + s) + 1 + 1 := by lib_nat
  rw [e]
  exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.add_le_add h2r h))

theorem sz_nzL2 (B : Nat) (en : Nat → AF) (w : Nat → Nat) : ∀ N, (∀ t, t < N → szA (en t) ≤ B) →
    szL (nzL2 en w N) ≤ B * gsum (fun t => nz (w t)) N
  | 0, _ => Nat.zero_le _
  | N + 1, hN => by
    have ih := sz_nzL2 B en w N (fun t ht => hN t (Nat.lt_succ_of_lt ht))
    show szL (match Nat.beq (w N) 0 with | true => nzL2 en w N | false => .cons (en N) (nzL2 en w N)) ≤
      B * (gsum (fun t => nz (w t)) N + cond (Nat.beq (w N) 0) 0 1)
    cases Nat.beq (w N) 0 with
    | true => show szL (nzL2 en w N) ≤ B * (gsum (fun t => nz (w t)) N + 0); exact ih
    | false =>
      show szA (en N) + szL (nzL2 en w N) ≤ B * (gsum (fun t => nz (w t)) N + 1)
      rw [Nat.mul_succ, Nat.add_comm (szA (en N))]
      exact Nat.add_le_add ih (hN N (Nat.lt_succ_self N))

theorem sz_cB (b : Bool) : szA (cB b) = 1 := by cases b <;> rfl

/-- **one gate.** -/
theorem sz_gF2 (B : Nat) (hB : 1 ≤ B) (P : Nat → Bool) (g : Nat → Bool → Nat) (e1 e2 en : Nat → AF) (w : Nat → Nat)
    (N : Nat) (hN : ∀ t, t < N → szA (e1 t) ≤ B ∧ szA (e2 t) ≤ B ∧ szA (en t) ≤ B) :
    szA (gF2 P g e1 e2 en w N) ≤ 67 * B * (gsum (fun t => nz (w t)) N + 1) := by
  have h12 : ∀ t, t < N → szA (e1 t) ≤ B ∧ szA (e2 t) ≤ B := fun t ht => ⟨(hN t ht).1, (hN t ht).2.1⟩
  have hs0 := sz_sT B e1 e2 w N 0 (Nat.zero_le 2) h12
  have hs1 := sz_sT B e1 e2 w N 1 (Nat.le_succ 1) h12
  have hs2 := sz_sT B e1 e2 w N 2 (Nat.le_refl 2) h12
  have hz := sz_nzL2 B en w N (fun t ht => (hN t ht).2.2)
  show szL (.cons (cs (P (g 0 true)) (sT e1 e2 w N 0) (zT2 en w N)) (.cons (cs (P (g 0 false)) (sT e1 e2 w N 0)
    (.neg (zT2 en w N))) (.cons (cs (P (g 1 true)) (sT e1 e2 w N 1) (zT2 en w N)) (.cons (cs (P (g 1 false))
    (sT e1 e2 w N 1) (.neg (zT2 en w N))) (.cons (cs (P (g 2 true)) (sT e1 e2 w N 2) (zT2 en w N))
    (.cons (cs (P (g 2 false)) (sT e1 e2 w N 2) (.neg (zT2 en w N))) .nil)))))) + 1 ≤ _
  show (szA (cB (P (g 0 true))) + (szA (sT e1 e2 w N 0) + (szL (nzL2 en w N) + 1 + 1 + 0)) + 1) +
    ((szA (cB (P (g 0 false))) + (szA (sT e1 e2 w N 0) + (szL (nzL2 en w N) + 1 + 1 + 1 + 0)) + 1) +
    ((szA (cB (P (g 1 true))) + (szA (sT e1 e2 w N 1) + (szL (nzL2 en w N) + 1 + 1 + 0)) + 1) +
    ((szA (cB (P (g 1 false))) + (szA (sT e1 e2 w N 1) + (szL (nzL2 en w N) + 1 + 1 + 1 + 0)) + 1) +
    ((szA (cB (P (g 2 true))) + (szA (sT e1 e2 w N 2) + (szL (nzL2 en w N) + 1 + 1 + 0)) + 1) +
    ((szA (cB (P (g 2 false))) + (szA (sT e1 e2 w N 2) + (szL (nzL2 en w N) + 1 + 1 + 1 + 0)) + 1) + 0))))) + 1 ≤ _
  rw [sz_cB, sz_cB, sz_cB, sz_cB, sz_cB, sz_cB]
  generalize gsum (fun t => nz (w t)) N = S at hs0 hs1 hs2 hz ⊢
  generalize szA (sT e1 e2 w N 0) = a at hs0 ⊢
  generalize szA (sT e1 e2 w N 1) = b at hs1 ⊢
  generalize szA (sT e1 e2 w N 2) = c at hs2 ⊢
  generalize szL (nzL2 en w N) = z at hz ⊢
  have e1' : (1 + (a + (z + 1 + 1 + 0)) + 1) + ((1 + (a + (z + 1 + 1 + 1 + 0)) + 1) +
      ((1 + (b + (z + 1 + 1 + 0)) + 1) + ((1 + (b + (z + 1 + 1 + 1 + 0)) + 1) +
      ((1 + (c + (z + 1 + 1 + 0)) + 1) + ((1 + (c + (z + 1 + 1 + 1 + 0)) + 1) + 0))))) + 1 =
      2 * a + 2 * b + 2 * c + 6 * z + 28 := by lib_nat
  rw [e1']
  have hA : 2 * a + 2 * b + 2 * c ≤ 6 * (4 * B * S + 6) :=
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hs0) (Nat.mul_le_mul_left 2 hs1))
      (Nat.mul_le_mul_left 2 hs2)) (Nat.le_of_eq (by lib_nat))
  have hZ : 6 * z ≤ 6 * (B * S) := Nat.mul_le_mul_left 6 hz
  have hBS : 67 ≤ 67 * B := Nat.le_trans (Nat.le_of_eq (Nat.mul_one 67).symm) (Nat.mul_le_mul_left 67 hB)
  have e2' : 67 * B * (S + 1) = 67 * (B * S) + 67 * B := by lib_nat
  rw [e2']
  have e3' : 6 * (4 * B * S + 6) = 24 * (B * S) + 36 := by lib_nat
  rw [e3'] at hA
  generalize B * S = q at hA hZ ⊢
  have e4' : 24 * q + 36 + 6 * (q) + 28 = 30 * q + 64 := by lib_nat
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hA hZ) 28)
    (Nat.le_trans (Nat.le_of_eq e4') (Nat.add_le_add (Nat.mul_le_mul_right q (by decide : 30 ≤ 67))
      (Nat.le_trans (by decide : 64 ≤ 67) hBS)))

/-- the three carriers below K have size at most B. -/
def SzT (B K : Nat) (c : Tri) : Prop :=
  ∀ t, t < K → szA (c.1 t) ≤ B ∧ szA (c.2.1 t) ≤ B ∧ szA (c.2.2 t) ≤ B

theorem szT_mono (B B' K : Nat) (c : Tri) (hB : B ≤ B') (h : SzT B K c) : SzT B' K c := fun t ht =>
  ⟨Nat.le_trans (h t ht).1 hB, Nat.le_trans (h t ht).2.1 hB, Nat.le_trans (h t ht).2.2 hB⟩

theorem trL2_sz (R Kp K B : Nat) (w h : Nat → Nat → Nat) (c : Tri) (hR : R ≤ Kp) (hB : 1 ≤ B) (hc : SzT B Kp c) :
    SzT (67 * B * (wl K (R, w, h) + 1)) K (trL2 R w h c) := by
  intro i hi
  have hN : ∀ t, t < R → szA (c.1 t) ≤ B ∧ szA (c.2.1 t) ≤ B ∧ szA (c.2.2 t) ≤ B :=
    fun t ht => hc t (Nat.lt_of_lt_of_le ht hR)
  have hS : gsum (fun t => nz (w i t)) R + 1 ≤ wl K (R, w, h) + 1 :=
    Nat.succ_le_succ (LibAccM2M3And.le_gsum (fun i => gsum (fun t => nz (w i t)) R) K i hi)
  have hm := Nat.mul_le_mul_left (67 * B) hS
  exact ⟨Nat.le_trans (sz_gF2 B hB _ _ _ _ _ (w i) R hN) hm, Nat.le_trans (sz_gF2 B hB _ _ _ _ _ (w i) R hN) hm,
    Nat.le_trans (sz_gF2 B hB _ _ _ _ _ (w i) R hN) hm⟩

/-- **the size of the formulas of a layered circuit.** -/
theorem sz_tr2 : ∀ (L : List (Lay × Nat)) (Kp B : Nat) (c : Tri), okC Kp L → 1 ≤ B → SzT B Kp c →
    SzT (B * (67 * (wC L + 1)) ^ lenC L) (lastK Kp L) (tr2 L c)
  | [], _, B, _, _, _, hc => by
    show SzT (B * 1) _ _
    rw [Nat.mul_one]; exact hc
  | ((R, w, h), K) :: L, Kp, B, c, hok, hB, hc => by
    have hB1 : 1 ≤ 67 * B * (wl K (R, w, h) + 1) :=
      Nat.le_trans hB (Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.one_mul B).symm)
        (Nat.mul_le_mul_right B (by decide : 1 ≤ 67))) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm)
        (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le _)))))
    have ih := sz_tr2 L K _ (trL2 R w h c) hok.2.2 hB1 (trL2_sz R Kp K B w h c hok.2.1 hB hc)
    show SzT (B * (67 * (wl K (R, w, h) + wC L + 1)) ^ (lenC L + 1)) (lastK K L) (tr2 L (trL2 R w h c))
    apply szT_mono _ _ _ _ _ ih
    have hX : 67 * (wC L + 1) ≤ 67 * (wl K (R, w, h) + wC L + 1) :=
      Nat.mul_le_mul_left 67 (Nat.succ_le_succ (Nat.le_add_left _ _))
    have hY : 67 * (wl K (R, w, h) + 1) ≤ 67 * (wl K (R, w, h) + wC L + 1) :=
      Nat.mul_le_mul_left 67 (Nat.succ_le_succ (Nat.le_add_right _ _))
    have hp := LibAccSig3Poly.powL hX (lenC L)
    rw [Nat.pow_succ]
    generalize 67 * (wl K (R, w, h) + wC L + 1) = Y at hX hY hp ⊢
    generalize 67 * (wC L + 1) = X at hX hp ⊢
    generalize wl K (R, w, h) + 1 = q at hY ⊢
    have e : 67 * B * q = B * (67 * q) := by lib_nat
    rw [e]
    have e2 : B * (Y ^ lenC L * Y) = B * Y * Y ^ lenC L := by
      generalize Y ^ lenC L = P; lib_nat
    rw [e2]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left B hY) hp

end LibAccCircAF3

#print axioms LibAccCircAF3.sz_repc
#print axioms LibAccCircAF3.md3_le2
#print axioms LibAccCircAF3.two_md
#print axioms LibAccCircAF3.sz_cntL
#print axioms LibAccCircAF3.sz_sT
#print axioms LibAccCircAF3.sz_nzL2
#print axioms LibAccCircAF3.sz_cB
#print axioms LibAccCircAF3.sz_gF2
#print axioms LibAccCircAF3.szT_mono
#print axioms LibAccCircAF3.trL2_sz
#print axioms LibAccCircAF3.sz_tr2
