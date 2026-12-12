/-
  ym/RefB — T45, G78g route (B): the VV-equality reference ratios, built backward from the end. pairB r k holds the
  ratios (z_{E−1−k}, z_{E−k}) counted from the end E (z_E = 0, z_{E−1} = r); each step solves the VV equality
  b(1 + ab) = a(1 + bc) for a: a = b/(1 + b(c − b)). Lean 4 core only, no axioms.
-/
import ym.TailShoot
import lib.NatSub
import ym.WilsonGood

namespace RefB

open YMChain LinkIntegral SU2Char HeatPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- ratios counted from the end: (z_{E−1−k}, z_{E−k}) -/
def pairB (r : R) : Nat → R × R
  | 0 => (r, K.zero)
  | k + 1 => ((K.mul (pairB r k).1 (F.inv (K.add K.one (K.mul (pairB r k).1 (K.add (pairB r k).2 (K.neg (pairB r k).1)))))),
      (pairB r k).1)

/-- the denominator of one backward step -/
def den (r : R) (k : Nat) : R := K.add K.one (K.mul (pairB K O F r k).1 (K.add (pairB K O F r k).2 (K.neg (pairB K O F r k).1)))

/-- **the VV equality holds at every backward step** (denominator nonzero): with a = z_{E−2−k}, b = z_{E−1−k},
  c = z_{E−k}: b(1 + ab) = a(1 + bc) -/
theorem pairB_vv (r : R) (k : Nat) (hd : den K O F r k ≠ K.zero) :
    K.mul (pairB K O F r k).1 (K.add K.one (K.mul (pairB K O F r (k + 1)).1 (pairB K O F r k).1))
      = K.mul (pairB K O F r (k + 1)).1 (K.add K.one (K.mul (pairB K O F r k).1 (pairB K O F r k).2)) := by
  have i := F.mul_inv _ hd
  unfold den at i
  show K.mul (pairB K O F r k).1 (K.add K.one (K.mul (K.mul (pairB K O F r k).1 (F.inv (K.add K.one
      (K.mul (pairB K O F r k).1 (K.add (pairB K O F r k).2 (K.neg (pairB K O F r k).1)))))) (pairB K O F r k).1))
    = K.mul (K.mul (pairB K O F r k).1 (F.inv (K.add K.one (K.mul (pairB K O F r k).1 (K.add (pairB K O F r k).2
      (K.neg (pairB K O F r k).1)))))) (K.add K.one (K.mul (pairB K O F r k).1 (pairB K O F r k).2))
  generalize (pairB K O F r k).1 = b at i ⊢
  generalize (pairB K O F r k).2 = c at i ⊢
  generalize F.inv (K.add K.one (K.mul b (K.add c (K.neg b)))) = v at i ⊢
  -- b(1 + b v b) = b v (1 + b c) ⇔ b + b³v = bv + b²cv; using (1 + b(c − b))v = 1
  have e : K.mul b (K.add K.one (K.mul (K.mul b v) b))
      = K.add (K.mul (K.mul b v) (K.add K.one (K.mul b c)))
          (K.mul b (K.add K.one (K.neg (K.mul (K.add K.one (K.mul b (K.add c (K.neg b)))) v)))) := by lib_ring
  rw [e, i]
  lib_ring

/-- the second component is the previous first component -/
theorem pairB_snd (r : R) (k : Nat) : (pairB K O F r (k + 1)).2 = (pairB K O F r k).1 := rfl

/-- the reference ratio at index m for a list ending at E (ratio z_m = M_{m+1}/M_m, zero from E on) -/
def zB (r : R) (E m : Nat) : R := if m < E then (pairB K O F r (E - 1 - m)).1 else K.zero

/-- the reference list values: head h on n ≤ N0, then M_{n+1} = z_n·M_n (length E + 1) -/
def valB (h : Nat → R) (N0 : Nat) (r : R) (E : Nat) : Nat → R
  | 0 => h 0
  | n + 1 => if n + 1 ≤ N0 then h (n + 1) else K.mul (zB K O F r E n) (valB h N0 r E n)

theorem valB_tail (h : Nat → R) (N0 : Nat) (r : R) (E n : Nat) (hn : N0 ≤ n) :
    valB K O F h N0 r E (n + 1) = K.mul (zB K O F r E n) (valB K O F h N0 r E n) := by
  show (if n + 1 ≤ N0 then h (n + 1) else K.mul (zB K O F r E n) (valB K O F h N0 r E n)) = _
  have hn' : ¬ n + 1 ≤ N0 := fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le e) hn)
  rw [if_neg hn']

theorem zB_ge (r : R) (E m : Nat) (h : E ≤ m) : zB K O F r E m = K.zero := by
  unfold zB
  have hn : ¬ m < E := fun e => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le e h)
  rw [if_neg hn]

/-- (m + 2 + j) − 1 − m = j + 1 and (m + 2 + j) − 1 − (m + 1) = j -/
theorem idx1 (m j : Nat) : m + 2 + j - 1 - m = j + 1 := by
  rw [LibNatSub.sub_sub', show m + 2 + j = (1 + m) + (j + 1) by lib_nat, LibNatSub.add_sub_l]

theorem idx2 (m j : Nat) : m + 2 + j - 1 - (m + 1) = j := by
  rw [LibNatSub.sub_sub', show m + 2 + j = (1 + (m + 1)) + j by lib_nat, LibNatSub.add_sub_l]

/-- **the reference ratios satisfy the VV equality** at every m with m + 2 ≤ E (denominators nonzero) -/
theorem zB_vv (r : R) (E m : Nat) (hm : m + 2 ≤ E)
    (hd : ∀ k, den K O F r k ≠ K.zero) :
    K.mul (zB K O F r E (m + 1)) (K.add K.one (K.mul (zB K O F r E m) (zB K O F r E (m + 1))))
      = K.mul (zB K O F r E m) (K.add K.one (K.mul (zB K O F r E (m + 1)) (zB K O F r E (m + 2)))) := by
  obtain ⟨j, hj⟩ := LibNatSub.le_ex hm
  subst hj
  have l0 : m < m + 2 + j := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_succ m)) (Nat.le_add_right _ _)
  have l1 : m + 1 < m + 2 + j := Nat.lt_of_lt_of_le (Nat.lt_succ_self (m + 1)) (Nat.le_add_right _ _)
  have z0 : zB K O F r (m + 2 + j) m = (pairB K O F r (j + 1)).1 := by
    unfold zB; rw [if_pos l0, idx1]
  have z1 : zB K O F r (m + 2 + j) (m + 1) = (pairB K O F r j).1 := by
    unfold zB; rw [if_pos l1, idx2]
  have z2 : zB K O F r (m + 2 + j) (m + 2) = (pairB K O F r j).2 := by
    cases j with
    | zero => rw [zB_ge K O F r _ _ (Nat.le_refl _)]; rfl
    | succ j' =>
      have l2 : m + 2 < m + 2 + (j' + 1) :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le j')) (m + 2))
      unfold zB; rw [if_pos l2]
      have e : m + 2 + (j' + 1) - 1 - (m + 2) = j' := by
        rw [LibNatSub.sub_sub', show m + 2 + (j' + 1) = (1 + (m + 2)) + j' by lib_nat, LibNatSub.add_sub_l]
      rw [e]; rfl
  rw [z0, z1, z2]
  exact pairB_vv K O F r j (hd j)

/-- the last reference ratio is r -/
theorem zB_last (r : R) (j : Nat) : zB K O F r (j + 1) j = r := by
  unfold zB
  rw [if_pos (Nat.lt_succ_self j), LibNatSub.add_sub_r j 1, LibNatSub.sub_eq_zero (Nat.le_refl j)]
  rfl

/-- **ratio VV equality ⇒ list VV** (with equality): y₁ = a·y₀, y₂ = b·y₁, y₃ = c·y₂ and b(1 + ab) = a(1 + bc)
  give (y₀ + y₂)y₂ ≤ (y₁ + y₃)y₁ -/
theorem vv_of_ratio (y0 y1 y2 y3 a b c : R) (e1 : y1 = K.mul a y0) (e2 : y2 = K.mul b y1) (e3 : y3 = K.mul c y2)
    (hZ : K.mul b (K.add K.one (K.mul a b)) = K.mul a (K.add K.one (K.mul b c))) :
    O.le (K.mul (K.add y0 y2) y2) (K.mul (K.add y1 y3) y1) := by
  rw [e3, e2, e1]
  have w : K.mul (K.mul b (K.add K.one (K.mul a b))) (K.mul a (K.mul y0 y0))
      = K.mul (K.mul a (K.add K.one (K.mul b c))) (K.mul a (K.mul y0 y0)) := by rw [hZ]
  exact TripleE.le_of_eq' K O _ _ (Eq.trans (by lib_ring) (Eq.trans w (by lib_ring)))

/-- **the reference ratios are positive** when r > 0 and every denominator is positive -/
theorem pairB_pos (h10 : K.one ≠ K.zero) (r : R) (hr : O.le K.zero r) (hrn : r ≠ K.zero)
    (hd : ∀ k, O.le K.zero (den K O F r k)) (hdn : ∀ k, den K O F r k ≠ K.zero) :
    ∀ k, O.le K.zero (pairB K O F r k).1 ∧ (pairB K O F r k).1 ≠ K.zero
  | 0 => ⟨hr, hrn⟩
  | k + 1 => by
    have ih := pairB_pos h10 r hr hrn hd hdn k
    have ip := F.inv_pos _ (hd k) (hdn k)
    have inz : F.inv (den K O F r k) ≠ K.zero := fun e => h10 (by
      have := F.mul_inv _ (hdn k); rw [e] at this; rw [← this]; lib_ring)
    show O.le K.zero (K.mul (pairB K O F r k).1 (F.inv (den K O F r k))) ∧ K.mul (pairB K O F r k).1 (F.inv (den K O F r k)) ≠ K.zero
    exact ⟨O.mul_nonneg _ _ ih.1 ip, fun e => inz (O.pos_mul_eq_zero _ _ ih.1 ih.2 e)⟩

/-- the reference head: valB n = h n for n ≤ N0 -/
theorem valB_head (h : Nat → R) (N0 : Nat) (r : R) (E : Nat) : ∀ n, n ≤ N0 → valB K O F h N0 r E n = h n
  | 0, _ => rfl
  | n + 1, hn => by
    show (if n + 1 ≤ N0 then h (n + 1) else K.mul (zB K O F r E n) (valB K O F h N0 r E n)) = h (n + 1)
    rw [if_pos hn]

/-- **the reference values are positive** wherever the head is positive and the ratios before the end are positive -/
theorem valB_pos (h : Nat → R) (N0 : Nat) (r : R) (E : Nat)
    (hh : ∀ n, n ≤ N0 → O.le K.zero (h n) ∧ h n ≠ K.zero)
    (hz : ∀ n, N0 ≤ n → n < E → O.le K.zero (zB K O F r E n) ∧ zB K O F r E n ≠ K.zero) :
    ∀ n, n ≤ E → O.le K.zero (valB K O F h N0 r E n) ∧ valB K O F h N0 r E n ≠ K.zero
  | 0, _ => hh 0 (Nat.zero_le _)
  | n + 1, hn => by
    cases Nat.lt_or_ge n N0 with
    | inl hl =>
      rw [valB_head K O F h N0 r E (n + 1) hl]
      exact hh (n + 1) hl
    | inr hg =>
      rw [valB_tail K O F h N0 r E n hg]
      have ih := valB_pos h N0 r E hh hz n (Nat.le_trans (Nat.le_succ n) hn)
      have zz := hz n hg (Nat.lt_of_succ_le hn)
      exact ⟨O.mul_nonneg _ _ zz.1 ih.1, fun e => ih.2 (O.pos_mul_eq_zero _ _ zz.1 zz.2 e)⟩

/-- the reference as a list of length E + 1 -/
def refL (h : Nat → R) (N0 : Nat) (r : R) (E : Nat) : List R := MigdalCone.lmap (valB K O F h N0 r E) 0 (E + 1)

theorem refL_len (h : Nat → R) (N0 : Nat) (r : R) (E : Nat) : (refL K O F h N0 r E).length = E + 1 :=
  WilsonGood.len_lmap _ 0 (E + 1)

theorem co_refL (h : Nat → R) (N0 : Nat) (r : R) (E n : Nat) (hn : n ≤ E) :
    co K (refL K O F h N0 r E) n = valB K O F h N0 r E n := by
  unfold refL
  rw [RatioStep.co_lmap K _ (E + 1) 0 n (Nat.lt_succ_of_le hn), Nat.zero_add]

theorem co_refL_out (h : Nat → R) (N0 : Nat) (r : R) (E n : Nat) (hn : E < n) : co K (refL K O F h N0 r E) n = K.zero := by
  unfold refL
  exact RatioStep.co_lmap_ge K _ (E + 1) 0 n hn

/-- **the reference tail is v-good**: VV at every m with N0 ≤ m and m + 2 ≤ E (denominators nonzero) -/
theorem refL_vv_tail (h : Nat → R) (N0 : Nat) (r : R) (E m : Nat) (hm0 : N0 ≤ m) (hmE : m + 2 ≤ E)
    (hd : ∀ k, den K O F r k ≠ K.zero) : HalfRatio.VV K O (co K (refL K O F h N0 r E)) m := by
  unfold HalfRatio.VV
  have l0 : m ≤ E := Nat.le_trans (Nat.le_add_right m 2) hmE
  have l1 : m + 1 ≤ E := Nat.le_trans (Nat.le_succ_of_le (Nat.le_refl _)) hmE
  rw [co_refL K O F h N0 r E m l0, co_refL K O F h N0 r E (m + 1) l1, co_refL K O F h N0 r E (m + 2) hmE]
  have e1 := valB_tail K O F h N0 r E m hm0
  have e2 := valB_tail K O F h N0 r E (m + 1) (Nat.le_succ_of_le hm0)
  have hZ := zB_vv K O F r E m hmE hd
  have e3 : co K (refL K O F h N0 r E) (m + 3) = K.mul (zB K O F r E (m + 2)) (valB K O F h N0 r E (m + 2)) := by
    cases Nat.lt_or_ge (m + 2) E with
    | inl hlt =>
      rw [co_refL K O F h N0 r E (m + 3) hlt]
      exact valB_tail K O F h N0 r E (m + 2) (Nat.le_trans hm0 (Nat.le_add_right m 2))
    | inr hge =>
      have eE : m + 2 = E := Nat.le_antisymm hmE hge
      rw [co_refL_out K O F h N0 r E (m + 3) (by rw [← eE]; exact Nat.lt_succ_self _), zB_ge K O F r E (m + 2) hge]
      lib_ring
  rw [e3]
  exact vv_of_ratio K O _ _ _ _ _ _ _ e1 e2 rfl hZ

/-- **VV at the end** (m + 2 > E, so Y_{m+2} = 0): holds for any nonnegative list -/
theorem refL_vv_end (h : Nat → R) (N0 : Nat) (r : R) (E m : Nat) (hm : E < m + 2)
    (hnn : ∀ n, O.le K.zero (co K (refL K O F h N0 r E) n)) : HalfRatio.VV K O (co K (refL K O F h N0 r E)) m := by
  unfold HalfRatio.VV
  rw [co_refL_out K O F h N0 r E (m + 2) hm]
  have a := O.add_le_add _ _ _ _ (hnn (m + 1)) (hnn (m + 3))
  have b := O.mul_nonneg _ _ (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) a) (hnn (m + 1))
  exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) b


/-- **junction VV in ratio form**: 0 ≤ b ≤ ρ, r ≤ c, a·r ≤ 1, a ≥ 0 and the endpoint check ρ(1 + aρ) ≤ a(1 + ρr)
  give b(1 + ab) ≤ a(1 + bc) -/
theorem junction_vv (h1 : O.le K.zero K.one) (a b c r ρ : R) (ha : O.le K.zero a) (hb : O.le K.zero b)
    (hbρ : O.le b ρ) (hr : O.le K.zero r) (hrc : O.le r c) (har : O.le (K.mul a r) K.one)
    (hend : O.le (K.mul ρ (K.add K.one (K.mul a ρ))) (K.mul a (K.add K.one (K.mul ρ r)))) :
    O.le (K.mul b (K.add K.one (K.mul a b))) (K.mul a (K.add K.one (K.mul b c))) := by
  -- (ρ − b)(1 + a(ρ + b) − ar) ≥ 0
  have d0 : O.le K.zero (K.add ρ (K.neg b)) := by
    have := O.add_le_add _ _ _ _ hbρ (O.le_refl (K.neg b))
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ (by lib_ring)))
  have ρ0 : O.le K.zero ρ := O.le_trans _ _ _ hb hbρ
  have f0 : O.le K.zero (K.add (K.add K.one (K.neg (K.mul a r))) (K.mul a (K.add ρ b))) := by
    have x : O.le K.zero (K.add K.one (K.neg (K.mul a r))) := by
      have := O.add_le_add _ _ _ _ har (O.le_refl (K.neg (K.mul a r)))
      exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ (by lib_ring)))
    have y : O.le K.zero (K.mul a (K.add ρ b)) := by
      have := O.add_le_add _ _ _ _ ρ0 hb
      exact O.mul_nonneg _ _ ha (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) this)
    have := O.add_le_add _ _ _ _ x y
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) this
  have P := O.mul_nonneg _ _ d0 f0
  -- RHS with c ≥ r
  have cr : O.le (K.mul a (K.add K.one (K.mul b r))) (K.mul a (K.add K.one (K.mul b c))) := by
    have u := O.mul_le_mul_right _ _ (K.mul a b) hrc (O.mul_nonneg _ _ ha hb)
    have v := O.add_le_add _ _ _ _ (O.le_refl a) u
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ v (TripleE.le_of_eq' K O _ _ (by lib_ring)))
  -- b(1+ab) + P = ρ(1+aρ) − a(1+ρr) + a(1+br) ≤ a(1+br)
  have s := O.add_le_add _ _ _ _ hend (O.le_refl (K.add (K.mul a (K.add K.one (K.mul b r))) (K.neg (K.mul a (K.add K.one (K.mul ρ r))))))
  have t := O.add_le_add _ _ _ _ (O.le_refl (K.mul b (K.add K.one (K.mul a b)))) P
  refine O.le_trans _ _ _ (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) t) (O.le_trans _ _ _
    (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ s (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) cr)))

/-- ratio VV inequality ⇒ list VV: y₁ = a·y₀, y₂ = b·y₁, y₃ = c·y₂, a, y₀ ≥ 0 and b(1 + ab) ≤ a(1 + bc) -/
theorem vv_of_ratio_le (y0 y1 y2 y3 a b c : R) (ha : O.le K.zero a) (hy0 : O.le K.zero y0) (e1 : y1 = K.mul a y0)
    (e2 : y2 = K.mul b y1) (e3 : y3 = K.mul c y2)
    (hY : O.le (K.mul b (K.add K.one (K.mul a b))) (K.mul a (K.add K.one (K.mul b c)))) :
    O.le (K.mul (K.add y0 y2) y2) (K.mul (K.add y1 y3) y1) := by
  rw [e3, e2, e1]
  have w := O.mul_le_mul_right _ _ (K.mul a (K.mul y0 y0)) hY (O.mul_nonneg _ _ ha (O.mul_nonneg _ _ hy0 hy0))
  exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ (by lib_ring)))

/-- **head VV from the natural-number check**: head h n = cN(coN H n); vvOK H Mx = true gives VV of the reference at
  every m < Mx with m + 3 ≤ N0 (and N0 ≤ E) -/
theorem refL_vv_head (h1 : O.le K.zero K.one) (H : List Nat) (N0 : Nat) (r : R) (E Mx : Nat) (hNE : N0 ≤ E)
    (hok : GeoTail.vvOK H Mx = true) (m : Nat) (hm : m < Mx) (hm3 : m + 3 ≤ N0) :
    HalfRatio.VV K O (co K (refL K O F (fun n => cN K (HeatLadder.coN H n)) N0 r E)) m := by
  have v := GeoTail.vvOK_sound K O h1 H Mx hok m hm
  unfold HalfRatio.VV at v ⊢
  have e : ∀ n, n ≤ N0 → co K (refL K O F (fun n => cN K (HeatLadder.coN H n)) N0 r E) n = co K (H.map (cN K)) n :=
    fun n hn => by
      rw [co_refL K O F _ N0 r E n (Nat.le_trans hn hNE), valB_head K O F _ N0 r E n hn, GeoTail.co_mapN K H n]
  have l2 : m + 2 ≤ N0 := Nat.le_trans (Nat.le_succ _) hm3
  have l1 : m + 1 ≤ N0 := Nat.le_trans (Nat.le_succ _) l2
  have l0 : m ≤ N0 := Nat.le_trans (Nat.le_succ _) l1
  rw [e m l0, e (m + 1) l1, e (m + 2) l2, e (m + 3) hm3]
  exact v

/-- **junction VV in list form** (at the first tail index): Y₂ = b·Y₁, Y₃ = c·Y₂ with 0 ≤ b ≤ ρ, r ≤ c, r·Y₁ ≤ Y₀,
  and the endpoint check (Y₀ + ρY₁)ρ ≤ Y₁(1 + ρr) give (Y₀ + Y₂)Y₂ ≤ (Y₁ + Y₃)Y₁ -/
theorem junction_list (Y0 Y1 Y2 Y3 b c r ρ : R) (hY0 : O.le K.zero Y0) (hY1 : O.le K.zero Y1) (hb : O.le K.zero b)
    (hbρ : O.le b ρ) (hr : O.le K.zero r) (hrc : O.le r c) (hrY : O.le (K.mul r Y1) Y0)
    (e2 : Y2 = K.mul b Y1) (e3 : Y3 = K.mul c Y2)
    (hend : O.le (K.mul (K.add Y0 (K.mul ρ Y1)) ρ) (K.mul Y1 (K.add K.one (K.mul ρ r)))) :
    O.le (K.mul (K.add Y0 Y2) Y2) (K.mul (K.add Y1 Y3) Y1) := by
  rw [e3, e2]
  have ρ0 : O.le K.zero ρ := O.le_trans _ _ _ hb hbρ
  -- g(ρ) − g(b) = (ρ − b)(Y₀ − rY₁ + (ρ + b)Y₁) ≥ 0, g(x) = (Y₀ + xY₁)x − Y₁(1 + xr)
  have d0 : O.le K.zero (K.add ρ (K.neg b)) := by
    have := O.add_le_add _ _ _ _ hbρ (O.le_refl (K.neg b))
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ (by lib_ring)))
  have f0 : O.le K.zero (K.add (K.add Y0 (K.neg (K.mul r Y1))) (K.mul (K.add ρ b) Y1)) := by
    have x : O.le K.zero (K.add Y0 (K.neg (K.mul r Y1))) := by
      have := O.add_le_add _ _ _ _ hrY (O.le_refl (K.neg (K.mul r Y1)))
      exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ this (TripleE.le_of_eq' K O _ _ (by lib_ring)))
    have y : O.le K.zero (K.mul (K.add ρ b) Y1) := by
      have := O.add_le_add _ _ _ _ ρ0 hb
      exact O.mul_nonneg _ _ (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) this) hY1
    have := O.add_le_add _ _ _ _ x y
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) this
  have P := O.mul_nonneg _ _ d0 f0
  -- (Y₀ + bY₁)b + P = (Y₀ + ρY₁)ρ − Y₁(1 + ρr) + Y₁(1 + br) ≤ Y₁(1 + br) ≤ Y₁(1 + bc)
  have s := O.add_le_add _ _ _ _ hend (O.le_refl (K.add (K.mul Y1 (K.add K.one (K.mul b r))) (K.neg (K.mul Y1 (K.add K.one (K.mul ρ r))))))
  have t := O.add_le_add _ _ _ _ (O.le_refl (K.mul (K.add Y0 (K.mul b Y1)) b)) P
  have cr : O.le (K.mul Y1 (K.add K.one (K.mul b r))) (K.mul Y1 (K.add K.one (K.mul b c))) := by
    have u := O.mul_le_mul_right _ _ (K.mul b Y1) hrc (O.mul_nonneg _ _ hb hY1)
    have v := O.add_le_add _ _ _ _ (O.le_refl Y1) u
    exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ v (TripleE.le_of_eq' K O _ _ (by lib_ring)))
  have core : O.le (K.mul (K.add Y0 (K.mul b Y1)) b) (K.mul Y1 (K.add K.one (K.mul b c))) :=
    O.le_trans _ _ _ (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) t) (O.le_trans _ _ _
      (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ s (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) cr)))
  have w := O.mul_le_mul_right _ _ Y1 core hY1
  exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ (by lib_ring)))

/-- **the reference list is v-good** (N0 = P + 2): head VV from the natural-number check (m < P), the two junction
  positions m = P, P + 1 as hypotheses, the tail and the end from the VV-equality construction -/
theorem refL_good (h1 : O.le K.zero K.one) (H : List Nat) (P : Nat) (r : R) (E : Nat) (hNE : P + 2 ≤ E)
    (hok : GeoTail.vvOK H P = true) (hd : ∀ k, den K O F r k ≠ K.zero)
    (hpos : ∀ n, n ≤ E → O.le K.zero (valB K O F (fun n => cN K (HeatLadder.coN H n)) (P + 2) r E n) ∧
      valB K O F (fun n => cN K (HeatLadder.coN H n)) (P + 2) r E n ≠ K.zero)
    (hJ1 : HalfRatio.VV K O (co K (refL K O F (fun n => cN K (HeatLadder.coN H n)) (P + 2) r E)) P)
    (hJ2 : HalfRatio.VV K O (co K (refL K O F (fun n => cN K (HeatLadder.coN H n)) (P + 2) r E)) (P + 1))
    (hbase : O.le (K.mul (co K (refL K O F (fun n => cN K (HeatLadder.coN H n)) (P + 2) r E) 1)
        (co K (refL K O F (fun n => cN K (HeatLadder.coN H n)) (P + 2) r E) 1))
      (K.mul (K.add (co K (refL K O F (fun n => cN K (HeatLadder.coN H n)) (P + 2) r E) 0)
        (co K (refL K O F (fun n => cN K (HeatLadder.coN H n)) (P + 2) r E) 2))
        (co K (refL K O F (fun n => cN K (HeatLadder.coN H n)) (P + 2) r E) 0))) :
    L1Full.Good K O (refL K O F (fun n => cN K (HeatLadder.coN H n)) (P + 2) r E) := by
  have nn : ∀ n, O.le K.zero (co K (refL K O F (fun n => cN K (HeatLadder.coN H n)) (P + 2) r E) n) := fun n => by
    cases Nat.lt_or_ge E n with
    | inl h => rw [co_refL_out K O F _ _ r E n h]; exact O.le_refl _
    | inr h => rw [co_refL K O F _ _ r E n h]; exact (hpos n h).1
  refine ⟨nn, fun j hj => ?_, fun m => ?_, hbase⟩
  · rw [refL_len] at hj
    rw [co_refL K O F _ _ r E j (Nat.le_of_lt_succ hj)]
    exact (hpos j (Nat.le_of_lt_succ hj)).2
  · cases Nat.lt_or_ge m P with
    | inl hmP =>
      exact refL_vv_head K O F h1 H (P + 2) r E P (Nat.le_trans (Nat.le_refl _) hNE) hok m hmP
        (Nat.succ_le_succ (Nat.succ_le_succ hmP))
    | inr hmP =>
      cases Nat.lt_or_ge m (P + 2) with
      | inl hm2 =>
        cases Nat.lt_or_ge m (P + 1) with
        | inl hm1 =>
          have e : m = P := Nat.le_antisymm (Nat.le_of_lt_succ hm1) hmP
          rw [e]; exact hJ1
        | inr hm1 =>
          have e : m = P + 1 := Nat.le_antisymm (Nat.le_of_lt_succ hm2) hm1
          rw [e]; exact hJ2
      | inr hm2 =>
        cases Nat.lt_or_ge E (m + 2) with
        | inl hE => exact refL_vv_end K O F _ _ r E m hE nn
        | inr hE => exact refL_vv_tail K O F _ (P + 2) r E m hm2 hE hd

/-- **junction VV at the last head position**: Y₃ = c·Y₂ with r ≤ c, Y₁, Y₂ ≥ 0 and the check
  (Y₀ + Y₂)Y₂ ≤ (Y₁ + rY₂)Y₁ give (Y₀ + Y₂)Y₂ ≤ (Y₁ + Y₃)Y₁ -/
theorem junction1_list (Y0 Y1 Y2 Y3 c r : R) (hY1 : O.le K.zero Y1) (hY2 : O.le K.zero Y2) (hrc : O.le r c)
    (e3 : Y3 = K.mul c Y2) (hchk : O.le (K.mul (K.add Y0 Y2) Y2) (K.mul (K.add Y1 (K.mul r Y2)) Y1)) :
    O.le (K.mul (K.add Y0 Y2) Y2) (K.mul (K.add Y1 Y3) Y1) := by
  rw [e3]
  have u := O.mul_le_mul_right _ _ Y2 hrc hY2
  have v := O.add_le_add _ _ _ _ (O.le_refl Y1) u
  have w := O.mul_le_mul_right _ _ Y1 v hY1
  exact O.le_trans _ _ _ hchk w

/-- **lower geometric envelope**: if every tail ratio is ≥ σ (and the values are ≥ 0), the reference lies above the
  geometric-tail list with ratio σ on [0, E] -/
theorem valB_ge_geo (h : Nat → R) (N0 : Nat) (r σ : R) (E : Nat) (hσ0 : O.le K.zero σ)
    (hge : ∀ m, N0 ≤ m → m < E → O.le σ (zB K O F r E m))
    (hnn : ∀ n, n ≤ E → O.le K.zero (valB K O F h N0 r E n)) :
    ∀ n, n ≤ E → O.le (GeoTail.geoF K h N0 σ n) (valB K O F h N0 r E n)
  | 0, _ => O.le_refl _
  | n + 1, hn => by
    cases Nat.lt_or_ge n N0 with
    | inl hl =>
      rw [valB_head K O F h N0 r E (n + 1) hl]
      show O.le (if n + 1 ≤ N0 then h (n + 1) else K.mul σ (GeoTail.geoF K h N0 σ n)) (h (n + 1))
      rw [if_pos (show n + 1 ≤ N0 from hl)]; exact O.le_refl _
    | inr hg =>
      rw [valB_tail K O F h N0 r E n hg, GeoTail.geoF_step K h N0 σ n hg]
      have ih := valB_ge_geo h N0 r σ E hσ0 hge hnn n (Nat.le_trans (Nat.le_succ n) hn)
      have z := hge n hg (Nat.lt_of_succ_le hn)
      have v0 := hnn n (Nat.le_trans (Nat.le_succ n) hn)
      have a := O.mul_le_mul_right _ _ σ ih hσ0
      have b := O.mul_le_mul_right _ _ (valB K O F h N0 r E n) z v0
      exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ a
        (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) b))

/-- **upper geometric envelope**: if every tail ratio is ≤ σ and ≥ 0, the reference lies below the geometric-tail
  list with ratio σ on [0, E] (head values ≥ 0) -/
theorem valB_le_geo (h : Nat → R) (N0 : Nat) (r σ : R) (E : Nat)
    (hle : ∀ m, N0 ≤ m → m < E → O.le (zB K O F r E m) σ ∧ O.le K.zero (zB K O F r E m))
    (hnn : ∀ n, n ≤ E → O.le K.zero (valB K O F h N0 r E n)) :
    ∀ n, n ≤ E → O.le (valB K O F h N0 r E n) (GeoTail.geoF K h N0 σ n)
  | 0, _ => O.le_refl _
  | n + 1, hn => by
    cases Nat.lt_or_ge n N0 with
    | inl hl =>
      rw [valB_head K O F h N0 r E (n + 1) hl]
      show O.le (h (n + 1)) (if n + 1 ≤ N0 then h (n + 1) else K.mul σ (GeoTail.geoF K h N0 σ n))
      rw [if_pos (show n + 1 ≤ N0 from hl)]; exact O.le_refl _
    | inr hg =>
      rw [valB_tail K O F h N0 r E n hg, GeoTail.geoF_step K h N0 σ n hg]
      have ih := valB_le_geo h N0 r σ E hle hnn n (Nat.le_trans (Nat.le_succ n) hn)
      have z := hle n hg (Nat.lt_of_succ_le hn)
      have v0 := hnn n (Nat.le_trans (Nat.le_succ n) hn)
      have σ0 : O.le K.zero σ := O.le_trans _ _ _ z.2 z.1
      have a := O.mul_le_mul_right _ _ (valB K O F h N0 r E n) z.1 v0
      have b := O.mul_le_mul_right _ _ σ ih σ0
      exact O.le_trans _ _ _ a (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (O.le_trans _ _ _ b
        (TripleE.le_of_eq' K O _ _ (by lib_ring))))

end RefB

#print axioms RefB.pairB_vv
#print axioms RefB.pairB_snd
#print axioms RefB.valB_tail
#print axioms RefB.zB_ge
#print axioms RefB.idx1
#print axioms RefB.idx2
#print axioms RefB.zB_vv
#print axioms RefB.zB_last
#print axioms RefB.vv_of_ratio
#print axioms RefB.pairB_pos
#print axioms RefB.valB_head
#print axioms RefB.valB_pos
#print axioms RefB.refL_len
#print axioms RefB.co_refL
#print axioms RefB.co_refL_out
#print axioms RefB.refL_vv_tail
#print axioms RefB.refL_vv_end
#print axioms RefB.junction_vv
#print axioms RefB.vv_of_ratio_le
#print axioms RefB.refL_vv_head
#print axioms RefB.junction_list
#print axioms RefB.refL_good
#print axioms RefB.junction1_list
#print axioms RefB.valB_ge_geo
#print axioms RefB.valB_le_geo
