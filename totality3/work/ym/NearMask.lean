/-
  ym/NearMask — T45C-g5 step g5-9c: the mask of the plaquettes near the origin in a periodic box, and why the same mask
  serves two boxes.  An index coordinate c < 2H is D-near if c ≤ D or 2H ≤ c + D; a plaquette is D-near if the four
  coordinates of its base site are.
    near_of_dc         periodic distance ≤ D from the index 0 ⇒ D-near
    near_cut           D + 1 < H ⇒ a D-near coordinate is not at the cut
    near_emb, near_pre the map of ym/BoxMap preserves nearness, and near coordinates of the large box are images
    mN, mN_cut, mN_emb, mN_out   the mask and the hypotheses of BoxProd.box_Z
    ball_near          **the touch ball of radius k around a support that is m-near lies in the (m + 2k)-near mask**
  Lean 4 core only, no axioms.
-/
import ym.BoxProd
import ym.TorusFarS
import ym.TouchCount
import ym.HaarSwap

namespace NearMask

open YMChain hiding Site sites up planes tsh
open LibRat LibRing Open.YangMills Open.YangMillsC Seeds Closure Factor Reach SiteSum TorusSites TorusDeg TorusFar TorusSh
  WilsonMatch GapWilson BoxMap PlaqIdx BoxProd InjCount TorusRefl

def near (H D c : Nat) : Bool := Nat.ble c D || Nat.ble (2 * H) (c + D)

theorem or_t {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false => exact Or.inr h

theorem and_t {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a with
  | true => exact ⟨rfl, h⟩
  | false => exact absurd h Bool.noConfusion

theorem ble_t {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := HaarSwap.ble_t h

theorem le_cancel_r {a b : Nat} : ∀ k, a + k ≤ b + k → a ≤ b
  | 0, h => h
  | k + 1, h => le_cancel_r k (Nat.le_of_succ_le_succ h)

theorem le_cancel_l {a b k : Nat} (h : k + a ≤ k + b) : a ≤ b := by
  rw [Nat.add_comm k a, Nat.add_comm k b] at h
  exact le_cancel_r k h

theorem lt_cancel_r {a b : Nat} (k : Nat) (h : a + k < b + k) : a < b := by
  have h' : a + k + 1 ≤ b + k := h
  rw [show a + k + 1 = (a + 1) + k by lib_nat] at h'
  exact le_cancel_r k h'

theorem near_inv (H D c : Nat) (h : near H D c = true) : c ≤ D ∨ 2 * H ≤ c + D :=
  (or_t h).elim (fun h => Or.inl (Nat.le_of_ble_eq_true h)) (fun h => Or.inr (Nat.le_of_ble_eq_true h))

theorem near_of (H D c : Nat) (h : c ≤ D ∨ 2 * H ≤ c + D) : near H D c = true := by
  unfold near
  cases h with
  | inl h => rw [ble_t h]; rfl
  | inr h => rw [ble_t h]; cases Nat.ble c D <;> rfl

theorem near_of_dc (H D c : Nat) (h : dc H D (Int.ofNat c - Int.ofNat H) (Int.ofNat 0 - Int.ofNat H)) : near H D c = true := by
  obtain ⟨j, m, hj, e⟩ := h
  apply near_of
  have e' : Int.ofNat D = Int.ofNat c + Int.ofNat j + Int.ofNat (2 * H) * m :=
    calc Int.ofNat D = (Int.ofNat 0 - Int.ofNat H + Int.ofNat D) + Int.ofNat H := by
          show _ = (0 - Int.ofNat H + Int.ofNat D) + Int.ofNat H
          lib_int
      _ = (Int.ofNat c - Int.ofNat H + Int.ofNat j + Int.ofNat (2 * H) * m) + Int.ofNat H := by rw [e]
      _ = Int.ofNat c + Int.ofNat j + Int.ofNat (2 * H) * m := by lib_int
  cases m with
  | ofNat n =>
    have e2 : D = c + j + 2 * H * n := Int.ofNat.inj e'
    refine Or.inl ?_
    rw [e2, Nat.add_assoc]
    exact Nat.le_add_right _ _
  | negSucc n =>
    have hn : Int.ofNat (2 * H) * Int.negSucc n + Int.ofNat (2 * H * (n + 1)) = 0 := by
      show Int.ofNat (2 * H) * (- (Int.ofNat n + 1)) + Int.ofNat (2 * H) * (Int.ofNat n + 1) = 0
      lib_int
    have e3 : Int.ofNat (D + 2 * H * (n + 1)) = Int.ofNat (c + j) :=
      calc Int.ofNat (D + 2 * H * (n + 1)) = Int.ofNat D + Int.ofNat (2 * H * (n + 1)) := rfl
        _ = (Int.ofNat c + Int.ofNat j + Int.ofNat (2 * H) * Int.negSucc n) + Int.ofNat (2 * H * (n + 1)) := by rw [e']
        _ = Int.ofNat c + Int.ofNat j + (Int.ofNat (2 * H) * Int.negSucc n + Int.ofNat (2 * H * (n + 1))) := by lib_int
        _ = Int.ofNat c + Int.ofNat j + 0 := by rw [hn]
        _ = Int.ofNat (c + j) := by show _ = Int.ofNat c + Int.ofNat j; lib_int
    have e4 : D + 2 * H * (n + 1) = c + j := Int.ofNat.inj e3
    refine Or.inr ?_
    have k1 : D + 2 * H ≤ D + 2 * H * (n + 1) := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)) D
    rw [e4] at k1
    have k2 := Nat.le_trans k1 (Nat.add_le_add_left hj c)
    have k3 : c + (D + D) = D + (c + D) := by lib_nat
    rw [k3] at k2
    exact le_cancel_l k2

theorem lt_two (H a b : Nat) (ha : a < H) (hb : b < H) : ¬ (2 * H ≤ a + b) := fun h => by
  rw [Nat.two_mul] at h
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.add_lt_add ha hb) h)

/-- **a near coordinate is not at the cut** -/
theorem near_cut (H D c : Nat) (hD : D + 1 < H) (h : near H D c = true) : c + 1 ≠ H := fun e => by
  cases near_inv H D c h with
  | inl g => rw [← e] at hD; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hD (Nat.succ_le_succ g))
  | inr g => exact lt_two H c D (by rw [← e]; exact Nat.lt_succ_self c) (Nat.lt_of_succ_lt hD) g

theorem bool_iff (a b : Bool) (h1 : a = true → b = true) (h2 : b = true → a = true) : a = b := by
  cases a with
  | true => exact (h1 rfl).symm
  | false =>
    cases b with
    | true => exact absurd (h2 rfl) Bool.noConfusion
    | false => rfl

/-- **nearness is preserved** -/
theorem near_emb (H d D c : Nat) (hD : D < H) : near (H + d) D (emb H d c) = near H D c := by
  refine bool_iff _ _ (fun h => ?_) (fun h => ?_)
  · apply near_of
    cases Nat.lt_or_ge c H with
    | inl g =>
      rw [emb_lo H d c g] at h
      cases near_inv _ _ _ h with
      | inl k => exact Or.inl k
      | inr k => exact absurd k (lt_two (H + d) c D (Nat.lt_of_lt_of_le g (Nat.le_add_right _ _))
          (Nat.lt_of_lt_of_le hD (Nat.le_add_right _ _)))
    | inr g =>
      rw [emb_hi H d c g] at h
      cases near_inv _ _ _ h with
      | inl k => exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) k) hD) (Nat.not_lt_of_ge g)
      | inr k =>
        rw [two_add, show c + (d + d) + D = (c + D) + (d + d) by lib_nat] at k
        exact Or.inr (le_cancel_r _ k)
  · apply near_of
    cases Nat.lt_or_ge c H with
    | inl g =>
      rw [emb_lo H d c g]
      cases near_inv _ _ _ h with
      | inl k => exact Or.inl k
      | inr k => exact absurd k (lt_two H c D g hD)
    | inr g =>
      rw [emb_hi H d c g]
      cases near_inv _ _ _ h with
      | inl k => exact absurd (Nat.lt_of_le_of_lt k hD) (Nat.not_lt_of_ge g)
      | inr k =>
        rw [two_add, show c + (d + d) + D = (c + D) + (d + d) by lib_nat]
        exact Or.inr (Nat.add_le_add_right k _)

/-- **near coordinates of the large box are images** -/
theorem near_pre (H d D c' : Nat) (hD : D < H) (hc : c' < 2 * (H + d)) (h : near (H + d) D c' = true) :
    ∃ c, c < 2 * H ∧ emb H d c = c' := by
  cases near_inv _ _ _ h with
  | inl k =>
    have g : c' < H := Nat.lt_of_le_of_lt k hD
    exact ⟨c', Nat.lt_of_lt_of_le g (by rw [Nat.two_mul]; exact Nat.le_add_right _ _), emb_lo H d c' g⟩
  | inr k =>
    rw [two_add] at k hc
    have k1 : H + (d + d) ≤ c' := by
      have a : H + (d + d) + D ≤ c' + D := by
        refine Nat.le_trans ?_ k
        rw [Nat.two_mul, show H + (d + d) + D = H + D + (d + d) by lib_nat]
        exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_of_lt hD) H) _
      exact le_cancel_r _ a
    have e : c' - (d + d) + (d + d) = c' := LibNatSub.sub_add (Nat.le_trans (Nat.le_add_left _ _) k1)
    generalize c' - (d + d) = c at e
    rw [← e] at k1 hc ⊢
    exact ⟨c, lt_cancel_r _ hc, emb_hi H d c (le_cancel_r _ k1)⟩

/-! ## the mask -/

def co (H : Nat) (a : Int) : Nat := Int.toNat (a + Int.ofNat H)

def nearS (H D : Nat) (z : Site) : Bool :=
  near H D (co H z.c0) && (near H D (co H z.c1) && (near H D (co H z.c2) && near H D (co H z.c3)))

theorem co_c (H i : Nat) : co H (Int.ofNat i - Int.ofNat H) = i := TorusSh.toNat_c H _ i (sub_add_H H i)

theorem nearS_site (H D t c1 c2 c3 : Nat) : nearS H D (site H t c1 c2 c3) =
    (near H D t && (near H D c1 && (near H D c2 && near H D c3))) := by
  show (near H D (co H (Int.ofNat t - Int.ofNat H)) && (near H D (co H (Int.ofNat c1 - Int.ofNat H)) &&
    (near H D (co H (Int.ofNat c2 - Int.ofNat H)) && near H D (co H (Int.ofNat c3 - Int.ofNat H))))) = _
  rw [co_c, co_c, co_c, co_c]

/-- the mask of the D-near plaquettes -/
def mN (H D : Nat) : List Bool := (PL H).map (fun p => nearS H D p.1)

theorem mN_len (H D : Nat) : (mN H D).length = (PL H).length := len_map' _ _

theorem nthB_map {A : Type} (d0 : A) (f : A → Bool) : ∀ (l : List A) (i : Nat), i < l.length → nthB (l.map f) i = f (getA d0 l i)
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => nthB_map d0 f l i (Nat.lt_of_succ_lt_succ h)

theorem mN_at (H D i : Nat) (hi : i < (PL H).length) : nthB (mN H D) i = nearS H D (getA p00 (PL H) i).1 :=
  nthB_map p00 (fun p => nearS H D p.1) (PL H) i hi

theorem mN_cut (H D : Nat) (hD : D + 1 < H) : MCut H (mN H D) := by
  intro i hi h t c1 c2 c3 pl _ _ _ _ e
  rw [mN_at H D i hi, e] at h
  have h' : nearS H D (site H t c1 c2 c3) = true := h
  rw [nearS_site] at h'
  have a := and_t h'
  have b := and_t a.2
  have c := and_t b.2
  exact ⟨near_cut H D t hD a.1, near_cut H D c1 hD b.1, near_cut H D c2 hD c.1, near_cut H D c3 hD c.2⟩

theorem mN_emb (H d D : Nat) (hD : D < H) (i j : Nat) (hi : i < (PL H).length) (hj : j < (PL (H + d)).length)
    (im : Im H d i j) : nthB (mN (H + d) D) j = nthB (mN H D) i := by
  obtain ⟨t, c1, c2, c3, pl, _, _, _, _, e1, e2⟩ := im
  rw [mN_at H D i hi, mN_at (H + d) D j hj, e1, e2]
  show nearS (H + d) D (site (H + d) (emb H d t) (emb H d c1) (emb H d c2) (emb H d c3)) = nearS H D (site H t c1 c2 c3)
  rw [nearS_site, nearS_site, near_emb H d D t hD, near_emb H d D c1 hD, near_emb H d D c2 hD, near_emb H d D c3 hD]

theorem mN_out (H d D : Nat) (hD : D < H) (φ : Nat → Nat) (hr : ∀ i, i < (PL H).length → φ i < (PL (H + d)).length)
    (him : ∀ i, i < (PL H).length → Im H d i (φ i)) (b : Nat) (hb : b < (PL (H + d)).length)
    (hne : ∀ i, i < (PL H).length → φ i ≠ b) : nthB (mN (H + d) D) b = false := by
  cases e : nthB (mN (H + d) D) b with
  | false => rfl
  | true =>
    rw [mN_at (H + d) D b hb] at e
    have m := mem_PL (H + d) _ (getA_mem p00 (PL (H + d)) b hb)
    obtain ⟨t', a', b', c', h0, h1, h2, h3, es⟩ := site_ex (H + d) _ (mem_sites (H + d) _ m.1)
    rw [es, nearS_site] at e
    have n1 := and_t e
    have n2 := and_t n1.2
    have n3 := and_t n2.2
    obtain ⟨t, k0, f0⟩ := near_pre H d D t' hD h0 n1.1
    obtain ⟨c1, k1, f1⟩ := near_pre H d D a' hD h1 n2.1
    obtain ⟨c2, k2, f2⟩ := near_pre H d D b' hD h2 n3.1
    obtain ⟨c3, k3, f3⟩ := near_pre H d D c' hD h3 n3.2
    have mp : memL (site H t c1 c2 c3, (getA p00 (PL (H + d)) b).2) (PL H) :=
      mem_cat_of blkP _ _ (sites H) (MemSite.mem_site H t c1 c2 c3 k0 k1 k2 k3)
        (mem_map_of (fun pl => (site H t c1 c2 c3, pl)) _ planes m.2)
    obtain ⟨i, hi, ei⟩ := getA_ex p00 _ _ mp
    obtain ⟨u, v1, v2, v3, pl, _, _, _, _, g1, g2⟩ := him i hi
    rw [ei] at g1
    have s := site_inj H _ _ _ _ _ _ _ _ (congrArg Prod.fst g1)
    have pe : (getA p00 (PL (H + d)) b).2 = pl := congrArg Prod.snd g1
    rw [← s.1, ← s.2.1, ← s.2.2.1, ← s.2.2.2, ← pe] at g2
    have g3 : getA p00 (PL (H + d)) (φ i) = getA p00 (PL (H + d)) b := by
      rw [g2]
      unfold eSite
      rw [f0, f1, f2, f3, ← es]
    exact absurd (getA_inj p00 (PL (H + d)) (nodup_PL (H + d)) _ _ (hr i hi) hb g3) (hne i hi)

/-! ## the ball -/

/-- the site with index coordinates 0 -/
def o4 (H : Nat) : Site := site H 0 0 0 0

theorem near_of_dT (H D : Nat) (z : Site) (hz : InBoxB H z) (h : dT H D z (o4 H)) : nearS H D z = true := by
  obtain ⟨t, c1, c2, c3, _, _, _, _, e⟩ := site_ex H z hz
  rw [e] at h ⊢
  rw [nearS_site, near_of_dc H D t h.1, near_of_dc H D c1 h.2.1, near_of_dc H D c2 h.2.2.1, near_of_dc H D c3 h.2.2.2]
  rfl

/-- **the touch ball around a support near the origin lies in the near mask** -/
theorem ball_near (H m k : Nat) (p : List Nat)
    (hp : ∀ a : Site × (Dir × Dir), InBoxB H a.1 → touch (vecT (nLinks H) (quadOf H a)) p = true → dT H (m + 2) a.1 (o4 H))
    (i : Nat) (hi : i < (PL H).length) (h : nthB (ball (fun r => touch r p) (PV H) k) i = true) :
    nthB (mN H (m + 2 * k)) i = true := by
  rw [PV_eq] at h
  have g := TorusFarS.ball_genS (fun p => vecT (nLinks H) (quadOf H p)) p00 (fun k a b => dT H k a.1 b.1)
    (fun k a => dT H (m + k) a.1 (o4 H)) (fun a => InBoxB H a.1) 2 p
    (fun k l a hkl h => dT_mono H _ _ _ _ (Nat.add_le_add_left hkl m) h)
    (fun k a b h1 h2 => by
      have t := dT_trans H _ _ _ _ _ h1 h2
      rw [show 2 + (m + k) = m + (2 + k) by lib_nat] at t
      exact t)
    (fun a b ha hb h => touch_dT H (nLinks H) a b ha hb h) hp (PL H) (fun a ha => mem_sites H a.1 (mem_PL H a ha).1) k i hi h
  rw [mN_at H _ i hi]
  exact near_of_dT H _ _ (mem_sites H _ (mem_PL H _ (getA_mem p00 (PL H) i hi)).1) g

/-- the support hypothesis for one plaquette -/
theorem start_one (H m : Nat) (q : Site × (Dir × Dir)) (hq : InBoxB H q.1) (hm : dT H m q.1 (o4 H))
    (a : Site × (Dir × Dir)) (ha : InBoxB H a.1) (h : touch (vecT (nLinks H) (quadOf H a)) (vecT (nLinks H) (quadOf H q)) = true) :
    dT H (m + 2) a.1 (o4 H) := by
  have t := dT_trans H _ _ _ _ _ (touch_dT H (nLinks H) a q ha hq h) hm
  rw [Nat.add_comm 2 m] at t
  exact t

/-- the support hypothesis for two plaquettes -/
theorem start_two (H m : Nat) (q q' : Site × (Dir × Dir)) (hq : InBoxB H q.1) (hq' : InBoxB H q'.1)
    (hm : dT H m q.1 (o4 H)) (hm' : dT H m q'.1 (o4 H)) (a : Site × (Dir × Dir)) (ha : InBoxB H a.1)
    (h : touch (vecT (nLinks H) (quadOf H a)) (GKS.zadd (vecT (nLinks H) (quadOf H q)) (vecT (nLinks H) (quadOf H q'))) = true) :
    dT H (m + 2) a.1 (o4 H) := by
  rw [TouchCount.touch_zadd] at h
  exact (or_t h).elim (start_one H m q hq hm a ha) (start_one H m q' hq' hm' a ha)

end NearMask

#print axioms NearMask.near_of_dc
#print axioms NearMask.near_emb
#print axioms NearMask.near_pre
#print axioms NearMask.mN_cut
#print axioms NearMask.mN_emb
#print axioms NearMask.mN_out
#print axioms NearMask.ball_near
#print axioms NearMask.start_two
