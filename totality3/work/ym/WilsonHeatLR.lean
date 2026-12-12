/-
  ym/WilsonHeatLR — T45, G78d′ piece: at a character n where the natural-number check
  T·K_n ≤ (n+1)·K_{n+1} holds for the heat list K = heatN a b E L (q = a/b), the truncated Wilson weight at any
  0 ≤ t ≤ T satisfies the LR cross inequality c_{n+1}·heat_n ≤ c_n·heat_{n+1} against the real heat list at q.
  Ingredients: WilsonHeatStart.cS_ratio, lr_from_ratio, HeatLadder.heat_scale. Lean 4 core only, no axioms.
-/
import ym.WilsonHeatStart
import ym.HeatLadder
import ym.CertWilson
import ym.WilsonGood

namespace WilsonHeatLR

open YMChain LinkIntegral SU2Char QBinom HeatPair SU2CharExp

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

/-- **Wilson start below the heat list at one large character** -/
theorem wl_heat_big (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t q : R) (ht0 : O.le K.zero t) (T : Nat)
    (htT : O.le t (cN K T)) (a b E L n Kk : Nat) (hb : 1 ≤ b) (hq : K.mul q (cN K b) = cN K a) (hnL : n + 1 < L)
    (hE : (n + 1) * (n + 1 + 2) ≤ E)
    (hN : T * HeatLadder.coN (HeatLadder.heatN a b E L) n ≤ (n + 1) * HeatLadder.coN (HeatLadder.heatN a b E L) (n + 1)) :
    O.le (K.mul (cS K O F t (n + 1) Kk) (co K (HeatDec.heat K q 0 L) n))
      (K.mul (cS K O F t n Kk) (co K (HeatDec.heat K q 0 L) (n + 1))) := by
  have hE0 : n * (n + 2) ≤ E :=
    Nat.le_trans (Nat.mul_le_mul (Nat.le_succ n) (Nat.succ_le_succ (Nat.succ_le_succ (Nat.le_succ n)))) hE
  have s0 := HeatLadder.heat_scale K q a b E L n hq (Nat.lt_trans (Nat.lt_succ_self n) hnL) hE0
  have s1 := HeatLadder.heat_scale K q a b E L (n + 1) hq hnL hE
  generalize HeatLadder.coN (HeatLadder.heatN a b E L) n = k0 at hN s0
  generalize HeatLadder.coN (HeatLadder.heatN a b E L) (n + 1) = k1 at hN s1
  have hc := WilsonGood.cS_nn K O F h1 h10 t ht0 n Kk
  have k0n := cN_nn K O h1 k0
  have hr := WilsonHeatStart.cS_ratio K O F h1 h10 t ht0 n Kk
  have hq' : O.le (K.mul t (cN K k0)) (K.mul (cN K (n + 1)) (cN K k1)) := by
    have a1 := O.mul_le_mul_right _ _ (cN K k0) htT k0n
    have a2 := cN_mono K O h1 _ _ hN
    rw [cN_mul K, cN_mul K] at a2
    exact O.le_trans _ _ _ a1 a2
  have lr := WilsonHeatStart.lr_from_ratio K O h1 h10 n t _ _ _ _ hc k0n hr hq'
  have pE := pos_of_ge_one K O h1 h10 (b ^ E) (HeatLadder.one_le_pow b hb E)
  refine O.pos_cancel _ _ (cN K (b ^ E)) pE.1 pE.2 ?_
  rw [← s0, ← s1] at lr
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ lr (TripleE.le_of_eq' K O _ _ ?_))
  · lib_ring
  · lib_ring

/-- **one t-cell**: the endpoint inequality c_{n+1}(t₊)·K_n ≤ c_n(t₋)·K_{n+1} gives the LR cross inequality at
  every t ∈ [t₋, t₊] (c monotone in t, K ≥ 0) -/
theorem wl_cell (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (tl th t K0 K1 : R) (htl : O.le K.zero tl)
    (h1t : O.le tl t) (h2t : O.le t th) (hK0 : O.le K.zero K0) (hK1 : O.le K.zero K1) (n Kk : Nat)
    (he : O.le (K.mul (cS K O F th (n + 1) Kk) K0) (K.mul (cS K O F tl n Kk) K1)) :
    O.le (K.mul (cS K O F t (n + 1) Kk) K0) (K.mul (cS K O F t n Kk) K1) := by
  have t0 : O.le K.zero t := O.le_trans _ _ _ htl h1t
  have a := O.mul_le_mul_right _ _ K0 (CertWilson.cS_mono K O F h1 h10 t th t0 h2t (n + 1) Kk) hK0
  have b := O.mul_le_mul_right _ _ K1 (CertWilson.cS_mono K O F h1 h10 tl t htl h1t n Kk) hK1
  exact O.le_trans _ _ _ a (O.le_trans _ _ _ he b)

/-- **one t-cell, natural-number form**: t ∈ [a1/b1, a2/b2], heat list Nat values k0, k1 (any common scale):
  Wn(a2,b2,n+1)·k0·Dn(b1,n) ≤ Wn(a1,b1,n)·k1·Dn(b2,n+1) gives c_{n+1}(t)·k0 ≤ c_n(t)·k1 -/
theorem wl_cell_nat (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t tl th : R) (htl : O.le K.zero tl)
    (h1t : O.le tl t) (h2t : O.le t th) (a1 b1 a2 b2 n Kk k0 k1 : Nat) (hb1 : 1 ≤ b1) (hb2 : 1 ≤ b2)
    (e1 : K.mul tl (cN K b1) = cN K a1) (e2 : K.mul th (cN K b2) = cN K a2)
    (hN : CertWilson.Wn a2 b2 (n + 1) Kk * k0 * CertWilson.Dn b1 n Kk ≤ CertWilson.Wn a1 b1 n Kk * k1 * CertWilson.Dn b2 (n + 1) Kk) :
    O.le (K.mul (cS K O F t (n + 1) Kk) (cN K k0)) (K.mul (cS K O F t n Kk) (cN K k1)) := by
  refine wl_cell K O F h1 h10 tl th t _ _ htl h1t h2t (cN_nn K O h1 k0) (cN_nn K O h1 k1) n Kk ?_
  have x1 := CertWilson.cS_exact K O F h1 h10 tl a1 b1 n e1 Kk
  have x2 := CertWilson.cS_exact K O F h1 h10 th a2 b2 (n + 1) e2 Kk
  have d1 : 1 ≤ CertWilson.Dn b1 n Kk := Nat.mul_le_mul (CertWilson.pow_ge b1 _ hb1) (CertWilson.fact_ge _)
  have d2 : 1 ≤ CertWilson.Dn b2 (n + 1) Kk := Nat.mul_le_mul (CertWilson.pow_ge b2 _ hb2) (CertWilson.fact_ge _)
  have p1 := pos_of_ge_one K O h1 h10 _ d1
  have p2 := pos_of_ge_one K O h1 h10 _ d2
  refine O.pos_cancel _ _ _ p1.1 p1.2 ?_
  refine O.pos_cancel _ _ _ p2.1 p2.2 ?_
  have le := cN_mono K O h1 _ _ hN
  rw [cN_mul K, cN_mul K, cN_mul K, cN_mul K, ← x1, ← x2] at le
  refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ le (TripleE.le_of_eq' K O _ _ ?_))
  · lib_ring
  · lib_ring

/-- the natural-number check of one t-cell [a1/b1, a2/b2] on all characters n < N (heat Nat list H) -/
def cellOK (a1 b1 a2 b2 Kk : Nat) (H : List Nat) : Nat → Bool
  | 0 => true
  | N + 1 => cellOK a1 b1 a2 b2 Kk H N &&
      Nat.ble (CertWilson.Wn a2 b2 (N + 1) Kk * HeatLadder.coN H N * CertWilson.Dn b1 N Kk)
        (CertWilson.Wn a1 b1 N Kk * HeatLadder.coN H (N + 1) * CertWilson.Dn b2 (N + 1) Kk)

theorem cellOK_le (a1 b1 a2 b2 Kk : Nat) (H : List Nat) : ∀ N, cellOK a1 b1 a2 b2 Kk H N = true → ∀ n, n < N →
    CertWilson.Wn a2 b2 (n + 1) Kk * HeatLadder.coN H n * CertWilson.Dn b1 n Kk
      ≤ CertWilson.Wn a1 b1 n Kk * HeatLadder.coN H (n + 1) * CertWilson.Dn b2 (n + 1) Kk
  | 0, _, n, hn => absurd hn (Nat.not_lt_zero n)
  | N + 1, h, n, hn => by
    have h' : cellOK a1 b1 a2 b2 Kk H N = true ∧ Nat.ble (CertWilson.Wn a2 b2 (N + 1) Kk * HeatLadder.coN H N * CertWilson.Dn b1 N Kk)
        (CertWilson.Wn a1 b1 N Kk * HeatLadder.coN H (N + 1) * CertWilson.Dn b2 (N + 1) Kk) = true := by
      change (cellOK a1 b1 a2 b2 Kk H N && _) = true at h
      cases hr : cellOK a1 b1 a2 b2 Kk H N with
      | false => rw [hr] at h; exact absurd h (by intro e; cases e)
      | true => rw [hr] at h; exact ⟨rfl, h⟩
    cases Nat.lt_or_ge n N with
    | inl hl => exact cellOK_le a1 b1 a2 b2 Kk H N h'.1 n hl
    | inr hg =>
      have e : n = N := Nat.le_antisymm (Nat.le_of_lt_succ hn) hg
      rw [e]
      exact Nat.le_of_ble_eq_true h'.2

/-- **one ratio of the normalised Wilson start**: if t ≤ T and T ≤ (n+1)·σ (as naturals over a common σ = a/b:
  T·b ≤ (n+1)·a), then wl_{n+1} ≤ σ·wl_n (every truncation, every length) -/
theorem wl_ratio_geo (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (t σ : R) (ht0 : O.le K.zero t) (htne : t ≠ K.zero)
    (T a b n : Nat) (hb : 1 ≤ b) (htT : O.le t (cN K T)) (hσ : K.mul σ (cN K b) = cN K a) (hN : T * b ≤ (n + 1) * a)
    (Kk L : Nat) :
    O.le (co K (WilsonCone.wl K O F t Kk L) (n + 1)) (K.mul σ (co K (WilsonCone.wl K O F t Kk L) n)) := by
  have c0 := WilsonGood.cS_nn K O F h1 h10 t ht0 0 (Kk + 1)
  have i0 := F.inv_pos _ c0 (WilsonGood.c_ne K O F h1 h10 t ht0 htne 0 Kk)
  -- (n+1)·c_{n+1} ≤ t·c_n ≤ T·c_n ≤ (n+1)σ·c_n, cancel n+1
  have r := WilsonHeatStart.cS_ratio K O F h1 h10 t ht0 n (Kk + 1)
  have cn := WilsonGood.cS_nn K O F h1 h10 t ht0 n (Kk + 1)
  have pb := pos_of_ge_one K O h1 h10 b hb
  have pn := pos_of_ge_one K O h1 h10 (n + 1) (Nat.le_add_left 1 n)
  have key : O.le (cS K O F t (n + 1) (Kk + 1)) (K.mul σ (cS K O F t n (Kk + 1))) := by
    refine O.pos_cancel _ _ _ pn.1 pn.2 ?_
    refine O.pos_cancel _ _ _ pb.1 pb.2 ?_
    have a1 := O.mul_le_mul_right _ _ (cN K b) r pb.1
    have a2 := O.mul_le_mul_right _ _ (K.mul (cS K O F t n (Kk + 1)) (cN K b)) htT (O.mul_nonneg _ _ cn pb.1)
    have a3 := cN_mono K O h1 _ _ hN
    rw [cN_mul K, cN_mul K] at a3
    have a4 := O.mul_le_mul_right _ _ (cS K O F t n (Kk + 1)) a3 cn
    refine O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ a1 (O.le_trans _ _ _
      (TripleE.le_of_eq' K O _ _ ?_) (O.le_trans _ _ _ a2 (O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ ?_)
        (O.le_trans _ _ _ a4 (TripleE.le_of_eq' K O _ _ ?_))))))
    · lib_ring
    · lib_ring
    · lib_ring
    · rw [← hσ]; lib_ring
  unfold WilsonCone.wl
  cases Nat.lt_or_ge (n + 1) L with
  | inl h =>
    rw [RatioStep.co_lmap K _ L 0 (n + 1) h, RatioStep.co_lmap K _ L 0 n (Nat.lt_of_succ_lt h), Nat.zero_add, Nat.zero_add]
    have w := O.mul_le_mul_right _ _ _ key i0
    exact O.le_trans _ _ _ w (TripleE.le_of_eq' K O _ _ (by lib_ring))
  | inr h =>
    rw [RatioStep.co_lmap_ge K _ L 0 (n + 1) h]
    have nn : O.le K.zero (co K (MigdalCone.lmap (fun n => K.mul (cS K O F t n (Kk + 1)) (F.inv (cS K O F t 0 (Kk + 1)))) 0 L) n) := by
      cases Nat.lt_or_ge n L with
      | inl h' => rw [RatioStep.co_lmap K _ L 0 n h', Nat.zero_add]; exact O.mul_nonneg _ _ cn i0
      | inr h' => rw [RatioStep.co_lmap_ge K _ L 0 n h']; exact O.le_refl _
    have σ0 : O.le K.zero σ := by
      refine O.pos_cancel _ _ _ pb.1 pb.2 ?_
      rw [hσ]
      exact O.le_trans _ _ _ (TripleE.le_of_eq' K O _ _ (by lib_ring)) (cN_nn K O h1 a)
    exact O.mul_nonneg _ _ σ0 nn

end WilsonHeatLR

#print axioms WilsonHeatLR.wl_heat_big
#print axioms WilsonHeatLR.wl_cell
#print axioms WilsonHeatLR.wl_cell_nat
#print axioms WilsonHeatLR.cellOK_le
#print axioms WilsonHeatLR.wl_ratio_geo
