/-
  ym/RatioStep — T45, G57 (uniform ratio class under one 4D Migdal step): for a normalised weight 1 :: a whose
  entries satisfy x_{k+1} ≤ σ x_k (x ≥ 0), the normalised product has ratio 2σ, and decimation raises a ratio τ to τ⁴;
  so one step MigdalCone.mk maps ratio σ to (4σ)⁴ = 256σ⁴. Lean 4 core only, no axioms.
-/
import ym.RatioClass
import ym.SecondRingStep
import ym.Lambert
import ym.UFlowAB

namespace RatioStep

open YMChain LinkIntegral SU2Char HeatPair MigdalCone

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) (F : OField.OF K O)

def RC (σ : R) (l : List R) : Prop := (∀ k, O.le K.zero (co K l k)) ∧ ∀ k, O.le (co K l (k + 1)) (K.mul σ (co K l k))

theorem mem_nn : ∀ (l : List R), (∀ k, O.le K.zero (co K l k)) → ∀ x, memL x l → O.le K.zero x
  | [], _, _, h => False.elim h
  | y :: l, h, x, hx => by
    cases hx with
    | inl e => rw [e]; exact h 0
    | inr hx => exact mem_nn l (fun k => h (k + 1)) x hx

theorem co_lmap (f : Nat → R) : ∀ L m n, n < L → co K (lmap f m L) n = f (m + n)
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | L + 1, m, 0, _ => rfl
  | L + 1, m, n + 1, h => by
    show co K (lmap f (m + 1) L) n = _
    rw [co_lmap f L (m + 1) n (Nat.lt_of_succ_lt_succ h), show m + 1 + n = m + (n + 1) by lib_nat]

theorem co_lmap_ge (f : Nat → R) : ∀ L m n, L ≤ n → co K (lmap f m L) n = K.zero
  | 0, _, _, _ => rfl
  | L + 1, m, 0, h => absurd h (Nat.not_succ_le_zero _)
  | L + 1, m, n + 1, h => co_lmap_ge f L (m + 1) n (Nat.le_of_succ_le_succ h)

/-- **product**: ratio σ for 1 :: a gives ratio 2σ for the normalised product -/
theorem nprod_ratio (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (σ : R) (hσ : O.le K.zero σ) (a : List R)
    (ha : RC K O σ (K.one :: a)) (L : Nat) : RC K O (K.add σ σ) (nprod K O F (K.one :: a) (K.one :: a) L) := by
  have hann := mem_nn K O _ ha.1
  have c0 := c0_ge_one K O h1 a a (fun x hx => hann x (Or.inr hx)) (fun x hx => hann x (Or.inr hx))
  have c0n : O.le K.zero (cgc K (K.one :: a) (K.one :: a) 0) := O.le_trans _ _ _ h1 c0
  have c0ne : cgc K (K.one :: a) (K.one :: a) 0 ≠ K.zero := fun e => by rw [e] at c0; exact h10 (O.le_antisymm _ _ c0 h1)
  have i0 := F.inv_pos _ c0n c0ne
  have Cn : ∀ n, O.le K.zero (cgc K (K.one :: a) (K.one :: a) n) := fun n => by
    rw [SecondRingStep.cgc_eq]; exact SecondRingA1.C_nn K O h1 _ ha.1 _ n
  have nn : ∀ n, O.le K.zero (co K (nprod K O F (K.one :: a) (K.one :: a) L) n) := fun n => by
    unfold nprod
    cases Nat.lt_or_ge n L with
    | inl h => rw [co_lmap K _ L 0 n h]; exact O.mul_nonneg _ _ (Cn _) i0
    | inr h => rw [co_lmap_ge K _ L 0 n h]; exact O.le_refl _
  refine ⟨nn, fun k => ?_⟩
  cases Nat.lt_or_ge (k + 1) L with
  | inr h =>
    unfold nprod; rw [co_lmap_ge K _ L 0 (k + 1) h]
    exact O.mul_nonneg _ _ (by
      have := O.add_le_add _ _ _ _ hσ hσ; rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this) (nn k)
  | inl h =>
    unfold nprod
    rw [co_lmap K _ L 0 (k + 1) h, co_lmap K _ L 0 k (Nat.lt_of_succ_lt h), Nat.zero_add, Nat.zero_add]
    have s := RatioClass.shift_sigma K O h1 (co K (K.one :: a)) ha.1 σ hσ ha.2 k (K.one :: a).length
    rw [← SecondRingStep.cgc_eq, ← SecondRingStep.cgc_eq] at s
    have := O.mul_le_mul_right _ _ _ s i0
    rw [show K.mul (K.mul (K.add σ σ) (cgc K (K.one :: a) (K.one :: a) k)) (F.inv (cgc K (K.one :: a) (K.one :: a) 0))
      = K.mul (K.add σ σ) (K.mul (cgc K (K.one :: a) (K.one :: a) k) (F.inv (cgc K (K.one :: a) (K.one :: a) 0))) by lib_ring] at this
    exact this

theorem co_decM : ∀ (l : List R) (m n : Nat),
    co K (decM K O F m l) n = K.mul (pwR K (co K l n) 4) (pwR K (F.inv (cN K (m + n + 1))) 3)
  | [], _, _ => by
    show K.zero = K.mul (pwR K K.zero 4) _
    show K.zero = K.mul (K.mul (K.mul (K.mul (K.mul K.one K.zero) K.zero) K.zero) K.zero) _; lib_ring
  | _ :: _, _, 0 => rfl
  | _ :: l, m, n + 1 => by
    show co K (decM K O F (m + 1) l) n = _
    rw [co_decM l (m + 1) n, show m + 1 + n + 1 = m + (n + 1) + 1 by lib_nat]; rfl

/-- **decimation**: ratio τ becomes τ⁴ -/
theorem decM_ratio (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (τ : R) (hτ : O.le K.zero τ) (l : List R)
    (hl : RC K O τ l) : RC K O (pwR K τ 4) (decM K O F 0 l) := by
  have nn := fun k => SU2CharExp.cN_nn K O h1 k
  have ipos : ∀ k, O.le K.zero (F.inv (cN K (k + 1))) := fun k => F.inv_pos _ (nn _) (GridQ.cN_pos K O h1 h10 k)
  refine ⟨fun k => ?_, fun k => ?_⟩
  · rw [co_decM]
    exact O.mul_nonneg _ _ (AreaLower.pw_nn K O _ (hl.1 k) h1 4) (AreaLower.pw_nn K O _ (by rw [Nat.zero_add]; exact ipos k) h1 3)
  · rw [co_decM, co_decM, Nat.zero_add, Nat.zero_add]
    have a := SU2Strong4D.pw_mono K O h1 _ _ (hl.1 (k + 1)) (hl.2 k) 4
    rw [GKS2.pwR_mul] at a
    have b := SU2Strong4D.pw_mono K O h1 _ _ (ipos (k + 1))
      (Lambert.inv_anti K O F _ _ (nn _) (GridQ.cN_pos K O h1 h10 k) (GridQ.cN_pos K O h1 h10 (k + 1))
        (SU2CharExp.cN_mono K O h1 (k + 1) (k + 1 + 1) (Nat.le_succ _))) 3
    have s1 := O.mul_le_mul_right _ _ _ a (AreaLower.pw_nn K O _ (ipos (k + 1)) h1 3)
    have s2 := O.mul_le_mul_right _ _ (K.mul (pwR K τ 4) (pwR K (co K l k) 4)) b
      (O.mul_nonneg _ _ (AreaLower.pw_nn K O τ hτ h1 4) (AreaLower.pw_nn K O _ (hl.1 k) h1 4))
    have t := O.le_trans _ _ _ s1 (by rw [K.mul_comm (K.mul (pwR K τ 4) (pwR K (co K l k) 4))]; exact s2)
    rw [show K.mul (pwR K (F.inv (cN K (k + 1))) 3) (K.mul (pwR K τ 4) (pwR K (co K l k) 4))
      = K.mul (pwR K τ 4) (K.mul (pwR K (co K l k) 4) (pwR K (F.inv (cN K (k + 1))) 3)) by lib_ring] at t
    exact t

/-- **one 4D Migdal step**: ratio σ for 1 :: a gives ratio (4σ)⁴ for mk L a -/
theorem mk_ratio (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (σ : R) (hσ : O.le K.zero σ) (a : List R)
    (ha : RC K O σ (K.one :: a)) (L : Nat) :
    RC K O (pwR K (K.add (K.add σ σ) (K.add σ σ)) 4) (mk K O F L a) := by
  have hann : ∀ x, memL x a → O.le K.zero x := fun x hx => mem_nn K O _ ha.1 x (Or.inr hx)
  have P := nprod_ratio K O F h1 h10 σ hσ a ha (L + 1)
  rw [nprod_head K O F h1 h10 a a hann hann L] at P
  have h2 : O.le K.zero (K.add σ σ) := by
    have := O.add_le_add _ _ _ _ hσ hσ; rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
  have P2 := nprod_ratio K O F h1 h10 _ h2 _ P (L + 1)
  have h4 : O.le K.zero (K.add (K.add σ σ) (K.add σ σ)) := by
    have := O.add_le_add _ _ _ _ h2 h2; rw [show K.add K.zero K.zero = K.zero by lib_ring] at this; exact this
  have D := decM_ratio K O F h1 h10 _ h4 _ P2
  unfold mk
  rw [nprod_head K O F h1 h10 a a hann hann L]
  exact D

theorem RC_mono (σ σ' : R) (hs : O.le σ σ') (l : List R) (h : RC K O σ l) : RC K O σ' l :=
  ⟨h.1, fun k => O.le_trans _ _ _ (h.2 k) (O.mul_le_mul_right _ _ _ hs (h.1 k))⟩

/-- σ ≤ h^{e+2} ⇒ (4σ)⁴ ≤ h^{4e}, with h + h = 1 -/
theorem four_pow (h1 : O.le K.zero K.one) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h) (σ : R)
    (hσ0 : O.le K.zero σ) (e : Nat) (hσ : O.le σ (pwR K h (e + 2))) :
    O.le (pwR K (K.add (K.add σ σ) (K.add σ σ)) 4) (pwR K h (4 * e)) := by
  have a : O.le (K.add (K.add σ σ) (K.add σ σ)) (pwR K h e) := by
    have t := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ hσ hσ) (O.add_le_add _ _ _ _ hσ hσ)
    have e2 : pwR K h (e + 2) = K.mul (pwR K h e) (K.mul h h) := by
      rw [GKS.pwR_add]; show K.mul _ (K.mul (K.mul K.one h) h) = _; lib_ring
    rw [e2, show K.add (K.add (K.mul (pwR K h e) (K.mul h h)) (K.mul (pwR K h e) (K.mul h h)))
        (K.add (K.mul (pwR K h e) (K.mul h h)) (K.mul (pwR K h e) (K.mul h h)))
      = K.mul (pwR K h e) (K.mul (K.add h h) (K.add h h)) by lib_ring, hh, K.one_mul,
      show K.mul (pwR K h e) K.one = pwR K h e by lib_ring] at t
    exact t
  have s4 : O.le K.zero (K.add (K.add σ σ) (K.add σ σ)) := by
    have := O.add_le_add _ _ _ _ (O.add_le_add _ _ _ _ hσ0 hσ0) (O.add_le_add _ _ _ _ hσ0 hσ0)
    rw [show K.add (K.add K.zero K.zero) (K.add K.zero K.zero) = K.zero by lib_ring] at this; exact this
  have := SU2Strong4D.pw_mono K O h1 _ _ s4 a 4
  rw [Migdal.pw_pw, Nat.mul_comm] at this
  exact this

/-- iterates keep a ratio bound -/
theorem iter_ratio (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (L : Nat) :
    ∀ (k : Nat) (a : List R) (σ : Nat → R), (∀ i, O.le K.zero (σ i)) →
      (∀ i, O.le (pwR K (K.add (K.add (σ i) (σ i)) (K.add (σ i) (σ i))) 4) (σ (i + 1))) →
      RC K O (σ 0) (K.one :: a) → RC K O (σ k) (K.one :: mkIt K O F L a k)
  | 0, _, _, _, _, ha => ha
  | k + 1, a, σ, hσ, hstep, ha => by
    have ih := iter_ratio h1 h10 L k a σ hσ hstep ha
    have m := mk_ratio K O F h1 h10 (σ k) (hσ k) _ ih L
    have hb : ∀ x, memL x (mkIt K O F L a k) → O.le K.zero x := fun x hx => mem_nn K O _ ih.1 x (Or.inr hx)
    rw [mk_head_nn K O F h1 h10 _ hb L] at m
    exact RC_mono K O _ _ (hstep k) _ m

theorem bd_co (r : R) : ∀ (l : List R) (m : Nat),
    (∀ n, O.le K.zero (co K l n) ∧ O.le (co K l n) (K.mul (cN K (m + n + 1)) (pwR K r (4 * (m + n))))) → ConeBound.Bd K O r m l
  | [], _, _ => trivial
  | _ :: l, m, h => ⟨h 0, bd_co r l (m + 1) (fun n => by
      have := h (n + 1); rw [show m + (n + 1) = m + 1 + n by lib_nat] at this; exact this)⟩

theorem co_pow (σ : R) (hσ : O.le K.zero σ) (a : List R) (ha : RC K O σ (K.one :: a)) :
    ∀ n, O.le (co K (K.one :: a) n) (pwR K σ n)
  | 0 => O.le_refl _
  | n + 1 => by
    have a1 := ha.2 n
    have a2 := O.mul_le_mul_right _ _ σ (co_pow σ hσ a ha n) hσ
    rw [K.mul_comm] at a2
    exact O.le_trans _ _ _ a1 a2

/-- **into the cone**: ratio σ ≤ r⁴ gives Bd r -/
theorem RC_bd (h1 : O.le K.zero K.one) (σ r : R) (hσ : O.le K.zero σ) (hr : O.le K.zero r) (hsr : O.le σ (pwR K r 4))
    (a : List R) (ha : RC K O σ (K.one :: a)) : ConeBound.Bd K O r 0 (K.one :: a) := by
  apply bd_co K O r _ 0
  intro n
  refine ⟨ha.1 n, ?_⟩
  have p1 := co_pow K O σ hσ a ha n
  have p2 := SU2Strong4D.pw_mono K O h1 _ _ hσ hsr n
  rw [Migdal.pw_pw] at p2
  have p3 := O.mul_le_mul_right _ _ (pwR K r (4 * n)) (SU2CharExp.cN_mono K O h1 1 (0 + n + 1)
    (by rw [Nat.zero_add]; exact Nat.succ_le_succ (Nat.zero_le n))) (AreaLower.pw_nn K O r hr h1 _)
  rw [SU2CharExp.cN_one, K.one_mul] at p3
  rw [Nat.zero_add]
  rw [Nat.zero_add] at p3
  exact O.le_trans _ _ _ p1 (O.le_trans _ _ _ p2 p3)

/-- the heat weight 1 :: (heat q 1 L) has ratio 2q³ -/
theorem heat_RC (h1 : O.le K.zero K.one) (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) (L : Nat) :
    RC K O (K.mul (cN K 2) (pwR K q 3)) (K.one :: HeatDec.heat K q 1 L) := by
  have nn := fun k => SU2CharExp.cN_nn K O h1 k
  have hn : ∀ k, O.le K.zero (co K (HeatDec.heat K q 1 L) k) := fun k => by
    cases Nat.lt_or_ge k L with
    | inl h => rw [SecondRing.co_heat K q L 1 k h]; exact O.mul_nonneg _ _ (nn _) (AreaLower.pw_nn K O q hq0 h1 _)
    | inr h => rw [UFlowAB.co_ge K _ k (by rw [SecondRing.len_heat]; exact h)]; exact O.le_refl _
  have σn : O.le K.zero (K.mul (cN K 2) (pwR K q 3)) := O.mul_nonneg _ _ (nn 2) (AreaLower.pw_nn K O q hq0 h1 3)
  refine ⟨fun k => ?_, fun k => ?_⟩
  · cases k with
    | zero => exact h1
    | succ k => exact hn k
  · cases k with
    | zero =>
      show O.le (co K (HeatDec.heat K q 1 L) 0) (K.mul (K.mul (cN K 2) (pwR K q 3)) K.one)
      cases Nat.lt_or_ge 0 L with
      | inl h =>
        rw [SecondRing.co_heat K q L 1 0 h]
        rw [show K.mul (K.mul (cN K 2) (pwR K q 3)) K.one = K.mul (cN K (1 + 0 + 1)) (pwR K q ((1 + 0) * (1 + 0 + 2))) by
          show _ = K.mul (cN K 2) (pwR K q 3); lib_ring]
        exact O.le_refl _
      | inr h =>
        rw [UFlowAB.co_ge K _ 0 (by rw [SecondRing.len_heat]; exact h)]
        exact O.mul_nonneg _ _ σn h1
    | succ k =>
      show O.le (co K (HeatDec.heat K q 1 L) (k + 1)) (K.mul (K.mul (cN K 2) (pwR K q 3)) (co K (HeatDec.heat K q 1 L) k))
      cases Nat.lt_or_ge (k + 1) L with
      | inr h =>
        rw [UFlowAB.co_ge K _ (k + 1) (by rw [SecondRing.len_heat]; exact h)]
        exact O.mul_nonneg _ _ σn (hn k)
      | inl h =>
        rw [SecondRing.co_heat K q L 1 (k + 1) h, SecondRing.co_heat K q L 1 k (Nat.lt_of_succ_lt h),
          show (1 + (k + 1)) * (1 + (k + 1) + 2) = (1 + k) * (1 + k + 2) + (3 + 2 * (k + 1)) by lib_nat,
          GKS.pwR_add]
        have pa := SmallQ.pw_anti K O h1 q hq0 hq1 3 (2 * (k + 1))
        have m := SU2CharExp.cN_mono K O h1 (1 + (k + 1) + 1) (2 * (1 + k + 1)) (by
          rw [show 2 * (1 + k + 1) = (1 + (k + 1) + 1) + (k + 1) by lib_nat]; exact Nat.le_add_right _ _)
        rw [SU2CharExp.cN_mul] at m
        generalize hP : pwR K q ((1 + k) * (1 + k + 2)) = P
        have P0 : O.le K.zero P := hP ▸ AreaLower.pw_nn K O q hq0 h1 _
        have s1 := O.mul_le_mul_right _ _ (K.mul (cN K (1 + (k + 1) + 1)) P) pa (O.mul_nonneg _ _ (nn _) P0)
        have s2 := O.mul_le_mul_right _ _ (K.mul P (pwR K q 3)) m (O.mul_nonneg _ _ P0 (AreaLower.pw_nn K O q hq0 h1 3))
        rw [show K.mul (pwR K q (3 + 2 * (k + 1))) (K.mul (cN K (1 + (k + 1) + 1)) P)
            = K.mul (cN K (1 + (k + 1) + 1)) (K.mul P (pwR K q (3 + 2 * (k + 1)))) by lib_ring,
          show K.mul (pwR K q 3) (K.mul (cN K (1 + (k + 1) + 1)) P) = K.mul (cN K (1 + (k + 1) + 1)) (K.mul P (pwR K q 3)) by lib_ring] at s1
        rw [show K.mul (K.mul (cN K 2) (cN K (1 + k + 1))) (K.mul P (pwR K q 3))
          = K.mul (K.mul (cN K 2) (pwR K q 3)) (K.mul (cN K (1 + k + 1)) P) by lib_ring] at s2
        exact O.le_trans _ _ _ s1 s2

theorem mkIt_add (L : Nat) (a : List R) (j : Nat) : ∀ k, mkIt K O F L a (k + j) = mkIt K O F L (mkIt K O F L a j) k
  | 0 => by rw [Nat.zero_add]; rfl
  | k + 1 => by
    rw [show k + 1 + j = (k + j) + 1 by lib_nat]
    show (mk K O F L (mkIt K O F L a (k + j))).tail = (mk K O F L (mkIt K O F L (mkIt K O F L a j) k)).tail
    rw [mkIt_add L a j k]

def sig (q h : R) : Nat → R
  | 0 => K.mul (cN K 2) (pwR K q 3)
  | 1 => pwR K h 4
  | 2 => pwR K h 8
  | 3 => pwR K h 24
  | _ + 4 => pwR K h 88

/-- **G57: heat weights with 16q³ ≤ 1 (Q ≤ 0.63) enter the strong-coupling cone Cone(2⁻⁸) after four 4D Migdal
    steps and stay there forever.** -/
theorem heat_cone (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (q : R) (hq0 : O.le K.zero q) (hq1 : O.le q K.one) (hq : O.le (K.mul (cN K 2) (pwR K q 3)) (pwR K h 3)) (L L' : Nat) :
    ∀ k, ConeBound.Bd K O (pwR K h 8) 0 (K.one :: mkIt K O F L (HeatDec.heat K q 1 L') (k + 4)) := by
  have hle : O.le h K.one := by
    have := O.add_le_add _ _ _ _ (O.le_refl h) h0; rw [show K.add h K.zero = h by lib_ring, hh] at this; exact this
  have pn := AreaLower.pw_nn K O h h0 h1
  have sn : ∀ i, O.le K.zero (sig K q h i) := fun i => by
    match i with
    | 0 => exact O.mul_nonneg _ _ (SU2CharExp.cN_nn K O h1 2) (AreaLower.pw_nn K O q hq0 h1 3)
    | 1 => exact pn 4
    | 2 => exact pn 8
    | 3 => exact pn 24
    | _ + 4 => exact pn 88
  have st : ∀ i, O.le (pwR K (K.add (K.add (sig K q h i) (sig K q h i)) (K.add (sig K q h i) (sig K q h i))) 4) (sig K q h (i + 1)) := by
    intro i
    match i with
    | 0 => exact four_pow K O h1 h hh h0 _ (sn 0) 1 hq
    | 1 => exact four_pow K O h1 h hh h0 _ (sn 1) 2 (O.le_refl _)
    | 2 => exact four_pow K O h1 h hh h0 _ (sn 2) 6 (O.le_refl _)
    | 3 => exact four_pow K O h1 h hh h0 _ (sn 3) 22 (O.le_refl _)
    | i + 4 => exact O.le_trans _ _ _ (four_pow K O h1 h hh h0 _ (sn (i + 4)) 86 (O.le_refl _)) (by show O.le (pwR K h (4 * 86)) (pwR K h 88); rw [show 4 * 86 = 88 + 256 from rfl]; exact SmallQ.pw_anti K O h1 h h0 hle 88 256)
  have r4 := iter_ratio K O F h1 h10 L 4 (HeatDec.heat K q 1 L') (sig K q h) sn st (heat_RC K O h1 q hq0 hq1 L')
  have bd4 := RC_bd K O h1 (sig K q h 4) (pwR K h 8) (sn 4) (pn 8) (by
    show O.le (pwR K h 88) (pwR K (pwR K h 8) 4)
    rw [Migdal.pw_pw]; exact SmallQ.pw_anti K O h1 h h0 hle 32 56) _ r4
  intro k
  rw [mkIt_add K O F L _ 4 k]
  exact mk_forever K O F h1 h10 h hh h0 _ bd4 L k

def sigG (σ0 h : R) : Nat → R
  | 0 => σ0
  | 1 => pwR K h 4
  | 2 => pwR K h 8
  | 3 => pwR K h 24
  | _ + 4 => pwR K h 88

/-- **any** normalised weight 1 :: a with ratio σ₀ ≤ 1/8 enters Cone(2⁻⁸) after four steps and stays there -/
theorem rc_cone (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h : R) (hh : K.add h h = K.one) (h0 : O.le K.zero h)
    (σ0 : R) (hs0 : O.le K.zero σ0) (hs : O.le σ0 (pwR K h 3)) (a : List R) (ha : RC K O σ0 (K.one :: a)) (L : Nat) :
    ∀ k, ConeBound.Bd K O (pwR K h 8) 0 (K.one :: mkIt K O F L a (k + 4)) := by
  have hle : O.le h K.one := by
    have := O.add_le_add _ _ _ _ (O.le_refl h) h0; rw [show K.add h K.zero = h by lib_ring, hh] at this; exact this
  have pn := AreaLower.pw_nn K O h h0 h1
  have sn : ∀ i, O.le K.zero (sigG K σ0 h i) := fun i => by
    match i with
    | 0 => exact hs0
    | 1 => exact pn 4
    | 2 => exact pn 8
    | 3 => exact pn 24
    | _ + 4 => exact pn 88
  have st : ∀ i, O.le (pwR K (K.add (K.add (sigG K σ0 h i) (sigG K σ0 h i)) (K.add (sigG K σ0 h i) (sigG K σ0 h i))) 4) (sigG K σ0 h (i + 1)) := by
    intro i
    match i with
    | 0 => exact four_pow K O h1 h hh h0 _ (sn 0) 1 hs
    | 1 => exact four_pow K O h1 h hh h0 _ (sn 1) 2 (O.le_refl _)
    | 2 => exact four_pow K O h1 h hh h0 _ (sn 2) 6 (O.le_refl _)
    | 3 => exact four_pow K O h1 h hh h0 _ (sn 3) 22 (O.le_refl _)
    | i + 4 => exact O.le_trans _ _ _ (four_pow K O h1 h hh h0 _ (sn (i + 4)) 86 (O.le_refl _)) (by show O.le (pwR K h (4 * 86)) (pwR K h 88); rw [show 4 * 86 = 88 + 256 from rfl]; exact SmallQ.pw_anti K O h1 h h0 hle 88 256)
  have r4 := iter_ratio K O F h1 h10 L 4 a (sigG K σ0 h) sn st ha
  have bd4 := RC_bd K O h1 (sigG K σ0 h 4) (pwR K h 8) (sn 4) (pn 8) (by
    show O.le (pwR K h 88) (pwR K (pwR K h 8) 4)
    rw [Migdal.pw_pw]; exact SmallQ.pw_anti K O h1 h h0 hle 32 56) _ r4
  intro k
  rw [mkIt_add K O F L _ 4 k]
  exact mk_forever K O F h1 h10 h hh h0 _ bd4 L k

end RatioStep

#print axioms RatioStep.mem_nn
#print axioms RatioStep.co_lmap
#print axioms RatioStep.co_lmap_ge
#print axioms RatioStep.nprod_ratio
#print axioms RatioStep.co_decM
#print axioms RatioStep.decM_ratio
#print axioms RatioStep.mk_ratio
#print axioms RatioStep.RC_mono
#print axioms RatioStep.four_pow
#print axioms RatioStep.iter_ratio
#print axioms RatioStep.bd_co
#print axioms RatioStep.co_pow
#print axioms RatioStep.RC_bd
#print axioms RatioStep.heat_RC
#print axioms RatioStep.mkIt_add
#print axioms RatioStep.heat_cone
#print axioms RatioStep.rc_cone
