/-
  lib/AFusion.lean — T46 shared library (G2612, for agent3 (SU(2) fusion, p = 1) / agent1 (Hecke algebra T_{p^a} T_{p^b})):
    ind, wt           wt p 0 r c = [c = r],  wt p (i+1) r c = [c = r + 2(i+1)] + p·wt p i r c
    wt_zero_above     c > r + 2i ⇒ wt = 0
    v_fusion          V_i V_{i+r} = Σ_{c ≤ r + 2i} wt(i, r, c) V_c         (Clebsch–Gordan with weights p^l)
    wt_at             wt(j + l, r, r + 2j) = p^l                         (triangle rule: the value)
    wt_odd            wt(i, r, r + 2j + 1) = 0                           (triangle rule: parity)
    wt_below          c < r ⇒ wt(i, r, c) = 0                            (triangle rule: |a − b| ≤ c)
  With a = i, b = i + r: the coefficient of V_c in V_a V_b is p^{(a+b−c)/2} exactly when |a − b| ≤ c ≤ a + b and
  a + b + c is even, and 0 otherwise (for SU(2), p = 1: χ_a χ_b = Σ χ_c over the triangle).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AHeckeRel
import lib.ASU2Exp

namespace LibAFusion
open LibInt LibAVPoly LibAWeil LibAHeckeRel LibASU2Exp

def ind (a b : Nat) : Int :=
  match Nat.beq a b with
  | true => 1
  | false => 0

theorem ind_self : ∀ a, ind a a = 1
  | 0 => rfl
  | a + 1 => ind_self a

theorem ind_ne {a b : Nat} (h : a ≠ b) : ind a b = 0 := by
  unfold ind
  cases hb : Nat.beq a b with
  | true => exact absurd (Nat.eq_of_beq_eq_true hb) h
  | false => rfl

def wt (p : Int) : Nat → Nat → Nat → Int
  | 0, r, c => ind c r
  | i + 1, r, c => ind c (r + 2 * (i + 1)) + p * wt p i r c

theorem lt_two (n : Nat) : n < n + 2 := Nat.lt_succ_of_lt (Nat.lt_succ_self n)

theorem ne_of_lt' {a b : Nat} (h : a < b) : b ≠ a := fun e => by rw [e] at h; exact Nat.lt_irrefl a h

theorem wt_zero_above (p : Int) : ∀ i r c, r + 2 * i < c → wt p i r c = 0
  | 0, r, c, h => ind_ne (ne_of_lt' h)
  | i + 1, r, c, h => by
    show ind c (r + 2 * (i + 1)) + p * wt p i r c = 0
    have h' : r + 2 * i < c := Nat.lt_trans (by rw [show r + 2 * (i + 1) = r + 2 * i + 2 by lib_nat]; exact lt_two _) h
    rw [ind_ne (ne_of_lt' h), wt_zero_above p i r c h']
    lib_int

theorem sr_ind_low (r : Nat) (g : Nat → Int) : ∀ N, N ≤ r → sr (fun c => ind c r * g c) N = 0
  | 0, _ => rfl
  | N + 1, h => by
    show sr (fun c => ind c r * g c) N + ind N r * g N = 0
    rw [sr_ind_low r g N (Nat.le_of_succ_le h), ind_ne (fun e => by rw [e] at h; exact Nat.lt_irrefl r h)]
    generalize g N = G; lib_int

theorem sr_ind (r : Nat) (g : Nat → Int) : sr (fun c => ind c r * g c) (r + 1) = g r := by
  show sr (fun c => ind c r * g c) r + ind r r * g r = g r
  rw [sr_ind_low r g r (Nat.le_refl r), ind_self]
  generalize g r = G; lib_int

theorem sr_ext_zero (f : Nat → Int) (N : Nat) (hz : ∀ c, N ≤ c → f c = 0) : ∀ k, sr f (N + k) = sr f N
  | 0 => rfl
  | k + 1 => by
    show sr f (N + k) + f (N + k) = sr f N
    rw [sr_ext_zero f N hz k, hz (N + k) (Nat.le_add_right N k)]
    generalize sr f N = S; lib_int

theorem h_fusion (t p : Int) : ∀ i r, H t p i r = sr (fun c => wt p i r c * V t p c) (r + 2 * i + 1)
  | 0, r => by
    show V t p r = sr (fun c => ind c r * V t p c) (r + 0 + 1)
    rw [show r + 0 = r from rfl, sr_ind]
  | i + 1, r => by
    show V t p (r + 2 * (i + 1)) + p * H t p i r = _
    rw [h_fusion t p i r]
    have e1 : ∀ c, wt p (i + 1) r c * V t p c = ind c (r + 2 * (i + 1)) * V t p c + p * (wt p i r c * V t p c) := fun c => by
      show (ind c (r + 2 * (i + 1)) + p * wt p i r c) * V t p c = _
      generalize ind c (r + 2 * (i + 1)) = A; generalize wt p i r c = B; generalize V t p c = C; lib_int
    rw [sr_congr _ _ e1, sr_add, sr_ind, ← sr_mul]
    have hz : ∀ c, r + 2 * i + 1 ≤ c → wt p i r c * V t p c = 0 := fun c hc => by
      rw [wt_zero_above p i r c hc]; generalize V t p c = C; lib_int
    have e2 : r + 2 * (i + 1) + 1 = (r + 2 * i + 1) + 2 := by lib_nat
    rw [e2, sr_ext_zero _ _ hz 2]

/-- **Clebsch–Gordan / Hecke fusion with weights.** -/
theorem v_fusion (t p : Int) (i r : Nat) :
    V t p i * V t p (i + r) = sr (fun c => wt p i r c * V t p c) (r + 2 * i + 1) := by
  rw [v_hecke, h_fusion]

theorem add_cancel_l : ∀ (r : Nat) {a b : Nat}, r + a = r + b → a = b
  | 0, a, b, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | r + 1, a, b, h => by
    rw [Nat.succ_add, Nat.succ_add] at h
    exact add_cancel_l r (Nat.succ.inj h)

theorem odd_ne_even : ∀ j i : Nat, 2 * j + 1 ≠ 2 * i
  | 0, 0, h => Nat.noConfusion h
  | 0, i + 1, h => by
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 by lib_nat] at h
    exact Nat.noConfusion (Nat.succ.inj h).symm
  | j + 1, 0, h => Nat.noConfusion h
  | j + 1, i + 1, h => by
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by lib_nat, show 2 * (i + 1) = 2 * i + 1 + 1 by lib_nat] at h
    exact odd_ne_even j i (Nat.succ.inj (Nat.succ.inj h))

/-- **Triangle rule: parity.** -/
theorem wt_odd (p : Int) : ∀ i r j, wt p i r (r + 2 * j + 1) = 0
  | 0, r, j => ind_ne (fun e => by
      have h : r + (2 * j + 1) = r + 0 := by rw [← Nat.add_assoc, e]; rfl
      exact Nat.noConfusion (add_cancel_l r h))
  | i + 1, r, j => by
    show ind (r + 2 * j + 1) (r + 2 * (i + 1)) + p * wt p i r (r + 2 * j + 1) = 0
    rw [wt_odd p i r j, ind_ne (fun e => by
      have h : r + (2 * j + 1) = r + 2 * (i + 1) := by rw [← Nat.add_assoc, e]
      exact odd_ne_even j (i + 1) (add_cancel_l r h))]
    lib_int

/-- **Triangle rule: below |a − b|.** -/
theorem wt_below (p : Int) : ∀ i r c, c < r → wt p i r c = 0
  | 0, r, c, h => ind_ne (fun e => by rw [e] at h; exact Nat.lt_irrefl r h)
  | i + 1, r, c, h => by
    show ind c (r + 2 * (i + 1)) + p * wt p i r c = 0
    rw [wt_below p i r c h, ind_ne (fun e => by
      rw [e] at h; exact Nat.lt_irrefl r (Nat.lt_of_le_of_lt (Nat.le_add_right r _) h))]
    lib_int

/-- **Triangle rule: the value p^l.** -/
theorem wt_at (p : Int) (r j : Nat) : ∀ l, wt p (j + l) r (r + 2 * j) = powZ p l
  | 0 => by
    cases j with
    | zero => show ind (r + 2 * 0) r = 1; exact ind_self r
    | succ j =>
      show ind (r + 2 * (j + 1)) (r + 2 * (j + 1)) + p * wt p j r (r + 2 * (j + 1)) = 1
      rw [ind_self, wt_zero_above p j r _ (by rw [show r + 2 * (j + 1) = r + 2 * j + 2 by lib_nat]; exact lt_two _)]
      lib_int
  | l + 1 => by
    show ind (r + 2 * j) (r + 2 * (j + l + 1)) + p * wt p (j + l) r (r + 2 * j) = p * powZ p l
    rw [wt_at p r j l, ind_ne (fun e => by
      have h := add_cancel_l r e
      rw [show 2 * (j + l + 1) = 2 * j + (2 * l + 1 + 1) by lib_nat] at h
      have h' : 2 * j + 0 = 2 * j + (2 * l + 1 + 1) := h
      exact Nat.noConfusion (add_cancel_l (2 * j) h'))]
    generalize powZ p l = P; lib_int

end LibAFusion

#print axioms LibAFusion.ind_self
#print axioms LibAFusion.ind_ne
#print axioms LibAFusion.wt_zero_above
#print axioms LibAFusion.sr_ind_low
#print axioms LibAFusion.sr_ind
#print axioms LibAFusion.sr_ext_zero
#print axioms LibAFusion.h_fusion
#print axioms LibAFusion.v_fusion
#print axioms LibAFusion.add_cancel_l
#print axioms LibAFusion.odd_ne_even
#print axioms LibAFusion.wt_odd
#print axioms LibAFusion.wt_below
#print axioms LibAFusion.wt_at

#print axioms LibAFusion.lt_two
#print axioms LibAFusion.ne_of_lt'
