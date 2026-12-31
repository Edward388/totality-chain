/-
  lib/acc/AccW5Mask.lean — T46 shared library (P vs NP cell 5' round 1708, wires-to-gates reduction: free layers of a
  width-5 instance). Layers outside a free mask that are the identity graph do not change reachability (rch_mask, via
  orN_pick), and the free layers packed in order form a smaller width-5 instance with the same reachability bits
  (pack_rch, w5_mask). So fixing the non-free layers of a W5L input to the identity leaves W5L on cntF mask N layers:
  the restriction step of LibAccW60Pow.wires_to_gates stays inside the W5L family.
    orN_none, orN_pick, rchM, IdOff, rch_mask, ext, cntF, pack, sub_left', ed_ext_lt, ed_ext_eq, rch_congr, pack_rch,
    w5_mask
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccW5Reach

namespace LibAccW5Mask
set_option autoImplicit false
open LibAccW5Reach (orN ed rch orN_congr)

theorem orN_none (g : Nat → Bool) : ∀ k, (∀ c, c < k → g c = false) → orN g k = false
  | 0, _ => rfl
  | k + 1, h => by
    show (orN g k || g k) = false
    rw [orN_none g k (fun c hc => h c (Nat.lt_succ_of_lt hc)), h k (Nat.lt_succ_self k)]; rfl

theorem beq_ne {c b : Nat} (h : c ≠ b) : Nat.beq c b = false := by
  cases e : Nat.beq c b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

theorem beq_self : ∀ k, Nat.beq k k = true
  | 0 => rfl
  | k + 1 => beq_self k

theorem orN_pick (f : Nat → Bool) (b : Nat) : ∀ k, b < k → orN (fun c => f c && Nat.beq c b) k = f b
  | 0, h => absurd h (Nat.not_lt_zero b)
  | k + 1, h => by
    show (orN (fun c => f c && Nat.beq c b) k || (f k && Nat.beq k b)) = f b
    cases Nat.lt_or_ge b k with
    | inl hl =>
      rw [orN_pick f b k hl, beq_ne (fun e => Nat.lt_irrefl b (by rw [e] at hl; exact hl))]
      cases f b <;> cases f k <;> rfl
    | inr hge =>
      have hb : b = k := Nat.le_antisymm (Nat.le_of_lt_succ h) hge
      rw [orN_none _ k (fun c hc => by
        show (f c && Nat.beq c b) = false
        rw [beq_ne (fun e => Nat.lt_irrefl c (by rw [hb] at e; rw [← e] at hc; exact hc))]
        cases f c <;> rfl)]
      rw [hb]
      have : Nat.beq k k = true := beq_self k
      rw [this]
      cases f k <;> rfl

/-- reachability where non-free layers are skipped. -/
def rchM (x : Nat → Bool) (mask : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, a, b => Nat.beq a b
  | N + 1, a, b => cond (mask N) (orN (fun c => rchM x mask N a c && ed x N c b) 5) (rchM x mask N a b)

/-- every non-free layer below N is the identity graph. -/
def IdOff (x : Nat → Bool) (mask : Nat → Bool) (N : Nat) : Prop :=
  ∀ l, l < N → mask l = false → ∀ c b, c < 5 → b < 5 → ed x l c b = Nat.beq c b

theorem rch_mask (x : Nat → Bool) (mask : Nat → Bool) : ∀ N, IdOff x mask N → ∀ a b, b < 5 →
    rch x N a b = rchM x mask N a b
  | 0, _, _, _, _ => rfl
  | N + 1, hI, a, b, hb => by
    have hI' : IdOff x mask N := fun l hl => hI l (Nat.lt_succ_of_lt hl)
    show orN (fun c => rch x N a c && ed x N c b) 5 =
      cond (mask N) (orN (fun c => rchM x mask N a c && ed x N c b) 5) (rchM x mask N a b)
    cases e : mask N with
    | true =>
      exact orN_congr _ _ 5 (fun c hc => by rw [rch_mask x mask N hI' a c hc])
    | false =>
      show orN (fun c => rch x N a c && ed x N c b) 5 = rchM x mask N a b
      rw [orN_congr _ (fun c => rch x N a c && Nat.beq c b) 5
        (fun c hc => by rw [hI N (Nat.lt_succ_self N) e c b hc hb]), orN_pick _ b 5 hb]
      exact rch_mask x mask N hI' a b hb

/-- y with layer k replaced by L. -/
def ext (y : Nat → Bool) (k : Nat) (L : Nat → Bool) : Nat → Bool :=
  fun t => cond (Nat.ble (25 * k) t && Nat.blt t (25 * k + 25)) (L (t - 25 * k)) (y t)

def cntF (mask : Nat → Bool) : Nat → Nat
  | 0 => 0
  | N + 1 => cntF mask N + cond (mask N) 1 0

/-- the free layers packed in order. -/
def pack (x : Nat → Bool) (mask : Nat → Bool) : Nat → Nat → Bool
  | 0 => fun _ => false
  | N + 1 => cond (mask N) (ext (pack x mask N) (cntF mask N) (fun i => x (25 * N + i))) (pack x mask N)

theorem sub_left' : ∀ (a b : Nat), a + b - a = b
  | 0, b => Nat.zero_add b
  | a + 1, b => by rw [Nat.succ_add, Nat.succ_sub_succ]; exact sub_left' a b

theorem lt25' (c b : Nat) (hc : c < 5) (hb : b < 5) : 5 * c + b < 25 :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb (5 * c)) (Nat.mul_le_mul_left 5 hc)

theorem ed_ext_lt (y L : Nat → Bool) (k l c b : Nat) (hl : l < k) (hc : c < 5) (hb : b < 5) :
    ed (ext y k L) l c b = ed y l c b := by
  show cond (Nat.ble (25 * k) (25 * l + 5 * c + b) && Nat.blt (25 * l + 5 * c + b) (25 * k + 25)) _ _ = _
  have h1 : 25 * l + 5 * c + b < 25 * k := by
    rw [Nat.add_assoc]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (lt25' c b hc hb) (25 * l))
      (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left 25 hl)
  have h2 : Nat.ble (25 * k) (25 * l + 5 * c + b) = false := by
    cases e : Nat.ble (25 * k) (25 * l + 5 * c + b) with
    | false => rfl
    | true => exact absurd (Nat.lt_of_le_of_lt (Nat.le_of_ble_eq_true e) h1) (Nat.lt_irrefl _)
  rw [h2]; rfl

theorem ed_ext_eq (y L : Nat → Bool) (k c b : Nat) (hc : c < 5) (hb : b < 5) :
    ed (ext y k L) k c b = L (5 * c + b) := by
  show cond (Nat.ble (25 * k) (25 * k + 5 * c + b) && Nat.blt (25 * k + 5 * c + b) (25 * k + 25))
    (L (25 * k + 5 * c + b - 25 * k)) _ = _
  rw [Nat.add_assoc, Nat.ble_eq_true_of_le (Nat.le_add_right _ _)]
  have h3 : Nat.blt (25 * k + (5 * c + b)) (25 * k + 25) = true :=
    Nat.ble_eq_true_of_le (Nat.add_lt_add_left (lt25' c b hc hb) (25 * k))
  rw [h3, sub_left']; rfl

theorem rch_congr (y y' : Nat → Bool) : ∀ n, (∀ l c b, l < n → c < 5 → b < 5 → ed y l c b = ed y' l c b) →
    ∀ a b, b < 5 → rch y n a b = rch y' n a b
  | 0, _, _, _, _ => rfl
  | n + 1, h, a, b, hb => by
    show orN (fun c => rch y n a c && ed y n c b) 5 = orN (fun c => rch y' n a c && ed y' n c b) 5
    exact orN_congr _ _ 5 (fun c hc => by
      rw [rch_congr y y' n (fun l c' b' hl => h l c' b' (Nat.lt_succ_of_lt hl)) a c hc,
        h n c b (Nat.lt_succ_self n) hc hb])

theorem pack_rch (x : Nat → Bool) (mask : Nat → Bool) : ∀ N a b, b < 5 →
    rch (pack x mask N) (cntF mask N) a b = rchM x mask N a b
  | 0, _, _, _ => rfl
  | N + 1, a, b, hb => by
    cases e : mask N with
    | false =>
      have hp : pack x mask (N + 1) = pack x mask N := by
        show cond (mask N) _ _ = _; rw [e]; rfl
      have hc : cntF mask (N + 1) = cntF mask N := by
        show cntF mask N + cond (mask N) 1 0 = _; rw [e]; rfl
      have hr : rchM x mask (N + 1) a b = rchM x mask N a b := by
        show cond (mask N) _ _ = _; rw [e]; rfl
      rw [hp, hc, hr]; exact pack_rch x mask N a b hb
    | true =>
      have hp : pack x mask (N + 1) = ext (pack x mask N) (cntF mask N) (fun i => x (25 * N + i)) := by
        show cond (mask N) _ _ = _; rw [e]; rfl
      have hc : cntF mask (N + 1) = cntF mask N + 1 := by
        show cntF mask N + cond (mask N) 1 0 = _; rw [e]; rfl
      have hr : rchM x mask (N + 1) a b = orN (fun c => rchM x mask N a c && ed x N c b) 5 := by
        show cond (mask N) _ _ = _; rw [e]; rfl
      rw [hp, hc, hr]
      show orN (fun c => rch (ext (pack x mask N) (cntF mask N) (fun i => x (25 * N + i))) (cntF mask N) a c &&
          ed (ext (pack x mask N) (cntF mask N) (fun i => x (25 * N + i))) (cntF mask N) c b) 5 = _
      exact orN_congr _ _ 5 (fun c hc' => by
        rw [rch_congr _ (pack x mask N) (cntF mask N)
            (fun l c2 b2 hl hc2 hb2 => ed_ext_lt _ _ _ l c2 b2 hl hc2 hb2) a c hc',
          pack_rch x mask N a c hc', ed_ext_eq _ _ _ c b hc' hb]
        show (rchM x mask N a c && x (25 * N + (5 * c + b))) = (rchM x mask N a c && x (25 * N + 5 * c + b))
        rw [Nat.add_assoc])

/-- **identity layers outside the mask**: W5L on N layers equals W5L on the packed free layers. -/
theorem w5_mask (x : Nat → Bool) (mask : Nat → Bool) (N : Nat) (hI : IdOff x mask N) (a b : Nat) (hb : b < 5) :
    rch x N a b = rch (pack x mask N) (cntF mask N) a b := by
  rw [rch_mask x mask N hI a b hb, pack_rch x mask N a b hb]

end LibAccW5Mask

#print axioms LibAccW5Mask.orN_none
#print axioms LibAccW5Mask.beq_ne
#print axioms LibAccW5Mask.beq_self
#print axioms LibAccW5Mask.orN_pick
#print axioms LibAccW5Mask.rch_mask
#print axioms LibAccW5Mask.sub_left'
#print axioms LibAccW5Mask.lt25'
#print axioms LibAccW5Mask.ed_ext_lt
#print axioms LibAccW5Mask.ed_ext_eq
#print axioms LibAccW5Mask.rch_congr
#print axioms LibAccW5Mask.pack_rch
#print axioms LibAccW5Mask.w5_mask
