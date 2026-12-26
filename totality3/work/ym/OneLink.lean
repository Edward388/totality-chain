/-
  ym/OneLink — T45C, UV2 step (b): in the product Haar integral over the links of a box, a polynomial in the entries of one link
  integrates to its Haar integral over the group, for every gauge group G with a Haar integral h.
    atLink        the value of link l of a configuration
    up            a polynomial in the entries of one matrix, placed on the link l
    ev_up         its value is the value of p at the link l
    int_link      **∫ F = h(p) when F is the polynomial p of the link l**
    int_up        **∫ up l p = h(p)**
  Lean 4 core only, no axioms.
-/
import ym.HaarGenE

namespace OneLink

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.PartH HaarGenP HaarGenI HaarGenE Indep

/-- the value of link l -/
def atLink : List (Nat → Q) → Nat → Nat → Q
  | [], _, _ => oneQ
  | σ :: _, 0, v => σ v
  | _ :: c, l + 1, v => atLink c l v

/-- the value of a link that may be missing -/
def optV : Option (Nat → Q) → Nat → Q
  | none => fun _ => oneQ
  | some σ => σ

theorem at_opt : ∀ (l : Nat) (c : List (Nat → Q)), atLink c l = optV (getO c l)
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, _ :: _ => rfl
  | l + 1, _ :: c => at_opt l c

theorem at_of (l : Nat) (c c' : List (Nat → Q)) (e : getO c l = getO c' l) : atLink c l = atLink c' l := by
  rw [at_opt, at_opt, e]

theorem blt_add (B u : Nat) : Nat.blt (u + B) B = false := by
  cases e : Nat.blt (u + B) B with
  | false => rfl
  | true =>
    have h : u + B + 1 ≤ B := Nat.le_of_ble_eq_true e
    exact absurd (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_left B u)) h) (Nat.not_succ_le_self _)

theorem val_at (B v : Nat) (hv : Nat.blt v B = true) : ∀ (l : Nat) (c : List (Nat → Q)), valOf B c (l * B + v) = atLink c l v
  | _, [] => rfl
  | 0, σ :: c => by
    rw [Nat.zero_mul, Nat.zero_add]
    show cond (Nat.blt v B) (σ v) _ = σ v
    rw [hv]
    rfl
  | l + 1, σ :: c => by
    rw [show (l + 1) * B + v = l * B + v + B by lib_nat]
    show cond (Nat.blt (l * B + v + B) B) (σ (l * B + v + B)) (valOf B c (l * B + v + B - B)) = atLink c l v
    rw [blt_add, LibNatSub.add_sub_r]
    exact val_at B v hv l c

/-- shift of the variables -/
def upM (k : Nat) : List Nat → List Nat
  | [] => []
  | v :: m => (k + v) :: upM k m

def upP (k : Nat) : MP → MP
  | [] => []
  | t :: r => (t.1, upM k t.2) :: upP k r

theorem evMono_up (ρ : Nat → Q) (k : Nat) : ∀ m, evMono ρ (upM k m) = evMono (fun v => ρ (k + v)) m
  | [] => rfl
  | v :: m => by
    show mulQ (ρ (k + v)) (evMono ρ (upM k m)) = mulQ (ρ (k + v)) _
    rw [evMono_up ρ k m]

theorem evP_up (ρ : Nat → Q) (k : Nat) : ∀ p, evP ρ (upP k p) = evP (fun v => ρ (k + v)) p
  | [] => rfl
  | (c, m) :: r => by
    show addQ (mulQ c (evMono ρ (upM k m))) (evP ρ (upP k r)) = addQ (mulQ c _) (evP _ r)
    rw [evMono_up, evP_up ρ k r]

theorem evMono_only (N : Nat) (f g : Nat → Q) (e : ∀ v, isX N v = true → f v = g v) : ∀ m : List Nat, (∀ v, v ∈ m → isX N v = true) → evMono f m = evMono g m
  | [], _ => rfl
  | v :: m, h => by
    show mulQ (f v) (evMono f m) = mulQ (g v) (evMono g m)
    rw [e v (h v (List.Mem.head m)), evMono_only N f g e m (fun w hw => h w (List.Mem.tail v hw))]

theorem evP_only (N : Nat) (f g : Nat → Q) (e : ∀ v, isX N v = true → f v = g v) : ∀ p : MP, OnlyX N p → evP f p = evP g p
  | [], _ => rfl
  | (c, m) :: r, h => by
    show addQ (mulQ c (evMono f m)) (evP f r) = addQ (mulQ c (evMono g m)) (evP g r)
    rw [evMono_only N f g e m (h (c, m) (List.Mem.head r)), evP_only N f g e r (fun t ht => h t (List.Mem.tail _ ht))]

/-- the polynomial p on the link l -/
def up (N l : Nat) (p : MP) : MP := upP (l * (2 * N * N)) p

theorem ev_up (N l : Nat) (p : MP) (hp : OnlyX N p) (c : List (Nat → Q)) : evC N (up N l p) c = evP (atLink c l) p := by
  show evP (valOf (2 * N * N) c) (upP (l * (2 * N * N)) p) = _
  rw [evP_up]
  exact evP_only N _ _ (fun v hv => val_at (2 * N * N) v hv l c) p hp

section
variable (G : GG) (h : MP → Q) (hh : HaarOK G h)

include hh in
theorem int_const (n : Nat) (k : Q) : integN G h n (mpC k) = k := by
  rw [integN_ext G h hh n (mpC k) (mpMul (mpC k) (mpC oneQ)) (fun c _ => by
    rw [evC_mul, HaarGenE.evC_const, HaarGenE.evC_const]
    show k = ratR.mul k ratR.one
    lib_ring), integN_smul, integN_one G h hh]
  show ratR.mul k ratR.one = k
  lib_ring

include hh in
/-- **the integral of a polynomial of one link** -/
theorem int_link : ∀ (n l : Nat) (F p : MP), l < n → OnlyX G.N p → (∀ c, evC G.N F c = evP (atLink c l) p) → integN G h n F = h p
  | 0, _, _, _, hl, _, _ => absurd hl (Nat.not_lt_zero _)
  | n + 1, 0, F, p, _, hp, hF => by
    rw [integN_succ]
    show integN G h n (partC G h F) = h p
    rw [integN_ext G h hh n (partC G h F) (mpC (h p)) (fun c _ => by
      rw [ev_partC G h hh, HaarGenE.evC_const]
      exact hh.congr _ _ (specH_only _ _ F) hp (fun σ => by rw [spec_ev]; exact hF (σ :: c)))]
    exact int_const G h hh n _
  | n + 1, l + 1, F, p, hl, hp, hF => by
    rw [integN_succ]
    show integN G h n (partC G h F) = h p
    exact int_link n l (partC G h F) p (Nat.lt_of_succ_lt_succ hl) hp (fun c => partC_const G h hh F c _ (fun σ => hF (σ :: c)))

include hh in
/-- **a polynomial placed on one link integrates to its Haar integral** -/
theorem int_up (n l : Nat) (p : MP) (hl : l < n) (hp : OnlyX G.N p) : integN G h n (up G.N l p) = h p :=
  int_link G h hh n l _ p hl hp (ev_up G.N l p hp)

end

end OneLink

#print axioms OneLink.at_of
#print axioms OneLink.ev_up
#print axioms OneLink.int_link
#print axioms OneLink.int_up
