/-
  lib/acc/AccSubXor.lean — T46 shared library, P vs NP cell 5' (round 538). The XOR of a counting gate over the 2^k
  settings of k inputs equals the k-th mod-2 difference at the base count (subx_cnt); for a period-3 gate function
  phi(w mod 3) this is the T3 iterate of AccDelta3 (sub_ev). So a 0/1-weight MOD_3 gate on exactly the first d
  inputs has subset-XOR (it d t).a (gate_top).
    rot, ev, ev_dl, bself, bne, sub, sub_congr', sub_xor, sub_ev, upd, subX, cntB, cnt_updk, subX_congr, subx_cnt, gate_top
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccDelta3
namespace LibAccSubXor
set_option autoImplicit false
open LibAccDelta3 (T3 dl it it_succ)

def rot (t : T3) : T3 := ⟨t.b, t.c, t.a⟩

/-- The period-3 function with values t.a, t.b, t.c at 0, 1, 2. -/
def ev : T3 → Nat → Bool
  | t, 0 => t.a
  | t, w + 1 => ev (rot t) w

theorem dl_rot (t : T3) : dl (rot t) = rot (dl t) := by
  cases t with
  | mk a b c => rfl

theorem ev_dl : ∀ (w : Nat) (t : T3), ev (dl t) w = xor (ev t w) (ev t (w + 1))
  | 0, _ => rfl
  | w + 1, t => by
    show ev (rot (dl t)) w = xor (ev (rot t) w) (ev (rot t) (w + 1))
    rw [← dl_rot]; exact ev_dl w (rot t)

theorem bself : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => bself n

theorem bne : ∀ a b : Nat, a ≠ b → Nat.beq a b = false
  | 0, 0, h => absurd rfl h
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => bne a b (fun e => h (congrArg (· + 1) e))

/-- k-th mod-2 difference at 0. -/
def sub : Nat → (Nat → Bool) → Bool
  | 0, g => g 0
  | k + 1, g => sub k (fun w => xor (g w) (g (w + 1)))

theorem sub_congr' : ∀ (k : Nat) (g h : Nat → Bool), (∀ w, g w = h w) → sub k g = sub k h
  | 0, _, _, e => e 0
  | k + 1, g, h, e => sub_congr' k _ _ (fun w => by show xor (g w) (g (w + 1)) = xor (h w) (h (w + 1)); rw [e w, e (w + 1)])

theorem sub_xor : ∀ (k : Nat) (g h : Nat → Bool), sub k (fun w => xor (g w) (h w)) = xor (sub k g) (sub k h)
  | 0, _, _ => rfl
  | k + 1, g, h => by
    show sub k (fun w => xor (xor (g w) (h w)) (xor (g (w + 1)) (h (w + 1)))) = xor (sub k _) (sub k _)
    rw [← sub_xor k]
    exact sub_congr' k _ _ (fun w => by
      cases g w <;> cases h w <;> cases g (w + 1) <;> cases h (w + 1) <;> rfl)

theorem sub_ev : ∀ (k : Nat) (t : T3), sub k (ev t) = (it k t).a
  | 0, _ => rfl
  | k + 1, t => by
    show sub k (fun w => xor (ev t w) (ev t (w + 1))) = (it k (dl t)).a
    rw [← sub_ev k (dl t)]
    exact sub_congr' k _ _ (fun w => (ev_dl w t).symm)

def upd (x : Nat → Bool) (i : Nat) (v : Bool) : Nat → Bool := fun j => cond (Nat.beq j i) v (x j)

/-- XOR of f over the 2^k settings of inputs 0..k-1 (the others as in x). -/
def subX : Nat → ((Nat → Bool) → Bool) → (Nat → Bool) → Bool
  | 0, f, x => f x
  | k + 1, f, x => xor (subX k f (upd x k false)) (subX k f (upd x k true))

def cntB (x : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => cntB x k + cond (x k) 1 0

theorem cnt_updk (x : Nat → Bool) (k : Nat) (v : Bool) : ∀ m, m ≤ k → cntB (upd x k v) m = cntB x m
  | 0, _ => rfl
  | m + 1, h => by
    show cntB (upd x k v) m + cond (cond (Nat.beq m k) v (x m)) 1 0 = cntB x m + cond (x m) 1 0
    rw [cnt_updk x k v m (Nat.le_of_succ_le h), bne _ _ (Nat.ne_of_lt h)]; rfl

theorem cnt_upd_top (x : Nat → Bool) (k : Nat) (v : Bool) : cntB (upd x k v) (k + 1) = cntB x k + cond v 1 0 := by
  show cntB (upd x k v) k + cond (cond (Nat.beq k k) v (x k)) 1 0 = _
  rw [cnt_updk x k v k (Nat.le_refl k), bself]; rfl

theorem subX_congr : ∀ (k : Nat) (f f' : (Nat → Bool) → Bool) (x : Nat → Bool),
    (∀ y : Nat → Bool, (∀ j, k ≤ j → y j = x j) → f y = f' y) → subX k f x = subX k f' x
  | 0, _, _, x, h => h x (fun _ _ => rfl)
  | k + 1, f, f', x, h => by
    show xor (subX k f (upd x k false)) (subX k f (upd x k true)) = xor (subX k f' (upd x k false)) (subX k f' (upd x k true))
    have a : ∀ v, subX k f (upd x k v) = subX k f' (upd x k v) := fun v =>
      subX_congr k f f' (upd x k v) (fun y hy => h y (fun j hj => by
        have e := hy j (Nat.le_of_succ_le hj)
        rw [e]; show cond (Nat.beq j k) v (x j) = x j
        rw [bne _ _ (fun q => Nat.ne_of_gt hj q)]; rfl))
    rw [a false, a true]

theorem ind_comm3 (c a b : Nat) : c + (a + b) = c + b + a := by
  rw [Nat.add_comm a b, ← Nat.add_assoc]

/-- **Subset XOR of a counting gate = k-th mod-2 difference.** -/
theorem subx_cnt (g : Nat → Bool) : ∀ (k : Nat) (x : Nat → Bool) (c : Nat),
    subX k (fun y => g (c + cntB y k)) x = sub k (fun w => g (c + w))
  | 0, _, _ => rfl
  | k + 1, x, c => by
    show xor (subX k (fun y => g (c + cntB y (k + 1))) (upd x k false))
        (subX k (fun y => g (c + cntB y (k + 1))) (upd x k true)) = sub k (fun w => xor (g (c + w)) (g (c + (w + 1))))
    have a : ∀ v, subX k (fun y => g (c + cntB y (k + 1))) (upd x k v) = sub k (fun w => g (c + cond v 1 0 + w)) := by
      intro v
      rw [← subx_cnt g k (upd x k v) (c + cond v 1 0)]
      apply subX_congr
      intro y hy
      have yk : y k = v := by
        rw [hy k (Nat.le_refl k)]; show cond (Nat.beq k k) v (x k) = v; rw [bself]; rfl
      show g (c + (cntB y k + cond (y k) 1 0)) = g (c + cond v 1 0 + cntB y k)
      rw [yk, ind_comm3]
    rw [a false, a true, ← sub_xor]
    exact sub_congr' k _ _ (fun w => by
      show xor (g (c + 0 + w)) (g (c + 1 + w)) = xor (g (c + w)) (g (c + w + 1))
      rw [Nat.add_zero, Nat.add_right_comm c 1 w])

/-- **A 0/1-weight MOD_3 gate on exactly the inputs 0..d-1 has subset XOR (it d t).a.** -/
theorem gate_top (t : T3) (d : Nat) (x : Nat → Bool) :
    subX d (fun y => ev t (cntB y d)) x = (it d t).a := by
  rw [← sub_ev]
  have e := subx_cnt (ev t) d x 0
  have l : ∀ m, 0 + m = m := Nat.zero_add
  refine Eq.trans ?_ (Eq.trans e ?_)
  · exact subX_congr d _ _ x (fun y _ => by rw [l])
  · exact sub_congr' d _ _ (fun w => by rw [l])

end LibAccSubXor

#print axioms LibAccSubXor.dl_rot
#print axioms LibAccSubXor.ev_dl
#print axioms LibAccSubXor.bself
#print axioms LibAccSubXor.bne
#print axioms LibAccSubXor.sub_congr'
#print axioms LibAccSubXor.sub_xor
#print axioms LibAccSubXor.sub_ev
#print axioms LibAccSubXor.cnt_updk
#print axioms LibAccSubXor.cnt_upd_top
#print axioms LibAccSubXor.subX_congr
#print axioms LibAccSubXor.ind_comm3
#print axioms LibAccSubXor.subx_cnt
#print axioms LibAccSubXor.gate_top
