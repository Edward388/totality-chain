/-
  lib/acc/AccW5Reach.lean — T46 shared library, P vs NP cell 5' (round 1522, S5 cell S5-a: the problem half of the block
  self-reduction of W5-STCONN). A width-5 layered graph is read from x : Nat → Bool, the edge c → d of layer l being
  bit 25 l + 5 c + d. rch x n a b: b is reachable from a in n layers.
    orN, orN_congr, orN_zero, orN_and_r, and_orN_l, orN_or, orN_swap, orN_pick   Bool algebra of finite ORs
    sh, ed_sh          the graph from layer p on
    rch_add            reachability over p + q layers is the Boolean product of the two parts (b < 5)
    blk, ed_blk, rch_blocks   W5-STCONN self-reduction: reachability over m r layers equals reachability over r layers
                       of the block graph whose edge c → d of layer j is reachability from c to d inside block j
  Lean 4 core only, hand proofs, no axioms.
-/
import lib.ModN
namespace LibAccW5Reach
set_option autoImplicit false
open LibMod (md dv md_unique)

def orN (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | n + 1 => orN f n || f n

def ed (x : Nat → Bool) (l a b : Nat) : Bool := x (25 * l + 5 * a + b)

def rch (x : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, a, b => Nat.beq a b
  | n + 1, a, b => orN (fun c => rch x n a c && ed x n c b) 5

def sh (x : Nat → Bool) (p : Nat) : Nat → Bool := fun i => x (25 * p + i)

theorem orN_congr (f g : Nat → Bool) : ∀ n, (∀ i, i < n → f i = g i) → orN f n = orN g n
  | 0, _ => rfl
  | n + 1, h => by
    show (orN f n || f n) = (orN g n || g n)
    rw [orN_congr f g n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem orN_zero (f : Nat → Bool) : ∀ n, (∀ i, i < n → f i = false) → orN f n = false
  | 0, _ => rfl
  | n + 1, h => by
    show (orN f n || f n) = false
    rw [orN_zero f n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]; rfl

theorem orN_and_r (f : Nat → Bool) (y : Bool) : ∀ n, (orN f n && y) = orN (fun c => f c && y) n
  | 0 => rfl
  | n + 1 => by
    show ((orN f n || f n) && y) = (orN (fun c => f c && y) n || (f n && y))
    rw [← orN_and_r f y n]
    cases orN f n <;> cases f n <;> cases y <;> rfl

theorem and_orN_l (y : Bool) (f : Nat → Bool) : ∀ n, (y && orN f n) = orN (fun c => y && f c) n
  | 0 => by cases y <;> rfl
  | n + 1 => by
    show (y && (orN f n || f n)) = (orN (fun c => y && f c) n || (y && f n))
    rw [← and_orN_l y f n]
    cases orN f n <;> cases f n <;> cases y <;> rfl

theorem orN_or (f g : Nat → Bool) : ∀ n, orN (fun c => f c || g c) n = (orN f n || orN g n)
  | 0 => rfl
  | n + 1 => by
    show (orN (fun c => f c || g c) n || (f n || g n)) = ((orN f n || f n) || (orN g n || g n))
    rw [orN_or f g n]
    cases orN f n <;> cases f n <;> cases orN g n <;> cases g n <;> rfl

theorem orN_swap (F : Nat → Nat → Bool) (k : Nat) : ∀ n,
    orN (fun d => orN (fun c => F c d) k) n = orN (fun c => orN (fun d => F c d) n) k
  | 0 => (orN_zero _ k (fun _ _ => rfl)).symm
  | n + 1 => by
    show (orN (fun d => orN (fun c => F c d) k) n || orN (fun c => F c n) k)
      = orN (fun c => orN (fun d => F c d) n || F c n) k
    rw [orN_swap F k n, orN_or]

theorem orN_pick (g : Nat → Bool) (b : Nat) : ∀ n, b < n → orN (fun c => g c && Nat.beq c b) n = g b
  | 0, h => absurd h (Nat.not_lt_zero b)
  | n + 1, h => by
    show (orN (fun c => g c && Nat.beq c b) n || (g n && Nat.beq n b)) = g b
    cases e : Nat.beq n b with
    | true =>
      have nb : n = b := LibMod.beq_true e
      rw [orN_zero _ n (fun i hi => by
        have ib : Nat.beq i b = false := by
          cases e2 : Nat.beq i b with
          | false => rfl
          | true =>
            have t : i = b := LibMod.beq_true e2
            have h2 : i < n := hi
            rw [t, nb] at h2
            exact absurd h2 (Nat.lt_irrefl b)
        rw [ib]; cases g i <;> rfl), nb]
      cases g b <;> rfl
    | false =>
      have hb : b < n := by
        cases Nat.lt_or_ge b n with
        | inl l => exact l
        | inr g2 =>
          have bn : b = n := Nat.le_antisymm (Nat.le_of_lt_succ h) g2
          have t : Nat.beq n b = true := by rw [← bn]; exact LibMod.beq_self b
          rw [e] at t
          exact nomatch t
      rw [orN_pick g b n hb]
      cases g b <;> cases g n <;> rfl

theorem ed_sh (x : Nat → Bool) (p q d b : Nat) : ed (sh x p) q d b = ed x (p + q) d b := by
  show x (25 * p + (25 * q + 5 * d + b)) = x (25 * (p + q) + 5 * d + b)
  exact congrArg x (by lib_nat)

theorem and3 (A B E : Bool) : ((A && B) && E) = (A && (B && E)) := by cases A <;> cases B <;> cases E <;> rfl

/-- **rch_add.** Reachability over p + q layers is the Boolean product of the two parts. -/
theorem rch_add (x : Nat → Bool) (p : Nat) : ∀ q a b, b < 5 →
    rch x (p + q) a b = orN (fun c => rch x p a c && rch (sh x p) q c b) 5
  | 0, a, b, hb => (orN_pick (fun c => rch x p a c) b 5 hb).symm
  | q + 1, a, b, _ => by
    show orN (fun d => rch x (p + q) a d && ed x (p + q) d b) 5
      = orN (fun c => rch x p a c && orN (fun d => rch (sh x p) q c d && ed (sh x p) q d b) 5) 5
    have e1 : orN (fun d => rch x (p + q) a d && ed x (p + q) d b) 5
        = orN (fun d => orN (fun c => (rch x p a c && rch (sh x p) q c d) && ed x (p + q) d b) 5) 5 :=
      orN_congr _ _ 5 (fun d hd => by rw [rch_add x p q a d hd, orN_and_r])
    have e2 : orN (fun c => rch x p a c && orN (fun d => rch (sh x p) q c d && ed (sh x p) q d b) 5) 5
        = orN (fun c => orN (fun d => (rch x p a c && rch (sh x p) q c d) && ed x (p + q) d b) 5) 5 :=
      orN_congr _ _ 5 (fun c _ => by
        rw [and_orN_l]
        exact orN_congr _ _ 5 (fun d _ => by rw [ed_sh, and3]))
    rw [e1, e2, orN_swap (fun c d => (rch x p a c && rch (sh x p) q c d) && ed x (p + q) d b) 5 5]

/-- the block graph: edge c → d of layer j is reachability from c to d inside block j (m layers). -/
def blk (x : Nat → Bool) (m : Nat) : Nat → Bool :=
  fun i => rch (sh x (m * dv 25 i)) m (dv 5 (md 25 i)) (md 5 i)

theorem lt25 (c d : Nat) (hc : c < 5) (hd : d < 5) : 5 * c + d < 25 :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hd (5 * c)) (Nat.mul_le_mul_left 5 hc)

theorem ed_blk (x : Nat → Bool) (m j c d : Nat) (hc : c < 5) (hd : d < 5) :
    ed (blk x m) j c d = rch (sh x (m * j)) m c d := by
  have u1 := md_unique (lt25 c d hc hd) (show 25 * j + 5 * c + d = 25 * j + (5 * c + d) by lib_nat)
  have u2 := md_unique hd (show 5 * c + d = 5 * c + d from rfl)
  show rch (sh x (m * dv 25 (25 * j + 5 * c + d))) m (dv 5 (md 25 (25 * j + 5 * c + d))) (md 5 (25 * j + 5 * c + d))
    = rch (sh x (m * j)) m c d
  have u3 : md 5 (25 * j + 5 * c + d) = d :=
    (md_unique hd (show 25 * j + 5 * c + d = 5 * (5 * j + c) + d by lib_nat)).1
  rw [u1.2, u1.1, u2.2, u3]

/-- **rch_blocks.** W5-STCONN self-reduction: m r layers = r layers of the block graph (end point b < 5). -/
theorem rch_blocks (x : Nat → Bool) (m : Nat) : ∀ r a b, b < 5 → rch x (m * r) a b = rch (blk x m) r a b
  | 0, _, _, _ => rfl
  | r + 1, a, b, hb => by
    show rch x (m * r + m) a b = orN (fun c => rch (blk x m) r a c && ed (blk x m) r c b) 5
    rw [rch_add x (m * r) m a b hb]
    exact orN_congr _ _ 5 (fun c hc => by rw [rch_blocks x m r a c hc, ed_blk x m r c b hc hb])

end LibAccW5Reach

#print axioms LibAccW5Reach.orN_congr
#print axioms LibAccW5Reach.orN_zero
#print axioms LibAccW5Reach.orN_and_r
#print axioms LibAccW5Reach.and_orN_l
#print axioms LibAccW5Reach.orN_or
#print axioms LibAccW5Reach.orN_swap
#print axioms LibAccW5Reach.orN_pick
#print axioms LibAccW5Reach.ed_sh
#print axioms LibAccW5Reach.and3
#print axioms LibAccW5Reach.rch_add
#print axioms LibAccW5Reach.lt25
#print axioms LibAccW5Reach.ed_blk
#print axioms LibAccW5Reach.rch_blocks
