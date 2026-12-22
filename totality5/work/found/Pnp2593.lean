/-
  T330 piece 2593. found/Pnp2593 -- W53 correction, piece R1: AND_k is the XOR of 2^{k-1} MOD_3 gates.
  Idziak-Kawalek-Krzaczkowski (arXiv:2106.02947, Prop. 3.1; original checked) compute AND_n by depth-2 CC[6] circuits
  of size 2^{O(sqrt n log n)}, using that each monomial is a short MOD_2 combination of MOD_p gates (their Fact 3.3,
  proof not read). Here is a direct form of that fact for p = 3 (derived here): for the 2^k coefficient vectors
  beta in {1,2}^{k+1} with beta_0 = 1 (bv k), the XOR of the MOD_3 gates [sum_i beta_i x_i not 0 mod 3] over the first
  k + 1 inputs is AND_{k+1} (and_xor3). Proof: S k r = XOR over bv k of [sum = r mod 3]; when x_{k+1} = 0 both
  extensions cancel, when x_{k+1} = 1 the pattern shifts, and D k = S k 1 xor S k 2 satisfies D (k+1) = x_{k+1} && D k.
  This matches the lower bound of Pnp2581 (MOD_2 of MOD_3 gates needs exponentially many gates for AND).
    * bstep, bv, len_map', len_app', len_bv, lsum_cA, lsum_bstep, m3c, shv, sh11, sh21, sh12, sh22, f3, f3_split,
      xorB, xorB_app, xorB_map, xorB_congr, xorB_xor, S3, s_false, s_true, d_and, gs3, xorG_map, and_xor3, len_gs3,
      per_f3.
  CIC dependence: none.
-/
import found.Pnp2592
namespace Found.Pnp2593
set_option autoImplicit false
open LibMod (md)
open Found.Pnp2578 (lsum)
open Found.Pnp2579 (Gate gval xorG)

def bstep (k v : Nat) (b : Nat -> Nat) (i : Nat) : Nat := cond (Nat.beq i k) v (b i)

/-- Coefficient vectors over coordinates 0..k with beta_0 = 1 and the rest in {1, 2}. -/
def bv : Nat -> List (Nat -> Nat)
  | 0 => [fun _ => 1]
  | k + 1 => (bv k).map (bstep (k + 1) 1) ++ (bv k).map (bstep (k + 1) 2)

theorem len_map' {A B : Type} (f : A -> B) : forall l : List A, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => by show (l.map f).length + 1 = l.length + 1; rw [len_map' f l]

theorem len_app' {A : Type} : forall l1 l2 : List A, (l1 ++ l2).length = l1.length + l2.length
  | [], l2 => (Nat.zero_add _).symm
  | _ :: l1, l2 => by
    show (l1 ++ l2).length + 1 = l1.length + 1 + l2.length
    rw [len_app' l1 l2]; lib_nat

theorem len_bv : forall k, (bv k).length = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    show ((bv k).map _ ++ (bv k).map _).length = 2 ^ (k + 1)
    rw [len_app', len_map', len_map', len_bv k, Nat.pow_succ]; lib_nat

theorem lsum_cA (a b : Nat -> Nat) (x : Nat -> Bool) : forall n, (forall i, i < n -> a i = b i) -> lsum a x n = lsum b x n
  | 0, _ => rfl
  | n + 1, h => by
    show lsum a x n + cond (x n) (a n) 0 = lsum b x n + cond (x n) (b n) 0
    rw [lsum_cA a b x n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem lsum_bstep (b : Nat -> Nat) (x : Nat -> Bool) (k v : Nat) :
    lsum (bstep (k + 1) v b) x (k + 2) = lsum b x (k + 1) + cond (x (k + 1)) v 0 := by
  show lsum (bstep (k + 1) v b) x (k + 1) + cond (x (k + 1)) (bstep (k + 1) v b (k + 1)) 0 = _
  rw [lsum_cA (bstep (k + 1) v b) b x (k + 1) (fun i hi => by
    show cond (Nat.beq i (k + 1)) v (b i) = b i
    rw [Found.Pnp2587.beq_ne' (fun e => Nat.lt_irrefl i (by rw [e] at hi ⊢; exact hi))]; rfl)]
  show _ + cond (x (k + 1)) (cond (Nat.beq (k + 1) (k + 1)) v (b (k + 1))) 0 = _
  rw [Found.Pnp2565.beq_self]; rfl

theorem m3c (L : Nat) : md 3 L = 0 \/ md 3 L = 1 \/ md 3 L = 2 := by
  have h := LibMod.md_lt (Nat.succ_pos 2) L
  generalize md 3 L = M at h
  cases M with
  | zero => exact Or.inl rfl
  | succ M => cases M with
    | zero => exact Or.inr (Or.inl rfl)
    | succ M => cases M with
      | zero => exact Or.inr (Or.inr rfl)
      | succ M => exact absurd h (Nat.not_lt_of_le (Nat.le_add_left 3 M))

theorem shv (L v r : Nat) : Nat.beq (md 3 (L + v)) r = Nat.beq (md 3 (md 3 L + md 3 v)) r := by
  rw [LibMod.md_add (Nat.succ_pos 2) L v]

theorem sh11 (L : Nat) : Nat.beq (md 3 (L + 1)) 1 = Nat.beq (md 3 L) 0 := by
  rw [shv]; cases m3c L with
  | inl h => rw [h]; rfl
  | inr h => cases h with
    | inl h => rw [h]; rfl
    | inr h => rw [h]; rfl
theorem sh21 (L : Nat) : Nat.beq (md 3 (L + 2)) 1 = Nat.beq (md 3 L) 2 := by
  rw [shv]; cases m3c L with
  | inl h => rw [h]; rfl
  | inr h => cases h with
    | inl h => rw [h]; rfl
    | inr h => rw [h]; rfl
theorem sh12 (L : Nat) : Nat.beq (md 3 (L + 1)) 2 = Nat.beq (md 3 L) 1 := by
  rw [shv]; cases m3c L with
  | inl h => rw [h]; rfl
  | inr h => cases h with
    | inl h => rw [h]; rfl
    | inr h => rw [h]; rfl
theorem sh22 (L : Nat) : Nat.beq (md 3 (L + 2)) 2 = Nat.beq (md 3 L) 0 := by
  rw [shv]; cases m3c L with
  | inl h => rw [h]; rfl
  | inr h => cases h with
    | inl h => rw [h]; rfl
    | inr h => rw [h]; rfl

/-- The MOD_3 gate value [L not 0 mod 3]. -/
def f3 (v : Nat) : Bool := !(Nat.beq (md 3 v) 0)

theorem f3_split (L : Nat) : f3 L = xor (Nat.beq (md 3 L) 1) (Nat.beq (md 3 L) 2) := by
  show (!(Nat.beq (md 3 L) 0)) = _
  cases m3c L with
  | inl h => rw [h]; rfl
  | inr h => cases h with
    | inl h => rw [h]; rfl
    | inr h => rw [h]; rfl

def xorB {A : Type} (f : A -> Bool) : List A -> Bool
  | [] => false
  | a :: l => xor (f a) (xorB f l)

theorem xorB_app {A : Type} (f : A -> Bool) : forall l1 l2 : List A, xorB f (l1 ++ l2) = xor (xorB f l1) (xorB f l2)
  | [], l2 => by show xorB f l2 = xor false (xorB f l2); cases xorB f l2 <;> rfl
  | a :: l1, l2 => by
    show xor (f a) (xorB f (l1 ++ l2)) = xor (xor (f a) (xorB f l1)) (xorB f l2)
    rw [xorB_app f l1 l2]; cases f a <;> cases xorB f l1 <;> cases xorB f l2 <;> rfl

theorem xorB_map {A B : Type} (f : B -> Bool) (g : A -> B) : forall l : List A, xorB f (l.map g) = xorB (fun a => f (g a)) l
  | [] => rfl
  | a :: l => by show xor (f (g a)) (xorB f (l.map g)) = _; rw [xorB_map f g l]; rfl

theorem xorB_congr {A : Type} (f g : A -> Bool) (h : forall a, f a = g a) : forall l : List A, xorB f l = xorB g l
  | [] => rfl
  | a :: l => by show xor (f a) (xorB f l) = xor (g a) (xorB g l); rw [h a, xorB_congr f g h l]

theorem xorB_xor {A : Type} (f g : A -> Bool) : forall l : List A, xorB (fun a => xor (f a) (g a)) l = xor (xorB f l) (xorB g l)
  | [] => rfl
  | a :: l => by
    show xor (xor (f a) (g a)) (xorB _ l) = xor (xor (f a) (xorB f l)) (xor (g a) (xorB g l))
    rw [xorB_xor f g l]; cases f a <;> cases g a <;> cases xorB f l <;> cases xorB g l <;> rfl

def S3 (x : Nat -> Bool) (k r : Nat) : Bool := xorB (fun b => Nat.beq (md 3 (lsum b x (k + 1))) r) (bv k)

theorem s_false (x : Nat -> Bool) (k r : Nat) (hx : x (k + 1) = false) : S3 x (k + 1) r = false := by
  show xorB _ ((bv k).map (bstep (k + 1) 1) ++ (bv k).map (bstep (k + 1) 2)) = false
  rw [xorB_app, xorB_map, xorB_map]
  rw [xorB_congr (fun b => Nat.beq (md 3 (lsum (bstep (k + 1) 1 b) x (k + 2))) r) (fun b => Nat.beq (md 3 (lsum b x (k + 1))) r)
    (fun b => by rw [lsum_bstep, hx]; rfl) (bv k),
    xorB_congr (fun b => Nat.beq (md 3 (lsum (bstep (k + 1) 2 b) x (k + 2))) r) (fun b => Nat.beq (md 3 (lsum b x (k + 1))) r)
    (fun b => by rw [lsum_bstep, hx]; rfl) (bv k)]
  cases xorB (fun b => Nat.beq (md 3 (lsum b x (k + 1))) r) (bv k) <;> rfl

theorem s_true (x : Nat -> Bool) (k r : Nat) (hx : x (k + 1) = true) :
    S3 x (k + 1) r = xor (xorB (fun b => Nat.beq (md 3 (lsum b x (k + 1) + 1)) r) (bv k))
      (xorB (fun b => Nat.beq (md 3 (lsum b x (k + 1) + 2)) r) (bv k)) := by
  show xorB _ ((bv k).map (bstep (k + 1) 1) ++ (bv k).map (bstep (k + 1) 2)) = _
  rw [xorB_app, xorB_map, xorB_map]
  rw [xorB_congr (fun b => Nat.beq (md 3 (lsum (bstep (k + 1) 1 b) x (k + 2))) r) (fun b => Nat.beq (md 3 (lsum b x (k + 1) + 1)) r)
    (fun b => by rw [lsum_bstep, hx]; rfl) (bv k),
    xorB_congr (fun b => Nat.beq (md 3 (lsum (bstep (k + 1) 2 b) x (k + 2))) r) (fun b => Nat.beq (md 3 (lsum b x (k + 1) + 2)) r)
    (fun b => by rw [lsum_bstep, hx]; rfl) (bv k)]

/-- **D k = S k 1 xor S k 2 is AND of the first k + 1 inputs.** -/
theorem d_and (x : Nat -> Bool) : forall k, xor (S3 x k 1) (S3 x k 2) = LibAccDagAnd.andB x (k + 1)
  | 0 => by
    show xor (xor (Nat.beq (md 3 (0 + cond (x 0) 1 0)) 1) false) (xor (Nat.beq (md 3 (0 + cond (x 0) 1 0)) 2) false) =
      (true && x 0)
    cases x 0 <;> rfl
  | k + 1 => by
    show _ = (LibAccDagAnd.andB x (k + 1) && x (k + 1))
    cases hx : x (k + 1) with
    | false => rw [s_false x k 1 hx, s_false x k 2 hx]; cases LibAccDagAnd.andB x (k + 1) <;> rfl
    | true =>
      rw [s_true x k 1 hx, s_true x k 2 hx, <- d_and x k]
      rw [xorB_congr _ (fun b => Nat.beq (md 3 (lsum b x (k + 1))) 0) (fun b => sh11 _) (bv k),
        xorB_congr _ (fun b => Nat.beq (md 3 (lsum b x (k + 1))) 2) (fun b => sh21 _) (bv k),
        xorB_congr _ (fun b => Nat.beq (md 3 (lsum b x (k + 1))) 1) (fun b => sh12 _) (bv k),
        xorB_congr _ (fun b => Nat.beq (md 3 (lsum b x (k + 1))) 0) (fun b => sh22 _) (bv k)]
      show _ = (xor (S3 x k 1) (S3 x k 2) && true)
      generalize xorB (fun b => Nat.beq (md 3 (lsum b x (k + 1))) 0) (bv k) = A0
      show xor (xor A0 (S3 x k 2)) (xor (S3 x k 1) A0) = _
      cases A0 <;> cases S3 x k 1 <;> cases S3 x k 2 <;> rfl

def gs3 (k : Nat) : List Gate := (bv k).map (fun b => (b, f3))

theorem xorG_map (n : Nat) (x : Nat -> Bool) : forall l : List (Nat -> Nat),
    xorG n (l.map (fun b => (b, f3))) x = xorB (fun b => f3 (lsum b x n)) l
  | [] => rfl
  | b :: l => by
    show xor (f3 (lsum b x n)) (xorG n (l.map _) x) = _
    rw [xorG_map n x l]; rfl

/-- **AND_{k+1} is the XOR of the 2^k MOD_3 gates gs3 k.** -/
theorem and_xor3 (k : Nat) (x : Nat -> Bool) : xorG (k + 1) (gs3 k) x = LibAccDagAnd.andB x (k + 1) := by
  unfold gs3
  rw [xorG_map, xorB_congr _ _ (fun b => f3_split (lsum b x (k + 1))) (bv k), xorB_xor]
  exact d_and x k

theorem len_gs3 (k : Nat) : (gs3 k).length = 2 ^ k := by unfold gs3; rw [len_map', len_bv]

theorem per_f3 (v : Nat) : f3 (v + 3) = f3 v := by
  show (!(Nat.beq (md 3 (v + 3 * 1)) 0)) = _
  rw [LibMod.md_add_mul (Nat.succ_pos 2) v 1]; rfl

end Found.Pnp2593

#print axioms Found.Pnp2593.len_map'
#print axioms Found.Pnp2593.len_app'
#print axioms Found.Pnp2593.len_bv
#print axioms Found.Pnp2593.lsum_cA
#print axioms Found.Pnp2593.lsum_bstep
#print axioms Found.Pnp2593.m3c
#print axioms Found.Pnp2593.shv
#print axioms Found.Pnp2593.sh11
#print axioms Found.Pnp2593.sh21
#print axioms Found.Pnp2593.sh12
#print axioms Found.Pnp2593.sh22
#print axioms Found.Pnp2593.f3_split
#print axioms Found.Pnp2593.xorB_app
#print axioms Found.Pnp2593.xorB_map
#print axioms Found.Pnp2593.xorB_congr
#print axioms Found.Pnp2593.xorB_xor
#print axioms Found.Pnp2593.s_false
#print axioms Found.Pnp2593.s_true
#print axioms Found.Pnp2593.d_and
#print axioms Found.Pnp2593.xorG_map
#print axioms Found.Pnp2593.and_xor3
#print axioms Found.Pnp2593.len_gs3
#print axioms Found.Pnp2593.per_f3
