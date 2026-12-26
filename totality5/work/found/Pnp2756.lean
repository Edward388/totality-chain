/-
  T330 piece 2756. found/Pnp2756 -- W53s attack (a''), symmetric depth 2 with general weights, step G1.
  A bottom gate with weights reads F(c + sum of v |T cap K_v|) where K_1, ..., K_5 are disjoint sets of inputs with
  weight v in Z_6 (weight 0 means not read). A symmetric class is all such gates with |K_v| = k v. SKV counts the true
  gates of a class by recursion over the inputs: input n is unused or gets a weight v with k v >= 1 (dec k v lowers
  k v by one). G F i k c is the count on an input of length tot k: G F 0 k c on the all-false input, and
  G F (i + 1) k c the sum over a first true input of weight v. The main lemma g_false says that G also satisfies the
  recursion for a false input: for i < tot k, G F i k c = sum over v of G F i (dec k v) c. Its proof swaps the order
  of two choices of weights (gd_swap, dec_comm, sv_swap) by finite sums over the five weights, with no function
  extensionality (G_congr, SKV_congr work pointwise).
    * sv_ext, gd_eq, gd_zero, gd_sv, ar1-ar5, tot_dec1-tot_dec5, sv_gd_ext, sv_gd0, sv_gd_sv, skv_zero, beq_self,
      beq_eq, beq_symm_false, dec_comm, gd_swap, tot_congr, dec_congr, gd_congr, sv_ext2, SKV_congr, G_congr, sv_swap,
      swap_pt, g_false.
  CIC dependence: none.
-/
import found.Pnp2754
namespace Found.Pnp2756
set_option autoImplicit false
open Found.Pnp2749 (bv)

/-- Sum over the five nonzero weights mod 6. -/
def sv (g : Nat -> Nat) : Nat := g 1 + g 2 + g 3 + g 4 + g 5

/-- Lower the count of weight v by one. -/
def dec (k : Nat -> Nat) (v : Nat) (u : Nat) : Nat := cond (Nat.beq u v) (k u - 1) (k u)

def tot (k : Nat -> Nat) : Nat := sv k

/-- Guard: X when weight v is still available, else 0. -/
def gd (k : Nat -> Nat) (v : Nat) (X : Nat) : Nat := cond (Nat.ble 1 (k v)) X 0

/-- The number of true gates of the weighted class k (offset c) on the inputs below n. -/
def SKV (x : Nat -> Bool) (F : Nat -> Nat) : Nat -> (Nat -> Nat) -> Nat -> Nat
  | 0, k, c => cond (Nat.beq (tot k) 0) (F c) 0
  | n + 1, k, c => SKV x F n k c + sv (fun v => gd k v (SKV x F n (dec k v) (c + v * bv (x n))))

/-- The class count with i true inputs, i = 0 on the all-false input of length tot k. -/
def G (F : Nat -> Nat) : Nat -> (Nat -> Nat) -> Nat -> Nat
  | 0, k, c => SKV (fun _ => false) F (tot k) k c
  | i + 1, k, c => sv (fun v => gd k v (G F i (dec k v) (c + v)))

theorem sv_ext (A B : Nat -> Nat) (h : forall v, A v = B v) : sv A = sv B := by
  show A 1 + A 2 + A 3 + A 4 + A 5 = B 1 + B 2 + B 3 + B 4 + B 5
  rw [h 1, h 2, h 3, h 4, h 5]

theorem gd_eq (k : Nat -> Nat) (v X Y : Nat) (h : 1 ≤ k v -> X = Y) : gd k v X = gd k v Y := by
  unfold gd
  cases e : Nat.ble 1 (k v) with
  | false => rfl
  | true => rw [h (Nat.le_of_ble_eq_true e)]

theorem gd_zero (k : Nat -> Nat) (v : Nat) : gd k v 0 = 0 := by
  unfold gd
  cases Nat.ble 1 (k v) <;> rfl

theorem gd_sv (k : Nat -> Nat) (v : Nat) (A : Nat -> Nat) : gd k v (sv A) = sv (fun u => gd k v (A u)) := by
  unfold gd
  cases Nat.ble 1 (k v) <;> rfl

theorem ar1 (m k2 k3 k4 k5 : Nat) (h : 1 ≤ m) : (m - 1) + k2 + k3 + k4 + k5 + 1 = m + k2 + k3 + k4 + k5 := by
  cases m with
  | zero => exact absurd h (Nat.not_succ_le_zero 0)
  | succ a =>
    show a + k2 + k3 + k4 + k5 + 1 = (a + 1) + k2 + k3 + k4 + k5
    lib_nat

theorem tot_dec1 (k : Nat -> Nat) (h : 1 ≤ k 1) : tot (dec k 1) + 1 = tot k := by
  show (k 1 - 1) + k 2 + k 3 + k 4 + k 5 + 1 = k 1 + k 2 + k 3 + k 4 + k 5
  exact ar1 (k 1) (k 2) (k 3) (k 4) (k 5) h

theorem ar2 (m k1 k3 k4 k5 : Nat) (h : 1 ≤ m) : k1 + (m - 1) + k3 + k4 + k5 + 1 = k1 + m + k3 + k4 + k5 := by
  cases m with
  | zero => exact absurd h (Nat.not_succ_le_zero 0)
  | succ a =>
    show k1 + a + k3 + k4 + k5 + 1 = k1 + (a + 1) + k3 + k4 + k5
    lib_nat

theorem tot_dec2 (k : Nat -> Nat) (h : 1 ≤ k 2) : tot (dec k 2) + 1 = tot k := by
  show k 1 + (k 2 - 1) + k 3 + k 4 + k 5 + 1 = k 1 + k 2 + k 3 + k 4 + k 5
  exact ar2 (k 2) (k 1) (k 3) (k 4) (k 5) h

theorem ar3 (m k1 k2 k4 k5 : Nat) (h : 1 ≤ m) : k1 + k2 + (m - 1) + k4 + k5 + 1 = k1 + k2 + m + k4 + k5 := by
  cases m with
  | zero => exact absurd h (Nat.not_succ_le_zero 0)
  | succ a =>
    show k1 + k2 + a + k4 + k5 + 1 = k1 + k2 + (a + 1) + k4 + k5
    lib_nat

theorem tot_dec3 (k : Nat -> Nat) (h : 1 ≤ k 3) : tot (dec k 3) + 1 = tot k := by
  show k 1 + k 2 + (k 3 - 1) + k 4 + k 5 + 1 = k 1 + k 2 + k 3 + k 4 + k 5
  exact ar3 (k 3) (k 1) (k 2) (k 4) (k 5) h

theorem ar4 (m k1 k2 k3 k5 : Nat) (h : 1 ≤ m) : k1 + k2 + k3 + (m - 1) + k5 + 1 = k1 + k2 + k3 + m + k5 := by
  cases m with
  | zero => exact absurd h (Nat.not_succ_le_zero 0)
  | succ a =>
    show k1 + k2 + k3 + a + k5 + 1 = k1 + k2 + k3 + (a + 1) + k5
    lib_nat

theorem tot_dec4 (k : Nat -> Nat) (h : 1 ≤ k 4) : tot (dec k 4) + 1 = tot k := by
  show k 1 + k 2 + k 3 + (k 4 - 1) + k 5 + 1 = k 1 + k 2 + k 3 + k 4 + k 5
  exact ar4 (k 4) (k 1) (k 2) (k 3) (k 5) h

theorem ar5 (m k1 k2 k3 k4 : Nat) (h : 1 ≤ m) : k1 + k2 + k3 + k4 + (m - 1) + 1 = k1 + k2 + k3 + k4 + m := by
  cases m with
  | zero => exact absurd h (Nat.not_succ_le_zero 0)
  | succ a =>
    show k1 + k2 + k3 + k4 + a + 1 = k1 + k2 + k3 + k4 + (a + 1)
    lib_nat

theorem tot_dec5 (k : Nat -> Nat) (h : 1 ≤ k 5) : tot (dec k 5) + 1 = tot k := by
  show k 1 + k 2 + k 3 + k 4 + (k 5 - 1) + 1 = k 1 + k 2 + k 3 + k 4 + k 5
  exact ar5 (k 5) (k 1) (k 2) (k 3) (k 4) h

theorem sv_gd_ext (k : Nat -> Nat) (A B : Nat -> Nat) (h : forall v, 1 ≤ k v -> tot (dec k v) + 1 = tot k -> A v = B v) :
    sv (fun v => gd k v (A v)) = sv (fun v => gd k v (B v)) := by
  show gd k 1 (A 1) + gd k 2 (A 2) + gd k 3 (A 3) + gd k 4 (A 4) + gd k 5 (A 5) =
    gd k 1 (B 1) + gd k 2 (B 2) + gd k 3 (B 3) + gd k 4 (B 4) + gd k 5 (B 5)
  rw [gd_eq k 1 _ _ (fun h1 => h 1 h1 (tot_dec1 k h1)), gd_eq k 2 _ _ (fun h1 => h 2 h1 (tot_dec2 k h1)),
    gd_eq k 3 _ _ (fun h1 => h 3 h1 (tot_dec3 k h1)), gd_eq k 4 _ _ (fun h1 => h 4 h1 (tot_dec4 k h1)),
    gd_eq k 5 _ _ (fun h1 => h 5 h1 (tot_dec5 k h1))]

theorem sv_gd0 (k : Nat -> Nat) : sv (fun v => gd k v 0) = 0 := by
  show gd k 1 0 + gd k 2 0 + gd k 3 0 + gd k 4 0 + gd k 5 0 = 0
  rw [gd_zero k 1, gd_zero k 2, gd_zero k 3, gd_zero k 4, gd_zero k 5]

theorem sv_gd_sv (k : Nat -> Nat) (A : Nat -> Nat -> Nat) :
    sv (fun v => gd k v (sv (fun u => A v u))) = sv (fun v => sv (fun u => gd k v (A v u))) :=
  sv_ext _ _ (fun v => gd_sv k v (fun u => A v u))

theorem skv_zero (x : Nat -> Bool) (F : Nat -> Nat) : forall (n : Nat) (k : Nat -> Nat) (c : Nat), n < tot k -> SKV x F n k c = 0
  | 0, k, c, h => by
    show cond (Nat.beq (tot k) 0) (F c) 0 = 0
    cases ht : tot k with
    | zero => rw [ht] at h; exact absurd h (Nat.lt_irrefl 0)
    | succ m => rfl
  | n + 1, k, c, h => by
    show SKV x F n k c + sv (fun v => gd k v (SKV x F n (dec k v) (c + v * bv (x n)))) = 0
    have hs : sv (fun v => gd k v (SKV x F n (dec k v) (c + v * bv (x n)))) = 0 :=
      (sv_gd_ext k (fun v => SKV x F n (dec k v) (c + v * bv (x n))) (fun _ => 0) (fun v _ ht =>
        skv_zero x F n (dec k v) _ (by rw [<- ht] at h; exact Nat.lt_of_succ_lt_succ h))).trans (sv_gd0 k)
    rw [skv_zero x F n k c (Nat.lt_of_succ_lt h), hs]

theorem beq_self : forall n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self n

theorem beq_eq : forall a b : Nat, Nat.beq a b = true -> a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | a + 1, b + 1, h => congrArg (fun t => t + 1) (beq_eq a b h)

theorem beq_symm_false (u v : Nat) (h : Nat.beq u v = false) : Nat.beq v u = false := by
  cases e : Nat.beq v u with
  | false => rfl
  | true =>
    have hv := beq_eq v u e
    rw [hv, beq_self] at h
    cases h

theorem dec_comm (k : Nat -> Nat) (v u : Nat) : forall w, dec (dec k v) u w = dec (dec k u) v w := by
  intro w
  unfold dec
  cases Nat.beq w u <;> cases Nat.beq w v <;> rfl

theorem gd_swap (k : Nat -> Nat) (v u X : Nat) : gd k v (gd (dec k v) u X) = gd k u (gd (dec k u) v X) := by
  cases e : Nat.beq u v with
  | true =>
    have h := beq_eq u v e
    rw [h]
  | false =>
    have h1 : dec k v u = k u := by show cond (Nat.beq u v) (k u - 1) (k u) = k u; rw [e]; rfl
    have h2 : dec k u v = k v := by show cond (Nat.beq v u) (k v - 1) (k v) = k v; rw [beq_symm_false u v e]; rfl
    unfold gd
    rw [h1, h2]
    cases Nat.ble 1 (k v) <;> cases Nat.ble 1 (k u) <;> rfl

theorem tot_congr (k k' : Nat -> Nat) (h : forall u, k u = k' u) : tot k = tot k' := sv_ext k k' h

theorem dec_congr (k k' : Nat -> Nat) (h : forall u, k u = k' u) (v : Nat) : forall u, dec k v u = dec k' v u := by
  intro u
  unfold dec
  rw [h u]

theorem gd_congr (k k' : Nat -> Nat) (h : forall u, k u = k' u) (v X : Nat) : gd k v X = gd k' v X := by
  unfold gd
  rw [h v]

theorem sv_ext2 (k k' : Nat -> Nat) (h : forall u, k u = k' u) (A B : Nat -> Nat) (hAB : forall v, A v = B v) :
    sv (fun v => gd k v (A v)) = sv (fun v => gd k' v (B v)) :=
  sv_ext _ _ (fun v => by rw [gd_congr k k' h v, hAB v])

theorem SKV_congr (x : Nat -> Bool) (F : Nat -> Nat) : forall (n : Nat) (k k' : Nat -> Nat) (c : Nat), (forall u, k u = k' u) ->
    SKV x F n k c = SKV x F n k' c
  | 0, k, k', c, h => by
    show cond (Nat.beq (tot k) 0) (F c) 0 = cond (Nat.beq (tot k') 0) (F c) 0
    rw [tot_congr k k' h]
  | n + 1, k, k', c, h => by
    show SKV x F n k c + sv (fun v => gd k v (SKV x F n (dec k v) (c + v * bv (x n)))) =
      SKV x F n k' c + sv (fun v => gd k' v (SKV x F n (dec k' v) (c + v * bv (x n))))
    rw [SKV_congr x F n k k' c h, sv_ext2 k k' h _ (fun v => SKV x F n (dec k' v) (c + v * bv (x n)))
      (fun v => SKV_congr x F n (dec k v) (dec k' v) _ (dec_congr k k' h v))]

theorem G_congr (F : Nat -> Nat) : forall (i : Nat) (k k' : Nat -> Nat) (c : Nat), (forall u, k u = k' u) -> G F i k c = G F i k' c
  | 0, k, k', c, h => by
    show SKV (fun _ => false) F (tot k) k c = SKV (fun _ => false) F (tot k') k' c
    rw [tot_congr k k' h]
    exact SKV_congr _ F _ k k' c h
  | i + 1, k, k', c, h => by
    show sv (fun v => gd k v (G F i (dec k v) (c + v))) = sv (fun v => gd k' v (G F i (dec k' v) (c + v)))
    exact sv_ext2 k k' h _ (fun v => G F i (dec k' v) (c + v)) (fun v => G_congr F i (dec k v) (dec k' v) _ (dec_congr k k' h v))

/-- Finite Fubini over the five weights. -/
theorem sv_swap (A : Nat -> Nat -> Nat) : sv (fun v => sv (fun u => A v u)) = sv (fun u => sv (fun v => A v u)) := by
  show (A 1 1 + A 1 2 + A 1 3 + A 1 4 + A 1 5) + (A 2 1 + A 2 2 + A 2 3 + A 2 4 + A 2 5) + (A 3 1 + A 3 2 + A 3 3 + A 3 4 + A 3 5) + (A 4 1 + A 4 2 + A 4 3 + A 4 4 + A 4 5) + (A 5 1 + A 5 2 + A 5 3 + A 5 4 + A 5 5) = (A 1 1 + A 2 1 + A 3 1 + A 4 1 + A 5 1) + (A 1 2 + A 2 2 + A 3 2 + A 4 2 + A 5 2) + (A 1 3 + A 2 3 + A 3 3 + A 4 3 + A 5 3) + (A 1 4 + A 2 4 + A 3 4 + A 4 4 + A 5 4) + (A 1 5 + A 2 5 + A 3 5 + A 4 5 + A 5 5)
  generalize A 1 1 = a11
  generalize A 1 2 = a12
  generalize A 1 3 = a13
  generalize A 1 4 = a14
  generalize A 1 5 = a15
  generalize A 2 1 = a21
  generalize A 2 2 = a22
  generalize A 2 3 = a23
  generalize A 2 4 = a24
  generalize A 2 5 = a25
  generalize A 3 1 = a31
  generalize A 3 2 = a32
  generalize A 3 3 = a33
  generalize A 3 4 = a34
  generalize A 3 5 = a35
  generalize A 4 1 = a41
  generalize A 4 2 = a42
  generalize A 4 3 = a43
  generalize A 4 4 = a44
  generalize A 4 5 = a45
  generalize A 5 1 = a51
  generalize A 5 2 = a52
  generalize A 5 3 = a53
  generalize A 5 4 = a54
  generalize A 5 5 = a55
  lib_nat

theorem swap_pt (F : Nat -> Nat) (i : Nat) (k : Nat -> Nat) (c u v : Nat) :
    gd k v (gd (dec k v) u (G F i (dec (dec k v) u) (c + v))) = gd k u (gd (dec k u) v (G F i (dec (dec k u) v) (c + v))) := by
  rw [gd_swap k v u, G_congr F i (dec (dec k v) u) (dec (dec k u) v) (c + v) (dec_comm k v u)]

/-- **The false-input recursion of G.** -/
theorem g_false (F : Nat -> Nat) : forall (i : Nat) (k : Nat -> Nat) (c : Nat), i < tot k ->
    G F i k c = sv (fun v => gd k v (G F i (dec k v) c))
  | 0, k, c, h => by
    show SKV (fun _ => false) F (tot k) k c = sv (fun v => gd k v (SKV (fun _ => false) F (tot (dec k v)) (dec k v) c))
    cases ht : tot k with
    | zero => rw [ht] at h; exact absurd h (Nat.lt_irrefl 0)
    | succ m =>
      show SKV (fun _ => false) F m k c + sv (fun v => gd k v (SKV (fun _ => false) F m (dec k v) (c + v * bv false))) = _
      rw [skv_zero _ F m k c (by rw [ht]; exact Nat.lt_succ_self m), Nat.zero_add]
      apply sv_gd_ext
      intro v _ ht2
      have hm : tot (dec k v) = m := Nat.succ.inj (ht2.trans ht)
      rw [hm]
      rfl
  | i + 1, k, c, h => by
    have e1 : sv (fun v => gd k v (G F i (dec k v) (c + v))) =
        sv (fun v => gd k v (sv (fun u => gd (dec k v) u (G F i (dec (dec k v) u) (c + v))))) :=
      sv_gd_ext k (fun v => G F i (dec k v) (c + v)) (fun v => sv (fun u => gd (dec k v) u (G F i (dec (dec k v) u) (c + v))))
        (fun v _ ht => g_false F i (dec k v) (c + v) (by rw [<- ht] at h; exact Nat.lt_of_succ_lt_succ h))
    have e2 := sv_gd_sv k (fun v u => gd (dec k v) u (G F i (dec (dec k v) u) (c + v)))
    have e3 := sv_swap (fun v u => gd k v (gd (dec k v) u (G F i (dec (dec k v) u) (c + v))))
    have e4 : sv (fun u => sv (fun v => gd k v (gd (dec k v) u (G F i (dec (dec k v) u) (c + v))))) =
        sv (fun u => sv (fun v => gd k u (gd (dec k u) v (G F i (dec (dec k u) v) (c + v))))) :=
      sv_ext _ _ (fun u => sv_ext _ _ (fun v => swap_pt F i k c u v))
    have e5 := (sv_gd_sv k (fun u v => gd (dec k u) v (G F i (dec (dec k u) v) (c + v)))).symm
    exact e1.trans (e2.trans (e3.trans (e4.trans e5)))

end Found.Pnp2756

#print axioms Found.Pnp2756.sv_ext
#print axioms Found.Pnp2756.gd_eq
#print axioms Found.Pnp2756.gd_zero
#print axioms Found.Pnp2756.gd_sv
#print axioms Found.Pnp2756.ar1
#print axioms Found.Pnp2756.tot_dec1
#print axioms Found.Pnp2756.ar2
#print axioms Found.Pnp2756.tot_dec2
#print axioms Found.Pnp2756.ar3
#print axioms Found.Pnp2756.tot_dec3
#print axioms Found.Pnp2756.ar4
#print axioms Found.Pnp2756.tot_dec4
#print axioms Found.Pnp2756.ar5
#print axioms Found.Pnp2756.tot_dec5
#print axioms Found.Pnp2756.sv_gd_ext
#print axioms Found.Pnp2756.sv_gd0
#print axioms Found.Pnp2756.sv_gd_sv
#print axioms Found.Pnp2756.skv_zero
#print axioms Found.Pnp2756.beq_self
#print axioms Found.Pnp2756.beq_eq
#print axioms Found.Pnp2756.beq_symm_false
#print axioms Found.Pnp2756.dec_comm
#print axioms Found.Pnp2756.gd_swap
#print axioms Found.Pnp2756.tot_congr
#print axioms Found.Pnp2756.dec_congr
#print axioms Found.Pnp2756.gd_congr
#print axioms Found.Pnp2756.sv_ext2
#print axioms Found.Pnp2756.SKV_congr
#print axioms Found.Pnp2756.G_congr
#print axioms Found.Pnp2756.sv_swap
#print axioms Found.Pnp2756.swap_pt
#print axioms Found.Pnp2756.g_false
