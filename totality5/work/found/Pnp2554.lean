/-
  T330 piece 2554. found/Pnp2554 -- W37 attack (pp), step 5g: depth-2 MOD_6 computing AND_n needs about sqrt n gates.
  Any depth-2 circuit with t MOD_6-type bottom gates g_i(x) = f_i (sum_j a_i(j) x_j mod 6) (any gate functions f_i,
  any weights a_i) and any top A (N mod 2, N mod 3), N = c + #{true gates}, that computes AND_n satisfies
  n < (2 t + 3^k)(t + 1) for every k with t < 2 3^k (and_lower). Proof: fix the inputs past n' = (2t + 3^k)(t + 1) to
  true (sw_split: the gates on the first n' inputs are again of this form, with shifted gate functions; AND_n becomes
  AND_n'), then treat every gate as large in Pnp2553.acc2_and with Gs the list of weights, G = 1, d = 0, s = 1.
    * swl, sw_eq, sw_wcong, sw_split, ext, ext_lo, ext_hi, and_split, and_ext1, rgate, rg_val, sum_rg, gsBG, ixF,
      Matches, mt_cons, mt_all, big_ix, sum_big_eq, and_lower.
  CIC dependence: none.
-/
import found.Pnp2553
namespace Found.Pnp2554
set_option autoImplicit false
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccKillT (BG Lk)
open LibAccGenWin (gA)
open LibAccLucasT (pw3)
open Found.Pnp2468 (andB shx)
open Found.Pnp2492 (S3)
open Found.Pnp2496 (par m3)
open Found.Pnp2530 (sumH)
open Found.Pnp2553 (bigG smallG BigIx SmallSp acc2_and)

theorem sw_wcong (a b : Nat -> Nat) (h : forall m, a m = b m) (x : Nat -> Bool) : forall n, sw a x n = sw b x n
  | 0 => rfl
  | n + 1 => by
    show sw a x n + cond (x n) (a n) 0 = sw b x n + cond (x n) (b n) 0
    rw [sw_wcong a b h x n, h n]

theorem sw_xcong (a : Nat -> Nat) (x y : Nat -> Bool) : forall n, (forall k, k < n -> x k = y k) -> sw a x n = sw a y n
  | 0, _ => rfl
  | n + 1, h => by
    show sw a x n + cond (x n) (a n) 0 = sw a y n + cond (y n) (a n) 0
    rw [sw_xcong a x y n (fun k hk => h k (Nat.lt_succ_of_lt hk)), h n (Nat.lt_succ_self n)]

theorem sw_split (a : Nat -> Nat) (x : Nat -> Bool) (n : Nat) : forall r,
    sw a x (n + r) = sw a x n + sw (fun i => a (n + i)) (fun i => x (n + i)) r
  | 0 => rfl
  | r + 1 => by
    show sw a x (n + r) + cond (x (n + r)) (a (n + r)) 0 = sw a x n + (sw (fun i => a (n + i)) (fun i => x (n + i)) r +
      cond (x (n + r)) (a (n + r)) 0)
    rw [sw_split a x n r, Nat.add_assoc]

/-- y on the first n inputs, true after. -/
def ext (n : Nat) (y : Nat -> Bool) (i : Nat) : Bool := cond (Nat.blt i n) (y i) true

theorem ext_lo (n : Nat) (y : Nat -> Bool) (i : Nat) (h : i < n) : ext n y i = y i := by
  show cond (Nat.blt i n) (y i) true = y i
  rw [show Nat.blt i n = true from Nat.ble_eq_true_of_le h]; rfl

theorem ext_hi (n : Nat) (y : Nat -> Bool) (i : Nat) : ext n y (n + i) = true := by
  show cond (Nat.blt (n + i) n) (y (n + i)) true = true
  cases hb : Nat.blt (n + i) n with
  | false => rfl
  | true =>
    have h1 : n + i + 1 <= n := Nat.le_of_ble_eq_true hb
    exact absurd (Nat.le_trans (Nat.le_add_right (n + 1) i) (by rw [Nat.add_right_comm]; exact h1)) (Nat.not_succ_le_self n)

theorem and_true_iff : forall (n : Nat) (x : Nat -> Bool), (forall j, j < n -> x j = true) -> andB n x = true
  | 0, _, _ => rfl
  | n + 1, x, h => by
    show (x 0 && andB n (shx x)) = true
    rw [h 0 (Nat.zero_lt_succ n), and_true_iff n (shx x) (fun j hj => h (j + 1) (Nat.succ_lt_succ hj))]; rfl

theorem and_split (n : Nat) (y : Nat -> Bool) : forall r, andB (n + r) (ext n y) = andB n y := by
  intro r
  cases hy : andB n y with
  | true =>
    refine and_true_iff (n + r) _ (fun j hj => ?_)
    cases hb : Nat.blt j n with
    | true =>
      have hj' : j < n := Nat.le_of_ble_eq_true hb
      rw [ext_lo n y j hj']
      exact Found.Pnp2532.and_all n y hy j hj'
    | false =>
      show cond (Nat.blt j n) (y j) true = true
      rw [hb]; rfl
  | false =>
    cases hx : andB (n + r) (ext n y) with
    | false => rfl
    | true =>
      have h2 : andB n y = true := by
        rw [Found.Pnp2532.and_ext n y (ext n y) (fun j hj => (ext_lo n y j hj).symm)]
        exact and_true_iff n _ (fun j hj => Found.Pnp2532.and_all (n + r) _ hx j (Nat.lt_of_lt_of_le hj (Nat.le_add_right n r)))
      rw [hy] at h2; exact h2.symm

/-- The gate restricted to the first n inputs, the rest fixed to true. -/
def rgate (n r : Nat) (g : Prod (Nat -> Bool) (Nat -> Nat)) : Prod (Nat -> Bool) (Nat -> Nat) :=
  (fun v => g.1 (md 6 (v + sw (fun i => g.2 (n + i)) (fun _ => true) r)), g.2)

theorem rg_val (n r : Nat) (g : Prod (Nat -> Bool) (Nat -> Nat)) (y : Nat -> Bool) :
    smallG n (rgate n r g) y = smallG (n + r) g (ext n y) := by
  show g.1 (md 6 (md 6 (sw g.2 y n) + sw (fun i => g.2 (n + i)) (fun _ => true) r)) = g.1 (md 6 (sw g.2 (ext n y) (n + r)))
  rw [sw_split, sw_xcong g.2 (ext n y) y n (fun k hk => ext_lo n y k hk),
    sw_xcong (fun i => g.2 (n + i)) (fun i => ext n y (n + i)) (fun _ => true) r (fun k _ => ext_hi n y k),
    LibMod.md_add_l (Nat.zero_lt_succ 5)]

theorem sum_rg (n r : Nat) (y : Nat -> Bool) : forall gs : List (Prod (Nat -> Bool) (Nat -> Nat)),
    sumH y ((gs.map (rgate n r)).map (smallG n)) = sumH (ext n y) (gs.map (smallG (n + r)))
  | [] => rfl
  | g :: gs => by
    show cond (smallG n (rgate n r g) y) (sumH y ((gs.map (rgate n r)).map (smallG n)) + 1)
        (sumH y ((gs.map (rgate n r)).map (smallG n))) =
      cond (smallG (n + r) g (ext n y)) (sumH (ext n y) (gs.map (smallG (n + r))) + 1) (sumH (ext n y) (gs.map (smallG (n + r))))
    rw [rg_val, sum_rg n r y gs]

def gsBG (gs : List (Prod (Nat -> Bool) (Nat -> Nat))) : List BG := gs.map (fun g => (0, (g.2, fun _ => 0)))

def ixF : List (Prod (Nat -> Bool) (Nat -> Nat)) -> Nat -> List (Prod (Nat -> Bool) Nat)
  | [], _ => []
  | g :: gs, j => (g.1, j) :: ixF gs (j + 1)

def Matches (G : List BG) : Nat -> List (Prod (Nat -> Bool) (Nat -> Nat)) -> Prop
  | _, [] => True
  | j, g :: gs => (forall m, gA G j m = g.2 m) /\ Matches G (j + 1) gs

theorem mt_cons (h : BG) (G : List BG) : forall (gs : List (Prod (Nat -> Bool) (Nat -> Nat))) (j : Nat),
    Matches G j gs -> Matches (h :: G) (j + 1) gs
  | [], _, _ => trivial
  | _ :: gs, j, hm => ⟨hm.1, mt_cons h G gs (j + 1) hm.2⟩

theorem mt_all : forall gs : List (Prod (Nat -> Bool) (Nat -> Nat)), Matches (gsBG gs) 0 gs
  | [] => trivial
  | _ :: gs => ⟨fun _ => rfl, mt_cons _ _ gs 0 (mt_all gs)⟩

theorem big_ix (m : Nat) : forall (gs : List (Prod (Nat -> Bool) (Nat -> Nat))) (j : Nat), j + gs.length <= m ->
    BigIx m (ixF gs j)
  | [], _, _ => trivial
  | _ :: gs, j, h => ⟨Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self j)
      (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) j)) h,
      big_ix m gs (j + 1) (by rw [Nat.add_right_comm]; exact h)⟩

theorem sum_big_eq (G : List BG) (n : Nat) (x : Nat -> Bool) : forall (gs : List (Prod (Nat -> Bool) (Nat -> Nat))) (j : Nat),
    Matches G j gs -> sumH x ((ixF gs j).map (bigG G n)) = sumH x (gs.map (smallG n))
  | [], _, _ => rfl
  | g :: gs, j, hm => by
    show cond (g.1 (md 6 (sw (gA G j) x n))) (sumH x ((ixF gs (j + 1)).map (bigG G n)) + 1)
        (sumH x ((ixF gs (j + 1)).map (bigG G n))) =
      cond (g.1 (md 6 (sw g.2 x n))) (sumH x (gs.map (smallG n)) + 1) (sumH x (gs.map (smallG n)))
    rw [sw_wcong (gA G j) g.2 hm.1, sum_big_eq G n x gs (j + 1) hm.2]

theorem len_map' {A B : Type} (f : A -> B) : forall l : List A, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_map' f l)

theorem lt_or_add : forall a b : Nat, a < b \/ exists r, a = b + r
  | 0, 0 => Or.inr ⟨0, rfl⟩
  | a + 1, 0 => Or.inr ⟨a + 1, (Nat.zero_add _).symm⟩
  | 0, b + 1 => Or.inl (Nat.zero_lt_succ b)
  | a + 1, b + 1 => match lt_or_add a b with
    | Or.inl h => Or.inl (Nat.succ_lt_succ h)
    | Or.inr ⟨r, h⟩ => Or.inr ⟨r, (congrArg Nat.succ h).trans (Nat.succ_add b r).symm⟩

/-- **Depth-2 MOD_6 computing AND_n needs about sqrt n gates**: n < (2t + 3^k)(t + 1) whenever t < 2 3^k. -/
theorem and_lower (n k c : Nat) (gs : List (Prod (Nat -> Bool) (Nat -> Nat))) (hk : gs.length < 2 * pw3 k)
    (A : Bool -> S3 -> Bool)
    (h : forall x : Nat -> Bool, A (par (c + sumH x (gs.map (smallG n)))) (m3 (c + sumH x (gs.map (smallG n)))) = andB n x) :
    n < (2 * gs.length + pw3 k) * (gs.length + 1) := by
  cases lt_or_add n ((2 * gs.length + pw3 k) * (gs.length + 1)) with
  | inl hl => exact hl
  | inr hge =>
    have ⟨r, hr⟩ := hge
    subst hr
    exfalso
    have hl1 : (gs.map (rgate ((2 * gs.length + pw3 k) * (gs.length + 1)) r)).length = gs.length := len_map' _ gs
    have hl2 : (gsBG (gs.map (rgate ((2 * gs.length + pw3 k) * (gs.length + 1)) r))).length = gs.length :=
      (len_map' _ _).trans hl1
    have en : Lk (gsBG (gs.map (rgate ((2 * gs.length + pw3 k) * (gs.length + 1)) r))) k *
        (((gsBG (gs.map (rgate ((2 * gs.length + pw3 k) * (gs.length + 1)) r))).length + 1) * 1) =
        (2 * gs.length + pw3 k) * (gs.length + 1) := by
      show (2 * (gsBG (gs.map (rgate ((2 * gs.length + pw3 k) * (gs.length + 1)) r))).length + pw3 k) *
        (((gsBG (gs.map (rgate ((2 * gs.length + pw3 k) * (gs.length + 1)) r))).length + 1) * 1) = _
      rw [hl2, Nat.mul_one]
    refine acc2_and (gsBG (gs.map (rgate ((2 * gs.length + pw3 k) * (gs.length + 1)) r))) k 1 0 1 c
      (by rw [hl2]; exact hk)
      (ixF (gs.map (rgate ((2 * gs.length + pw3 k) * (gs.length + 1)) r)) 0)
      (big_ix _ _ 0 (by rw [Nat.zero_add, hl2, hl1]; exact Nat.le_refl _)) [] trivial A
      (by show 0 < 1; exact Nat.zero_lt_one) (Nat.le_refl 1) (fun x => ?_)
    rw [en, Found.Pnp2548.sumH_app,
      sum_big_eq _ _ x _ 0 (mt_all (gs.map (rgate ((2 * gs.length + pw3 k) * (gs.length + 1)) r))),
      sum_rg, ← and_split ((2 * gs.length + pw3 k) * (gs.length + 1)) x r]
    exact h _
end Found.Pnp2554

#print axioms Found.Pnp2554.sw_wcong
#print axioms Found.Pnp2554.sw_xcong
#print axioms Found.Pnp2554.sw_split
#print axioms Found.Pnp2554.ext_lo
#print axioms Found.Pnp2554.ext_hi
#print axioms Found.Pnp2554.and_true_iff
#print axioms Found.Pnp2554.and_split
#print axioms Found.Pnp2554.rg_val
#print axioms Found.Pnp2554.sum_rg
#print axioms Found.Pnp2554.mt_cons
#print axioms Found.Pnp2554.mt_all
#print axioms Found.Pnp2554.big_ix
#print axioms Found.Pnp2554.sum_big_eq
#print axioms Found.Pnp2554.len_map'
#print axioms Found.Pnp2554.lt_or_add
#print axioms Found.Pnp2554.and_lower
