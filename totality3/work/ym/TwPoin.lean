/-
  ym/TwPoin — T45, CL1-b3, step 1: the background V of the singly twisted box has no zero modes.  V acts on each colour component by
  signs: every component changes sign around the direction 1 or the direction 2.  On a circle of n sites with one sign change
      4 Σ f² ≤ n² Σ (difference of neighbours)²,
  a Poincaré inequality for all f, constants included.
    cs         (Σ e)² ≤ m Σ e²
    line       4 g(x)² ≤ n Σ_{y<n} (g(y+1) − g(y))² when g(n) = −g(0)
    circ       **the circle**, with the sign on the link that leaves the site 0, as in ym/BgPlaq.bg
    box1, box2 **the box** of side 2^k in the directions 1 and 2
  Lean 4 core only, no axioms.
-/
import ym.BgPlaq

namespace TwPoin

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing SphPos
open TwistBox RpPlaq BoxFlux
open ExpProdE (sumR)
open SU2Char (cN)

/-! ## sums -/

theorem ex_add : ∀ x n : Nat, x ≤ n → ∃ j, n = x + j
  | 0, n, _ => ⟨n, (Nat.zero_add n).symm⟩
  | x + 1, 0, h => absurd h (Nat.not_succ_le_zero x)
  | x + 1, n + 1, h => by
    obtain ⟨j, e⟩ := ex_add x n (Nat.le_of_succ_le_succ h)
    exact ⟨j, (congrArg Nat.succ e).trans (Nat.add_right_comm x j 1)⟩

theorem sum_ext (f g : Nat → Q) : ∀ n, (∀ x, x < n → f x = g x) → sumR ratR f n = sumR ratR g n
  | 0, _ => rfl
  | n + 1, h => by
    show ratR.add (sumR ratR f n) (f n) = ratR.add (sumR ratR g n) (g n)
    rw [sum_ext f g n (fun x hx => h x (Nat.lt_succ_of_lt hx)), h n (Nat.lt_succ_self n)]

theorem sum_le (f : Nat → Q) (c : Q) : ∀ n, (∀ x, x < n → ratO.le (f x) c) → ratO.le (sumR ratR f n) (ratR.mul (cN ratR n) c)
  | 0, _ => R2aAbs.leq ratR ratO _ _ (by
      show ratR.zero = ratR.mul ratR.zero c
      lib_ring)
  | n + 1, h => by
    refine ratO.le_trans _ _ _ (ratO.add_le_add _ _ _ _ (sum_le f c n (fun x hx => h x (Nat.lt_succ_of_lt hx))) (h n (Nat.lt_succ_self n))) (R2aAbs.leq ratR ratO _ _ ?_)
    show _ = ratR.mul (ratR.add ratR.one (cN ratR n)) c
    lib_ring

def sq (x : Q) : Q := ratR.mul x x

theorem lin (e : Nat → Q) (a : Q) : ∀ m, ratO.le ratR.zero (ratR.add (ratR.add (sumR ratR (fun y => sq (e y)) m) (ratR.mul (cN ratR m) (sq a)))
    (ratR.neg (ratR.add (ratR.mul a (sumR ratR e m)) (ratR.mul a (sumR ratR e m)))))
  | 0 => R2aAbs.leq ratR ratO _ _ (by
      show ratR.zero = ratR.add (ratR.add ratR.zero (ratR.mul ratR.zero (sq a))) (ratR.neg (ratR.add (ratR.mul a ratR.zero) (ratR.mul a ratR.zero)))
      lib_ring)
  | m + 1 => by
    refine ratO.le_trans _ _ _ (UVRec.nn_add ratR ratO _ _ (lin e a m) (sq0 (ratR.add (e m) (ratR.neg a)))) (R2aAbs.leq ratR ratO _ _ ?_)
    show _ = ratR.add (ratR.add (ratR.add (sumR ratR (fun y => sq (e y)) m) (sq (e m))) (ratR.mul (ratR.add ratR.one (cN ratR m)) (sq a)))
      (ratR.neg (ratR.add (ratR.mul a (ratR.add (sumR ratR e m) (e m))) (ratR.mul a (ratR.add (sumR ratR e m) (e m)))))
    generalize sumR ratR (fun y => sq (e y)) m = q
    generalize sumR ratR e m = s
    generalize cN ratR m = n
    generalize e m = x
    unfold sq
    lib_ring

/-- **the square of a sum** -/
theorem cs (e : Nat → Q) : ∀ m, ratO.le (sq (sumR ratR e m)) (ratR.mul (cN ratR m) (sumR ratR (fun y => sq (e y)) m))
  | 0 => R2aAbs.leq ratR ratO _ _ (by
      show ratR.mul ratR.zero ratR.zero = ratR.mul ratR.zero ratR.zero
      rfl)
  | m + 1 => by
    have a := UVRec.to_sub ratR ratO _ _ (cs e m)
    have b := lin e (e m) m
    show ratO.le (sq (ratR.add (sumR ratR e m) (e m))) (ratR.mul (ratR.add ratR.one (cN ratR m)) (ratR.add (sumR ratR (fun y => sq (e y)) m) (sq (e m))))
    generalize sumR ratR (fun y => sq (e y)) m = q at a b ⊢
    generalize sumR ratR e m = s at a b ⊢
    generalize cN ratR m = n at a b ⊢
    generalize e m = x at a b ⊢
    refine UVRec.of_cert ratR ratO _ _ _ (UVRec.nn_add ratR ratO _ _ a b) ?_
    unfold sq
    lib_ring

/-! ## the line -/

/-- the increments, with the opposite sign before x -/
def ey (g : Nat → Q) (x y : Nat) : Q := if y < x then ratR.neg (ratR.add (g (y + 1)) (ratR.neg (g y))) else ratR.add (g (y + 1)) (ratR.neg (g y))

theorem ey_sq (g : Nat → Q) (x y : Nat) : sq (ey g x y) = sq (ratR.add (g (y + 1)) (ratR.neg (g y))) := by
  unfold ey sq
  cases Nat.decLt y x with
  | isTrue h =>
    rw [if_pos h]
    lib_ring
  | isFalse h => rw [if_neg h]

theorem s1 (g : Nat → Q) (x : Nat) : ∀ m, m ≤ x → sumR ratR (ey g x) m = ratR.neg (ratR.add (g m) (ratR.neg (g 0)))
  | 0, _ => by
    show ratR.zero = _
    lib_ring
  | m + 1, h => by
    show ratR.add (sumR ratR (ey g x) m) (ey g x m) = _
    rw [s1 g x m (Nat.le_of_succ_le h), show ey g x m = ratR.neg (ratR.add (g (m + 1)) (ratR.neg (g m))) from if_pos h]
    lib_ring

theorem s2 (g : Nat → Q) (x : Nat) : ∀ j, sumR ratR (ey g x) (x + j) = ratR.add (ratR.add (g (x + j)) (ratR.neg (g x))) (ratR.neg (ratR.add (g x) (ratR.neg (g 0))))
  | 0 => by
    show sumR ratR (ey g x) x = ratR.add (ratR.add (g x) (ratR.neg (g x))) (ratR.neg (ratR.add (g x) (ratR.neg (g 0))))
    rw [s1 g x x (Nat.le_refl x)]
    lib_ring
  | j + 1 => by
    show ratR.add (sumR ratR (ey g x) (x + j)) (ey g x (x + j)) = ratR.add (ratR.add (g (x + j + 1)) (ratR.neg (g x))) (ratR.neg (ratR.add (g x) (ratR.neg (g 0))))
    rw [s2 g x j, show ey g x (x + j) = ratR.add (g (x + j + 1)) (ratR.neg (g (x + j))) from
      if_neg (fun h => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h (Nat.le_add_right x j)))]
    lib_ring

/-- the energy of a line -/
def en (g : Nat → Q) (n : Nat) : Q := sumR ratR (fun y => sq (ratR.add (g (y + 1)) (ratR.neg (g y)))) n

/-- **one site of a line with a sign change** -/
theorem line (g : Nat → Q) (n : Nat) (hg : g n = ratR.neg (g 0)) (x : Nat) (hx : x < n) : ratO.le (ratR.mul (cN ratR 4) (sq (g x))) (ratR.mul (cN ratR n) (en g n)) := by
  obtain ⟨j, e⟩ := ex_add x n (Nat.le_of_lt hx)
  have c := cs (ey g x) n
  have s : sumR ratR (ey g x) n = ratR.neg (ratR.add (g x) (g x)) := by
    have t := s2 g x j
    rw [← e, hg] at t
    rw [t]
    lib_ring
  rw [s, ExpProdE.sumR_ext ratR _ _ (fun y => ey_sq g x y) n] at c
  refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ ?_) c
  show ratR.mul (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one (ratR.add ratR.one ratR.zero)))) _ = _
  unfold sq
  lib_ring

theorem line_sum (g : Nat → Q) (n : Nat) (hg : g n = ratR.neg (g 0)) :
    ratO.le (ratR.mul (cN ratR 4) (sumR ratR (fun x => sq (g x)) n)) (ratR.mul (ratR.mul (cN ratR n) (cN ratR n)) (en g n)) := by
  rw [← ExpProdE.sumR_smul]
  refine ratO.le_trans _ _ _ (sum_le _ _ n (fun x hx => line g n hg x hx)) (R2aAbs.leq ratR ratO _ _ ?_)
  lib_ring

/-! ## the circle -/

/-- the sign of the link that leaves x -/
def sx (x : Nat) : Q := cond (Nat.beq x 0) (ratR.neg ratR.one) ratR.one

/-- the unrolled function -/
def ur (f : Nat → Q) (n : Nat) : Nat → Q
  | 0 => f 0
  | x + 1 => ratR.neg (f (if x + 1 = n then 0 else x + 1))

theorem ur_n (f : Nat → Q) (m : Nat) : ur f (m + 1) (m + 1) = ratR.neg (ur f (m + 1) 0) := by
  show ratR.neg (f (if m + 1 = m + 1 then 0 else m + 1)) = ratR.neg (f 0)
  rw [if_pos rfl]

theorem ur_sq (f : Nat → Q) (n : Nat) : ∀ x, x < n → sq (ur f n x) = sq (f x)
  | 0, _ => rfl
  | x + 1, h => by
    show sq (ratR.neg (f (if x + 1 = n then 0 else x + 1))) = _
    rw [if_neg (fun e => Nat.lt_irrefl n (by rw [e] at h; exact h))]
    unfold sq
    lib_ring

theorem ur_d (f : Nat → Q) (n : Nat) : ∀ x, x < n →
    sq (ratR.add (ur f n (x + 1)) (ratR.neg (ur f n x))) = sq (ratR.add (ratR.mul (sx x) (f (inc n x))) (ratR.neg (f x)))
  | 0, _ => by
    show sq (ratR.add (ratR.neg (f (inc n 0))) (ratR.neg (f 0))) = sq (ratR.add (ratR.mul (ratR.neg ratR.one) (f (inc n 0))) (ratR.neg (f 0)))
    unfold sq
    lib_ring
  | x + 1, h => by
    show sq (ratR.add (ratR.neg (f (inc n (x + 1)))) (ratR.neg (ratR.neg (f (if x + 1 = n then 0 else x + 1))))) =
      sq (ratR.add (ratR.mul ratR.one (f (inc n (x + 1)))) (ratR.neg (f (x + 1))))
    rw [if_neg (fun e => Nat.lt_irrefl n (by rw [e] at h; exact h))]
    unfold sq
    lib_ring

/-- **the circle with one sign change** -/
theorem circ (f : Nat → Q) : ∀ n, ratO.le (ratR.mul (cN ratR 4) (sl (fun x => sq (f x)) (rg n)))
    (ratR.mul (ratR.mul (cN ratR n) (cN ratR n)) (sl (fun x => sq (ratR.add (ratR.mul (sx x) (f (inc n x))) (ratR.neg (f x)))) (rg n)))
  | 0 => R2aAbs.leq ratR ratO _ _ (by
      show ratR.mul (cN ratR 4) ratR.zero = ratR.mul (ratR.mul (cN ratR 0) (cN ratR 0)) ratR.zero
      lib_ring)
  | m + 1 => by
    have l := line_sum (ur f (m + 1)) (m + 1) (ur_n f m)
    unfold en at l
    rw [sl_rg, sl_rg, ← sum_ext _ _ (m + 1) (ur_sq f (m + 1)), ← sum_ext _ _ (m + 1) (ur_d f (m + 1))]
    exact l

/-! ## the box -/

theorem sl_sts (F : St → Q) (k : Nat) : sl F (sts k) =
    sl (fun a => sl (fun b => sl (fun c => sl (fun d => F (a, b, c, d)) (rg (2 ^ (k + 1)))) (rg (2 ^ k))) (rg (2 ^ k))) (rg (2 ^ k)) := by
  unfold sts
  rw [sl_fm]
  refine sl_ext _ _ _ (fun a _ => ?_)
  rw [sl_fm]
  refine sl_ext _ _ _ (fun b _ => ?_)
  rw [sl_fm]
  refine sl_ext _ _ _ (fun c _ => ?_)
  rw [sl_fm]
  exact sl_ext _ _ _ (fun d _ => sl_one _ _)

/-- an inequality of sums, summand by summand -/
theorem lift {A : Type} (c c' : Q) (F G : A → Q) (l : List A) (h : ∀ a, ratO.le (ratR.mul c (F a)) (ratR.mul c' (G a))) :
    ratO.le (ratR.mul c (sl F l)) (ratR.mul c' (sl G l)) := by
  rw [← sl_mul, ← sl_mul]
  exact sl_le _ _ _ (fun a _ => h a)

theorem sts2 (F : St → Q) (k : Nat) : sl F (sts k) =
    sl (fun a => sl (fun b => sl (fun d => sl (fun c => F (a, b, c, d)) (rg (2 ^ k))) (rg (2 ^ (k + 1)))) (rg (2 ^ k))) (rg (2 ^ k)) :=
  (sl_sts F k).trans (sl_ext _ _ _ (fun a _ => sl_ext _ _ _ (fun b _ => sl_swap (fun c d => F (a, b, c, d)) _ _)))

theorem sts1 (F : St → Q) (k : Nat) : sl F (sts k) =
    sl (fun a => sl (fun c => sl (fun d => sl (fun b => F (a, b, c, d)) (rg (2 ^ k))) (rg (2 ^ (k + 1)))) (rg (2 ^ k))) (rg (2 ^ k)) :=
  (sl_sts F k).trans (sl_ext _ _ _ (fun a _ => (sl_swap (fun b c => sl (fun d => F (a, b, c, d)) (rg (2 ^ (k + 1)))) _ _).trans
    (sl_ext _ _ _ (fun c _ => sl_swap (fun b d => F (a, b, c, d)) _ _))))

/-- **a component that changes sign around the direction 1** -/
theorem box1 (k : Nat) (f : St → Q) : ratO.le (ratR.mul (cN ratR 4) (sl (fun z => sq (f z)) (sts k)))
    (ratR.mul (ratR.mul (cN ratR (2 ^ k)) (cN ratR (2 ^ k))) (sl (fun z => sq (ratR.add (ratR.mul (sx z.2.1) (f (up k z 1))) (ratR.neg (f z)))) (sts k))) := by
  rw [sts1, sts1]
  exact lift _ _ _ _ _ (fun a => lift _ _ _ _ _ (fun c => lift _ _ _ _ _ (fun d => circ (fun b => f (a, b, c, d)) (2 ^ k))))

/-- **a component that changes sign around the direction 2** -/
theorem box2 (k : Nat) (f : St → Q) : ratO.le (ratR.mul (cN ratR 4) (sl (fun z => sq (f z)) (sts k)))
    (ratR.mul (ratR.mul (cN ratR (2 ^ k)) (cN ratR (2 ^ k))) (sl (fun z => sq (ratR.add (ratR.mul (sx z.2.2.1) (f (up k z 2))) (ratR.neg (f z)))) (sts k))) := by
  rw [sts2, sts2]
  exact lift _ _ _ _ _ (fun a => lift _ _ _ _ _ (fun b => lift _ _ _ _ _ (fun d => circ (fun c => f (a, b, c, d)) (2 ^ k))))

end TwPoin

#print axioms TwPoin.cs
#print axioms TwPoin.line
#print axioms TwPoin.circ
#print axioms TwPoin.box1
#print axioms TwPoin.box2
