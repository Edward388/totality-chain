/-
  ym/PeakSum — T45, CL1-b3 (Band0, region of BandP, step 47m-15dy): **the grid sum of a function with one peak**.
  The ratio of the grid sums of ym/WtAve has to be within 1 + 1/(number of links) for one link.  For a function F of one variable which is even, ≥ 0 and falls on [0, ∞) no smoothness is
  needed.  With H n = F(0) + F(h) + … + F((n − 1) h):
    upper    **at any shift x the sum of F(x + a h) over a < G is at most 2 H(G)**
    lower    **if the peak lies between the points n and n + 1, the sum over n + 1 + m points is at least H(n + 2) + H(m + 1) − 2 F(0)**
  So the two differ by 2 F(0) and the tail of F, while H itself is of size (width of F)/h: a fine grid makes the ratio as near to 1 as wanted.
  The function of the cell is not put in here; BandP, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.GridIt

namespace PeakSum

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open BlockSum (sN)
open SU2Char (cN)
open GridIt (sN_cg)

theorem ad2 {a b c d : Q} (h : ratO.le a b) (k : ratO.le c d) : ratO.le (ratR.add a c) (ratR.add b d) :=
  of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ h) (to_sub ratR ratO _ _ k)) (by lib_ring)
theorem sN_mo (f g : Nat → Q) : ∀ n, (∀ a, a < n → ratO.le (f a) (g a)) → ratO.le (sN ratR f n) (sN ratR g n)
  | 0, _ => ratO.le_refl _
  | n + 1, h => ad2 (sN_mo f g n (fun a ha => h a (Nat.lt_succ_of_lt ha))) (h n (Nat.lt_succ_self n))
/-- the first term apart -/
theorem sN_f (f : Nat → Q) : ∀ n, sN ratR f (n + 1) = ratR.add (f 0) (sN ratR (fun a => f (a + 1)) n)
  | 0 => ratR.add_comm _ _
  | n + 1 => by
    show ratR.add (sN ratR f (n + 1)) (f (n + 1)) = ratR.add (f 0) (ratR.add (sN ratR (fun a => f (a + 1)) n) (f (n + 1)))
    rw [sN_f f n, ratR.add_assoc]
/-- two parts -/
theorem sN_s (f : Nat → Q) (n : Nat) : ∀ m, sN ratR f (n + m) = ratR.add (sN ratR f n) (sN ratR (fun a => f (n + a)) m)
  | 0 => by
    show sN ratR f n = ratR.add (sN ratR f n) ratR.zero
    generalize sN ratR f n = a
    lib_ring
  | m + 1 => by
    show ratR.add (sN ratR f (n + m)) (f (n + m)) = ratR.add (sN ratR f n) (ratR.add (sN ratR (fun a => f (n + a)) m) (f (n + m)))
    rw [sN_s f n m, ratR.add_assoc]

theorem cs (n : Nat) : cN ratR (n + 1) = ratR.add ratR.one (cN ratR n) := rfl

section
variable (F : Q → Q) (h : Q)

/-- the point a from x -/
def pt (x : Q) (a : Nat) : Q := ratR.add x (ratR.mul (cN ratR a) h)
/-- the sum from the shift x -/
def Su (x : Q) (n : Nat) : Q := sN ratR (fun a => F (pt h x a)) n
/-- the sum from the peak -/
def H (n : Nat) : Q := sN ratR (fun a => F (ratR.mul (cN ratR a) h)) n

theorem pt_s (x : Q) (a : Nat) : pt h x (a + 1) = pt h (ratR.add x h) a := by
  unfold pt
  rw [cs]
  generalize cN ratR a = c
  lib_ring
theorem pt_a (x : Q) (n a : Nat) : pt h x (n + a) = pt h (pt h x n) a := by
  unfold pt
  rw [SU2Char.cN_add]
  generalize cN ratR a = c
  generalize cN ratR n = d
  lib_ring
theorem su_f (x : Q) (n : Nat) : Su F h x (n + 1) = ratR.add (F x) (Su F h (ratR.add x h) n) := by
  refine (sN_f _ n).trans ?_
  have e : pt h x 0 = x := by
    show ratR.add x (ratR.mul ratR.zero h) = x
    lib_ring
  rw [e]
  exact congrArg (ratR.add (F x)) (sN_cg _ _ (fun a => congrArg F (pt_s h x a)) n)
theorem su_s (x : Q) (n m : Nat) : Su F h x (n + m) = ratR.add (Su F h x n) (Su F h (pt h x n) m) :=
  (sN_s _ n m).trans (congrArg (ratR.add (Su F h x n)) (sN_cg _ _ (fun a => congrArg F (pt_a h x n a)) m))

variable (h0 : ratO.le ratR.zero h) (F0 : ∀ u, ratO.le ratR.zero (F u)) (ev : ∀ u, F (ratR.neg u) = F u) (fa : ∀ u v, ratO.le ratR.zero u → ratO.le u v → ratO.le (F v) (F u))

theorem cn (a : Nat) : ratO.le ratR.zero (cN ratR a) := SU2CharExp.cN_nn ratR ratO RootLow.o1 a

include h0 in
theorem ch (a : Nat) : ratO.le ratR.zero (ratR.mul (cN ratR a) h) := ratO.mul_nonneg _ _ (cn a) h0

include h0 fa in
/-- the side after the peak, from above -/
theorem r_up (x : Q) (x0 : ratO.le ratR.zero x) (n : Nat) : ratO.le (Su F h x n) (H F h n) := by
  refine sN_mo _ _ n (fun a _ => fa _ _ (ch h h0 a) (of_cert ratR ratO _ _ _ x0 ?_))
  unfold pt
  generalize cN ratR a = c
  lib_ring

include h0 ev fa in
/-- the side before the peak, from above -/
theorem l_up : ∀ (n : Nat) (x : Q), (∀ m, n = m + 1 → ratO.le (pt h x m) ratR.zero) → ratO.le (Su F h x n) (H F h n)
  | 0, _, _ => ratO.le_refl _
  | n + 1, x, k => by
    rw [su_f, ratR.add_comm]
    refine ad2 (l_up n (ratR.add x h) (fun m e => ?_)) ?_
    · subst e
      rw [← pt_s]
      exact k (m + 1) rfl
    · rw [← ev x]
      refine fa _ _ (ch h h0 n) (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ (k n rfl)) ?_)
      unfold pt
      generalize cN ratR n = c
      lib_ring

/-- the points before and after the peak -/
theorem split (x : Q) : ∀ G : Nat, ∃ n m, G = n + m ∧ (∀ a, n = a + 1 → ratO.le (pt h x a) ratR.zero) ∧ (∀ a, m = a + 1 → ratO.le ratR.zero (pt h x n))
  | 0 => ⟨0, 0, rfl, (fun _ e => nomatch e), (fun _ e => nomatch e)⟩
  | G + 1 => by
    obtain ⟨n, m, e, p, q⟩ := split x G
    cases m with
    | succ m => exact ⟨n, m + 1 + 1, congrArg Nat.succ e, p, fun _ _ => q m rfl⟩
    | zero =>
      cases ratO.le_total (pt h x n) ratR.zero with
      | inl l => exact ⟨n + 1, 0, congrArg Nat.succ e, fun a k => by
          injection k with k
          subst k
          exact l, (fun _ e => nomatch e)⟩
      | inr l => exact ⟨n, 1, congrArg Nat.succ e, p, fun _ _ => l⟩

include F0 in
theorem H_mo (n : Nat) : ∀ m, ratO.le (H F h n) (H F h (n + m))
  | 0 => ratO.le_refl _
  | m + 1 => ratO.le_trans _ _ _ (H_mo n m) (of_cert ratR ratO _ _ _ (F0 (ratR.mul (cN ratR (n + m)) h)) (by
      show ratR.add (ratR.add (H F h (n + m)) (F (ratR.mul (cN ratR (n + m)) h))) (ratR.neg (H F h (n + m))) = _
      generalize H F h (n + m) = a
      generalize F (ratR.mul (cN ratR (n + m)) h) = b
      lib_ring))

include h0 F0 ev fa in
/-- **at any shift** -/
theorem upper (x : Q) (G : Nat) : ratO.le (Su F h x G) (ratR.add (H F h G) (H F h G)) := by
  obtain ⟨n, m, e, p, q⟩ := split h x G
  subst e
  rw [su_s]
  refine ad2 (ratO.le_trans _ _ _ (l_up F h h0 ev fa n x p) (H_mo F h F0 n m)) ?_
  refine ratO.le_trans _ (H F h m) _ ?_ (by
    rw [Nat.add_comm]
    exact H_mo F h F0 m n)
  cases m with
  | zero => exact ratO.le_refl _
  | succ m => exact r_up F h h0 fa _ (q m rfl) (m + 1)

/-- the sum from the peak without its first term -/
theorem H_f (n : Nat) : H F h (n + 1) = ratR.add (F (ratR.mul ratR.zero h)) (sN ratR (fun a => F (ratR.mul (cN ratR (a + 1)) h)) n) := sN_f _ n

include h0 fa in
/-- the side after the peak, from below -/
theorem r_lo (x : Q) (x0 : ratO.le ratR.zero x) (x1 : ratO.le x h) (n : Nat) : ratO.le (H F h (n + 1)) (ratR.add (F (ratR.mul ratR.zero h)) (Su F h x n)) := by
  rw [H_f]
  refine ad2 (ratO.le_refl _) (sN_mo _ _ n (fun a _ => fa _ _ (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ x0 (ch h h0 a)) ?_) (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ x1) ?_)))
  · unfold pt
    generalize cN ratR a = c
    lib_ring
  · unfold pt
    rw [cs]
    generalize cN ratR a = c
    lib_ring

include h0 ev fa in
/-- the side before the peak, from below -/
theorem l_lo : ∀ (n : Nat) (x : Q), ratO.le (pt h x n) ratR.zero → ratO.le ratR.zero (ratR.add (pt h x n) h) → ratO.le (H F h (n + 1 + 1)) (ratR.add (F (ratR.mul ratR.zero h)) (Su F h x (n + 1)))
  | 0, x, k, l => by
    have e : pt h x 0 = x := by
      show ratR.add x (ratR.mul ratR.zero h) = x
      lib_ring
    rw [e] at k l
    rw [H_f, su_f]
    refine ad2 (ratO.le_refl _) ?_
    show ratO.le (ratR.add ratR.zero (F (ratR.mul (ratR.add ratR.one ratR.zero) h))) (ratR.add (F x) ratR.zero)
    have f := fa (ratR.neg x) (ratR.mul (ratR.add ratR.one ratR.zero) h) (of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ k) (by lib_ring)) (of_cert ratR ratO _ _ _ l (by lib_ring))
    rw [ev] at f
    refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ f) ?_
    generalize F (ratR.mul (ratR.add ratR.one ratR.zero) h) = a
    lib_ring
  | n + 1, x, k, l => by
    rw [pt_s] at k l
    have ih := l_lo n (ratR.add x h) k l
    have f := fa (ratR.neg x) (ratR.mul (cN ratR (n + 1 + 1)) h) (of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ k) (nn_add ratR ratO _ _ (ch h h0 n) h0)) (by
      unfold pt
      generalize cN ratR n = c
      lib_ring)) (of_cert ratR ratO _ _ _ l (by
      unfold pt
      rw [cs, cs]
      generalize cN ratR n = c
      lib_ring))
    rw [ev] at f
    rw [su_f]
    show ratO.le (ratR.add (H F h (n + 1 + 1)) (F (ratR.mul (cN ratR (n + 1 + 1)) h))) _
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ ih) (to_sub ratR ratO _ _ f)) ?_
    generalize H F h (n + 1 + 1) = a
    generalize F (ratR.mul (cN ratR (n + 1 + 1)) h) = b
    generalize Su F h (ratR.add x h) (n + 1) = c
    generalize F (ratR.mul ratR.zero h) = d
    lib_ring

include h0 ev fa in
/-- **with the peak inside the grid** -/
theorem lower (x : Q) (n m : Nat) (k : ratO.le (pt h x n) ratR.zero) (l : ratO.le ratR.zero (ratR.add (pt h x n) h)) :
    ratO.le (ratR.add (H F h (n + 1 + 1)) (H F h (m + 1))) (ratR.add (Su F h x (n + 1 + m)) (ratR.add (F (ratR.mul ratR.zero h)) (F (ratR.mul ratR.zero h)))) := by
  have e : pt h x (n + 1) = ratR.add (pt h x n) h := by
    unfold pt
    rw [cs]
    generalize cN ratR n = c
    lib_ring
  have a := l_lo F h h0 ev fa n x k l
  have b := r_lo F h h0 fa (pt h x (n + 1)) (by rw [e]; exact l) (by
    rw [e]
    exact of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ k) (by
      generalize pt h x n = y
      lib_ring)) m
  rw [su_s]
  refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ a) (to_sub ratR ratO _ _ b)) ?_
  generalize H F h (n + 1 + 1) = a1
  generalize H F h (m + 1) = a2
  generalize Su F h x (n + 1) = a3
  generalize Su F h (pt h x (n + 1)) m = a4
  generalize F (ratR.mul ratR.zero h) = d
  lib_ring
end

end PeakSum
#print axioms PeakSum.sN_mo
#print axioms PeakSum.sN_f
#print axioms PeakSum.sN_s
#print axioms PeakSum.cs
#print axioms PeakSum.pt_s
#print axioms PeakSum.pt_a
#print axioms PeakSum.su_f
#print axioms PeakSum.su_s
#print axioms PeakSum.cn
#print axioms PeakSum.ch
#print axioms PeakSum.r_up
#print axioms PeakSum.l_up
#print axioms PeakSum.split
#print axioms PeakSum.H_mo
#print axioms PeakSum.upper
#print axioms PeakSum.H_f
#print axioms PeakSum.r_lo
#print axioms PeakSum.l_lo
#print axioms PeakSum.lower
#print axioms PeakSum.ad2
