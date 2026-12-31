/-
  ym/LoopCov — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14x2): the value of the diagonal of ym/LoopDiag for the trivial configuration is the same in two boxes.
  f : Lk → Lk' maps the links of one box to those of another, and the steps at l to the steps at f l with the same coefficients; the quaternions may be different.
    pn_r     the paths of n steps at l go to the paths of n steps at f l, with the same coefficients
    pn_e     the ends of the paths of n steps at l are in the set N n l, if N contains l and grows with the steps
    same     **if x in N n l and f x = f l imply x = l, then Σ c over the closed paths of n steps is the same at l and at f l**
    diff     **so the diagonals of Sⁿ in two configurations on the two boxes differ by at most 4 Σ |c| |Im q|² of the one plus the same for the other**: the constant cancels
  For the covering of the half box by the full box the condition on N says that the side is larger than the reach of the paths; this example is not written here.
  DefClos.FamB, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.LoopDiag

namespace LoopCov

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open TwistGap SheetSum UVRec GaussSum CellLoss CurlVar LoopDiag
open CurlOp (Ab at1 rv ab_add)
open SmoothCov (av)

section
variable {Lk Lk' : Type} (f : Lk → Lk')

/-- the same coefficients, and the ends mapped by f -/
def Rl : List (Q × H4 Q × Lk) → List (Q × H4 Q × Lk') → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | e :: k, e' :: k' => e.1 = e'.1 ∧ f e.2.2 = e'.2.2 ∧ Rl k k'

theorem ap_r (c : Q) (q q' : H4 Q) (r : List (Q × H4 Q × Lk)) (r' : List (Q × H4 Q × Lk')) (hr : Rl f r r') : ∀ k k', Rl f k k' → Rl f (ap c q k r) (ap c q' k' r')
  | [], [], _ => hr
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | e :: k, e' :: k', h => ⟨congrArg (ratR.mul c) h.1, h.2.1, ap_r c q q' r r' hr k k' h.2.2⟩

theorem cp_r (F : Lk → List (Q × H4 Q × Lk)) (F' : Lk' → List (Q × H4 Q × Lk')) (hF : ∀ l, Rl f (F l) (F' (f l))) : ∀ s s', Rl f s s' → Rl f (cp F s) (cp F' s')
  | [], [], _ => trivial
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim
  | e :: s, e' :: s', h => by
    have a := ap_r f e.1 e.2.1 e'.2.1 _ _ (cp_r F F' hF s s' h.2.2) _ _ (hF e.2.2)
    rw [h.2.1] at a
    show Rl f (ap e.1 e.2.1 (F e.2.2) (cp F s)) (ap e'.1 e'.2.1 (F' e'.2.2) (cp F' s'))
    rw [← h.1]
    exact a

variable (st : Lk → List (Q × H4 Q × Lk)) (st' : Lk' → List (Q × H4 Q × Lk')) (hs : ∀ l, Rl f (st l) (st' (f l)))

include hs in
/-- **the paths of n steps** -/
theorem pn_r : ∀ n l, Rl f (pn st n l) (pn st' n (f l))
  | 0, _ => ⟨rfl, rfl, trivial⟩
  | n + 1, l => cp_r f _ _ (pn_r n) _ _ (hs l)

/-- all ends are in a set -/
def Ed (S : Lk → Prop) : List (Q × H4 Q × Lk) → Prop
  | [] => True
  | e :: k => S e.2.2 ∧ Ed S k

theorem ap_e (S : Lk → Prop) (c : Q) (q : H4 Q) (r : List (Q × H4 Q × Lk)) (hr : Ed S r) : ∀ k, Ed S k → Ed S (ap c q k r)
  | [], _ => hr
  | _ :: k, h => ⟨h.1, ap_e S c q r hr k h.2⟩

theorem cp_e (S : Lk → Prop) (F : Lk → List (Q × H4 Q × Lk)) : ∀ s, Ed (fun x => Ed S (F x)) s → Ed S (cp F s)
  | [], _ => trivial
  | e :: s, h => ap_e S e.1 e.2.1 _ (cp_e S F s h.2) _ h.1

theorem ed_mo (S T : Lk → Prop) (h : ∀ x, S x → T x) : ∀ k, Ed S k → Ed T k
  | [], _ => trivial
  | _ :: k, g => ⟨h _ g.1, ed_mo S T h k g.2⟩

variable (N : Nat → Lk → Lk → Prop) (N0 : ∀ l, N 0 l l) (N1 : ∀ n l, Ed (fun x => ∀ y, N n x y → N (n + 1) l y) (st l))

include N0 N1 in
/-- **the ends** -/
theorem pn_e : ∀ n l, Ed (N n l) (pn st n l)
  | 0, l => ⟨N0 l, trivial⟩
  | n + 1, l => cp_e _ _ _ (ed_mo _ _ (fun x hx => ed_mo _ _ hx _ (pn_e n x)) _ (N1 n l))

variable (dq : ∀ a b : Lk, Decidable (a = b)) (dq' : ∀ a b : Lk', Decidable (a = b))

theorem ce_r (l : Lk) (S : Lk → Prop) (hS : ∀ x, S x → f x = f l → x = l) : ∀ k k', Rl f k k' → Ed S k → ce dq l (fun e => e.1) k = ce dq' (f l) (fun e => e.1) k'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim
  | e :: k, e' :: k', h, g => by
    show ratR.add (at1 dq e.2.2 l e.1) (ce dq l (fun e => e.1) k) = ratR.add (at1 dq' e'.2.2 (f l) e'.1) (ce dq' (f l) (fun e => e.1) k')
    rw [ce_r l S hS k k' h.2.2 g.2]
    refine congrArg (fun t => ratR.add t _) ?_
    unfold at1
    cases dq e.2.2 l with
    | isTrue a =>
      cases dq' e'.2.2 (f l) with
      | isTrue _ => exact h.1
      | isFalse b => exact (b (h.2.1.symm.trans (congrArg f a))).elim
    | isFalse a =>
      cases dq' e'.2.2 (f l) with
      | isTrue b => exact (a (hS _ g.1 (h.2.1.trans b))).elim
      | isFalse _ => rfl

include hs N0 N1 in
/-- **the same constant** -/
theorem same (n : Nat) (l : Lk) (hN : ∀ x, N n l x → f x = f l → x = l) : ce dq l (fun e => e.1) (pn st n l) = ce dq' (f l) (fun e => e.1) (pn st' n (f l)) :=
  ce_r f dq dq' l (N n l) hN _ _ (pn_r f st st' hs n l) (pn_e st N N0 N1 n l)

include hs N0 N1 in
/-- **the difference of the diagonals** -/
theorem diff (hu : ∀ l, Uq (st l)) (hu' : ∀ l, Uq (st' l)) (ac : Q → Q) (ha : ∀ c, Ab c (ac c)) (n : Nat) (l : Lk) (hN : ∀ x, N n l x → f x = f l → x = l) :
    Ab (ratR.add (t3 (fun v => vl (fun x => av dq x l v) (pn st n l))) (ratR.neg (t3 (fun v => vl (fun x => av dq' x (f l) v) (pn st' n (f l))))))
      (ratR.add (h4 (ce dq l (fun e => ratR.mul (ac e.1) (nr ratR e.2.1.v)) (pn st n l))) (h4 (ce dq' (f l) (fun e => ratR.mul (ac e.1) (nr ratR e.2.1.v)) (pn st' n (f l))))) := by
  have a := near dq l _ (pn_u st hu n l) ac ha
  have b := near dq' (f l) _ (pn_u st' hu' n (f l)) ac ha
  rw [same f st st' hs N N0 N1 dq dq' n l hN] at a
  generalize h3 (ce dq' (f l) (fun e => e.1) (pn st' n (f l))) = z at a b
  generalize t3 (fun v => vl (fun x => av dq x l v) (pn st n l)) = x at a
  generalize t3 (fun v => vl (fun x => av dq' x (f l) v) (pn st' n (f l))) = y at b
  generalize h4 (ce dq l (fun e => ratR.mul (ac e.1) (nr ratR e.2.1.v)) (pn st n l)) = u at a
  generalize h4 (ce dq' (f l) (fun e => ratR.mul (ac e.1) (nr ratR e.2.1.v)) (pn st' n (f l))) = v at b
  refine ⟨ratO.le_trans _ _ _ (nn_add ratR ratO _ _ a.1 b.2) (R2aAbs.leq ratR ratO _ _ ?_), ratO.le_trans _ _ _ (nn_add ratR ratO _ _ a.2 b.1) (R2aAbs.leq ratR ratO _ _ ?_)⟩ <;> lib_ring
end

end LoopCov
#print axioms LoopCov.ap_r
#print axioms LoopCov.cp_r
#print axioms LoopCov.pn_r
#print axioms LoopCov.ap_e
#print axioms LoopCov.cp_e
#print axioms LoopCov.ed_mo
#print axioms LoopCov.pn_e
#print axioms LoopCov.ce_r
#print axioms LoopCov.same
#print axioms LoopCov.diff
