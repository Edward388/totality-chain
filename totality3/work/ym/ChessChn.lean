/-
  ym/ChessChn — T45, CL1-b3 (Band0, the change of the loss in β, step 47m-17l14j): chessboard inequalities for successive directions combine.
  Sequences of numbers a, b, c ≥ 0 and z bounded below by a positive number, all bounded; Le is the order in the limit.
    Ch a b z k   a^(2^k) z ≤ b z^(2^k), that is (a/z)^(2^k) ≤ b/z
    sq_le        powers keep the order
    comb         **Ch a b z k and Ch b c z k' give Ch a c z (k + k')**
  With a the insertion of one plaquette, b and c the insertions filled in one and in two directions, z the partition function.  The lists of the four directions are not treated here.
  BandPlaq.PlaqB, Band0 and T45 stay open.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.ChessBox

namespace ChessChn

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.RatORing LimLe GSeq
open YMChain (Pos)
open ChessWord (sq sq_nn)
open ChessBox (sq_ml sq_bd sq_ps)

/-- no negative terms -/
def N0 (a : Sq) : Prop := ∀ m, ratO.le ratR.zero (a m)

theorem sq_ad (x : Q) (k : Nat) : ∀ k', sq (sq x k) k' = sq x (k + k')
  | 0 => rfl
  | k' + 1 => by
    show ratR.mul (sq (sq x k) k') (sq (sq x k) k') = ratR.mul (sq x (k + k')) (sq x (k + k'))
    rw [sq_ad x k k']

theorem le_cg (a b a' b' : Sq) (h : Le a b) (ha : ∀ m, a' m = a m) (hb : ∀ m, b' m = b m) : Le a' b' := fun δ hδ => by
  obtain ⟨m, hm⟩ := h δ hδ
  exact ⟨m, fun i => by
    rw [ha, hb]
    exact hm i⟩

/-- **powers keep the order** -/
theorem sq_le (a b : Sq) (ha : Bd a) (hb : Bd b) (a0 : N0 a) (b0 : N0 b) (h : Le a b) : ∀ k, Le (fun m => sq (a m) k) (fun m => sq (b m) k)
  | 0 => h
  | k + 1 => by
    have i := sq_le a b ha hb a0 b0 h k
    have p := le_mul _ _ (fun m => sq (a m) k) (sq_bd a ha k) (fun m => sq_nn _ (a0 m) k) i
    have q := le_mul _ _ (fun m => sq (b m) k) (sq_bd b hb k) (fun m => sq_nn _ (b0 m) k) i
    exact le_tran _ _ _ p (le_cg _ _ _ _ q (fun m => ratR.mul_comm _ _) (fun _ => rfl))

/-- **the inequality of one direction** -/
def Ch (a b z : Sq) (k : Nat) : Prop := Le (fun m => ratR.mul (sq (a m) k) (z m)) (fun m => ratR.mul (b m) (sq (z m) k))

theorem sq_mo (x y : Q) (hx : ratO.le ratR.zero x) (h : ratO.le x y) : ∀ k, ratO.le (sq x k) (sq y k)
  | 0 => h
  | k + 1 => by
    have i := sq_mo x y hx h k
    have x0 := sq_nn x hx k
    have y0 := ratO.le_trans _ _ _ x0 i
    refine ratO.le_trans _ _ _ (le_mulr _ _ _ x0 i) ?_
    refine ratO.le_trans _ _ _ (R2aAbs.leq ratR ratO _ _ (ratR.mul_comm _ _)) (le_mulr _ _ _ y0 i)

/-- **two directions** -/
theorem comb (a b c z : Sq) (ha : Bd a) (hb : Bd b) (hz : Bd z) (a0 : N0 a) (b0 : N0 b) (ℓ : Q) (hℓ : Pos ratR ratO ℓ) (zl : ∀ m, ratO.le ℓ (z m)) (k k' : Nat)
    (h : Ch a b z k) (h' : Ch b c z k') : Ch a c z (k + k') := by
  have z0 : N0 z := fun m => ratO.le_trans _ _ _ hℓ.1 (zl m)
  have p := sq_le _ _ (bd_mul _ _ (sq_bd a ha k) hz) (bd_mul _ _ hb (sq_bd z hz k)) (fun m => ratO.mul_nonneg _ _ (sq_nn _ (a0 m) k) (z0 m))
    (fun m => ratO.mul_nonneg _ _ (b0 m) (sq_nn _ (z0 m) k)) h k'
  have p1 := le_mul _ _ z hz z0 p
  have q1 := le_mul _ _ (fun m => sq (z m) (k + k')) (sq_bd z hz (k + k')) (fun m => sq_nn _ (z0 m) (k + k')) h'
  refine LimLe.le_cancel _ _ (fun m => sq (z m) k') (sq ℓ k') (sq_ps ℓ hℓ k') (fun m => sq_mo ℓ (z m) hℓ.1 (zl m) k') ?_
  refine le_tran _ (fun m => ratR.mul (sq (z m) (k + k')) (ratR.mul (sq (b m) k') (z m))) _ (le_cg _ _ _ _ p1 (fun m => ?_) (fun m => ?_)) (le_cg _ _ _ _ q1 (fun _ => rfl) (fun m => ?_))
  · show ratR.mul (sq (z m) k') (ratR.mul (sq (a m) (k + k')) (z m)) = ratR.mul (z m) (sq (ratR.mul (sq (a m) k) (z m)) k')
    rw [sq_ml, sq_ad]
    generalize sq (a m) (k + k') = x
    generalize sq (z m) k' = y
    generalize z m = w
    lib_ring
  · show ratR.mul (sq (z m) (k + k')) (ratR.mul (sq (b m) k') (z m)) = ratR.mul (z m) (sq (ratR.mul (b m) (sq (z m) k)) k')
    rw [sq_ml, sq_ad]
    generalize sq (b m) k' = x
    generalize sq (z m) (k + k') = y
    generalize z m = w
    lib_ring
  · show ratR.mul (sq (z m) k') (ratR.mul (c m) (sq (z m) (k + k'))) = ratR.mul (sq (z m) (k + k')) (ratR.mul (c m) (sq (z m) k'))
    generalize sq (z m) (k + k') = x
    generalize sq (z m) k' = y
    generalize c m = w
    lib_ring

end ChessChn
#print axioms ChessChn.sq_ad
#print axioms ChessChn.le_cg
#print axioms ChessChn.sq_le
#print axioms ChessChn.sq_mo
#print axioms ChessChn.comb
