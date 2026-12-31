/-
  lang/PDSwap — SC_MAP step S4d (base case of Poincaré duality in the graded model, H_n(Δ, ∂Δ)): the coboundary of a
  word with the pattern a b a. For w = u ++ a :: b :: a :: v with n + 1 = |w| letters,
      cob n ψ w = Σ_(i<|u|) (−1)^i ψ(del w i) + (−1)^|u| (ψ(u b a v) − ψ(u a a v) + ψ(u a b v))
                  + Σ_(k<|v|) (−1)^(|u|+3+k) ψ(del w (|u|+3+k))                                         (cob_aba)
  so the two orders of the adjacent letters a b differ, up to the coboundary, by the word u a a v with a repeated
  letter and by the faces through u and v (swap): the transposition relation that reduces the top classes of
  (Δ, ∂Δ) to one class.
    succ_add', del_app, sg_sq, cob_aba, swap
  Lean 4 core plus lang/SimpCob; proofs by hand (lib_ring), no axioms.
-/
import lang.SimpCob
import lib.RingTac

namespace PDSwap

open DetChain LibRing LibSum SimpCob

theorem succ_add' : ∀ n k : Nat, n + 1 + k = (n + k) + 1
  | _, 0 => rfl
  | n, k + 1 => congrArg (fun x => x + 1) (succ_add' n k)

/-- deleting a letter after a prefix u. -/
theorem del_app {α : Type} : ∀ (u x : List α) (k : Nat), del (u ++ x) (u.length + k) = u ++ del x k
  | [], x, k => by
    show del x (0 + k) = del x k
    rw [nzero_add]
  | y :: u, x, k => by
    show del (y :: (u ++ x)) (u.length + 1 + k) = y :: (u ++ del x k)
    rw [succ_add']
    show y :: del (u ++ x) (u.length + k) = y :: (u ++ del x k)
    rw [del_app u x k]

section
variable {R : Type} (K : CRing R)

theorem sg_sq : ∀ n : Nat, K.mul (sg K n) (sg K n) = K.one
  | 0 => by
    show K.mul K.one K.one = K.one
    lib_ring
  | n + 1 => by
    show K.mul (K.neg (sg K n)) (K.neg (sg K n)) = K.one
    rw [← sg_sq n]
    lib_ring

/-- **the coboundary at u a b a v.** -/
theorem cob_aba (u v : List Nat) (a b n : Nat) (hn : n + 1 = u.length + (3 + v.length)) (ψ : List Nat → R) :
    cob K n ψ (u ++ a :: b :: a :: v) = K.add (K.add (sum (toSemi K) (fun i => K.mul (sg K i) (ψ (del (u ++ a :: b :: a :: v) i))) (rng u.length)) (K.mul (sg K u.length) (K.add (K.add (ψ (u ++ b :: a :: v)) (K.neg (ψ (u ++ a :: a :: v)))) (ψ (u ++ a :: b :: v))))) (sum (toSemi K) (fun i => K.mul (sg K (u.length + (3 + i))) (ψ (del (u ++ a :: b :: a :: v) (u.length + (3 + i))))) (rng v.length)) := by
  show sum (toSemi K) (fun i => K.mul (sg K i) (ψ (del (u ++ a :: b :: a :: v) i))) (rng (n + 1)) = _
  rw [hn, sum_rng_add, sum_rng_add]
  show K.add (sum (toSemi K) (fun i => K.mul (sg K i) (ψ (del (u ++ a :: b :: a :: v) i))) (rng u.length)) (K.add (K.add (K.mul (sg K (u.length + 0)) (ψ (del (u ++ a :: b :: a :: v) (u.length + 0))))
      (K.add (K.mul (sg K (u.length + 1)) (ψ (del (u ++ a :: b :: a :: v) (u.length + 1))))
        (K.add (K.mul (sg K (u.length + 2)) (ψ (del (u ++ a :: b :: a :: v) (u.length + 2)))) K.zero))) (sum (toSemi K) (fun i => K.mul (sg K (u.length + (3 + i))) (ψ (del (u ++ a :: b :: a :: v) (u.length + (3 + i))))) (rng v.length))) = _
  rw [del_app u (a :: b :: a :: v) 0, del_app u (a :: b :: a :: v) 1, del_app u (a :: b :: a :: v) 2]
  show K.add (sum (toSemi K) (fun i => K.mul (sg K i) (ψ (del (u ++ a :: b :: a :: v) i))) (rng u.length)) (K.add (K.add (K.mul (sg K u.length) (ψ (u ++ b :: a :: v)))
      (K.add (K.mul (K.neg (sg K u.length)) (ψ (u ++ a :: a :: v)))
        (K.add (K.mul (K.neg (K.neg (sg K u.length))) (ψ (u ++ a :: b :: v))) K.zero))) (sum (toSemi K) (fun i => K.mul (sg K (u.length + (3 + i))) (ψ (del (u ++ a :: b :: a :: v) (u.length + (3 + i))))) (rng v.length))) = _
  lib_ring

/-- **the transposition relation: ψ(u a b v) + ψ(u b a v) = (−1)^|u| (cob n ψ w − faces through u and v) + ψ(u a a v).** -/
theorem swap (u v : List Nat) (a b n : Nat) (hn : n + 1 = u.length + (3 + v.length)) (ψ : List Nat → R) :
    K.add (ψ (u ++ a :: b :: v)) (ψ (u ++ b :: a :: v)) = K.add (K.mul (sg K u.length) (K.add (K.add (cob K n ψ (u ++ a :: b :: a :: v)) (K.neg (sum (toSemi K) (fun i => K.mul (sg K i) (ψ (del (u ++ a :: b :: a :: v) i))) (rng u.length)))) (K.neg (sum (toSemi K) (fun i => K.mul (sg K (u.length + (3 + i))) (ψ (del (u ++ a :: b :: a :: v) (u.length + (3 + i))))) (rng v.length))))) (ψ (u ++ a :: a :: v)) := by
  rw [cob_aba K u v a b n hn ψ]
  have e : K.add (K.mul (sg K u.length) (K.add (K.add (K.add (K.add (sum (toSemi K) (fun i => K.mul (sg K i) (ψ (del (u ++ a :: b :: a :: v) i))) (rng u.length)) (K.mul (sg K u.length) (K.add (K.add (ψ (u ++ b :: a :: v)) (K.neg (ψ (u ++ a :: a :: v)))) (ψ (u ++ a :: b :: v))))) (sum (toSemi K) (fun i => K.mul (sg K (u.length + (3 + i))) (ψ (del (u ++ a :: b :: a :: v) (u.length + (3 + i))))) (rng v.length))) (K.neg (sum (toSemi K) (fun i => K.mul (sg K i) (ψ (del (u ++ a :: b :: a :: v) i))) (rng u.length)))) (K.neg (sum (toSemi K) (fun i => K.mul (sg K (u.length + (3 + i))) (ψ (del (u ++ a :: b :: a :: v) (u.length + (3 + i))))) (rng v.length))))) (ψ (u ++ a :: a :: v))
      = K.add (K.mul (K.mul (sg K u.length) (sg K u.length)) (K.add (K.add (ψ (u ++ b :: a :: v)) (K.neg (ψ (u ++ a :: a :: v)))) (ψ (u ++ a :: b :: v)))) (ψ (u ++ a :: a :: v)) := by lib_ring
  rw [e, sg_sq K u.length]
  lib_ring

end

end PDSwap

#print axioms PDSwap.succ_add'
#print axioms PDSwap.del_app
#print axioms PDSwap.sg_sq
#print axioms PDSwap.cob_aba
#print axioms PDSwap.swap
