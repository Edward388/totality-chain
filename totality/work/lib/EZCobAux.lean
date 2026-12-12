/-
  lib/EZCobAux.lean — T46 shared library: the tensor coboundary on pairs of simplices and the facts about the
  Eilenberg–Zilber pull-back used to show that it is a cochain map (agent1 SC S4e, Künneth).
    TA, TB, tz          the a-face sum, the b-face sum, and δ⊗(EZ^*θ)(a, b) (no a-faces in degree 0, likewise b)
    ezp_ext, ezp_sub    EZ^* respects pointwise equality and differences
    ezp_cone            EZ^*((δθ)_v) = EZ^*θ − EZ^*(δ θ_v)   (the cone formula of lib/ConeVertex)
    TA_shift, TB_shift  the 0-th face split off
    sum_lin             Σ c_i (X_i + s Y_i) = Σ c_i X_i + s Σ c_i Y_i
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EZRec

namespace LibEZCobAux
open DetChain LibRing LibSum SimpCup SimpCob LibShufPath LibAWEZ LibShufSign LibConeVertex LibEZRec

variable {R : Type} (K : CRing R) (pr : Nat → Nat → Nat)

/-- the a-face sum for bidegree (p + 1, q): Σ_(i<p+2) (−1)^i EZ^*θ(d_i a, b). -/
def TA (p q : Nat) (θ : List Nat → R) (a b : List Nat) : R :=
  sum (toSemi K) (fun i => K.mul (sg K i) (ezp K pr p q θ (del a i) b)) (rng (p + 2))

/-- the b-face sum for bidegree (p, q + 1): Σ_(j<q+2) (−1)^j EZ^*θ(a, d_j b). -/
def TB (p q : Nat) (θ : List Nat → R) (a b : List Nat) : R :=
  sum (toSemi K) (fun j => K.mul (sg K j) (ezp K pr p q θ a (del b j))) (rng (q + 2))

/-- the tensor coboundary δ⊗(EZ^*θ) at (a, b) of bidegree (P, Q). -/
def tz : Nat → Nat → (List Nat → R) → List Nat → List Nat → R
  | 0, 0, _, _, _ => K.zero
  | 0, q + 1, θ, a, b => TB K pr 0 q θ a b
  | p + 1, 0, θ, a, b => TA K pr p 0 θ a b
  | p + 1, q + 1, θ, a, b => K.add (TA K pr p (q + 1) θ a b) (K.mul (sg K (p + 1)) (TB K pr (p + 1) q θ a b))

theorem ezp_ext (P Q : Nat) (f g : List Nat → R) (h : ∀ τ, f τ = g τ) (a b : List Nat) :
    ezp K pr P Q f a b = ezp K pr P Q g a b :=
  sum_ext (toSemi K) _ _ (fun w => by
    show K.mul (ssg K w) (f (walk pr a b w)) = K.mul (ssg K w) (g (walk pr a b w)); rw [h]) _

theorem ezp_sub (P Q : Nat) (f g : List Nat → R) (a b : List Nat) :
    ezp K pr P Q (fun τ => sub K (f τ) (g τ)) a b = sub K (ezp K pr P Q f a b) (ezp K pr P Q g a b) := by
  show sum (toSemi K) (fun w => K.mul (ssg K w) (sub K (f (walk pr a b w)) (g (walk pr a b w)))) (sh (P + Q) P)
    = sub K (sum (toSemi K) (fun w => K.mul (ssg K w) (f (walk pr a b w))) (sh (P + Q) P))
        (sum (toSemi K) (fun w => K.mul (ssg K w) (g (walk pr a b w))) (sh (P + Q) P))
  rw [← sum_sub]
  exact sum_ext (toSemi K) _ _ (fun w => by
    show K.mul (ssg K w) (K.add (f (walk pr a b w)) (K.neg (g (walk pr a b w))))
      = K.add (K.mul (ssg K w) (f (walk pr a b w))) (K.neg (K.mul (ssg K w) (g (walk pr a b w))))
    lib_ring) _

/-- the cone formula under EZ^*. -/
theorem ezp_cone (P Q n v : Nat) (θ : List Nat → R) (a b : List Nat) :
    ezp K pr P Q (hc v (cob K (n + 1) θ)) a b = sub K (ezp K pr P Q θ a b) (ezp K pr P Q (cob K n (hc v θ)) a b) := by
  rw [← ezp_sub]
  exact ezp_ext K pr P Q _ _ (fun τ => by
    have e := cone_htpy K v n θ τ
    show cob K (n + 1) θ (v :: τ) = K.add (θ τ) (K.neg (cob K n (hc v θ) τ))
    rw [← e]; lib_ring) a b

theorem sum_neg_sg (f : Nat → R) (l : List Nat) :
    sum (toSemi K) (fun i => K.mul (sg K (i + 1)) (f i)) l = K.neg (sum (toSemi K) (fun i => K.mul (sg K i) (f i)) l) := by
  rw [← sum_neg]
  exact sum_ext (toSemi K) _ _ (fun i => by
    show K.mul (K.neg (sg K i)) (f i) = K.neg (K.mul (sg K i) (f i)); lib_ring) l

theorem TA_shift (p Q : Nat) (θ : List Nat → R) (x : Nat) (a b : List Nat) :
    TA K pr p Q θ (x :: a) b
      = sub K (ezp K pr p Q θ a b)
          (sum (toSemi K) (fun i => K.mul (sg K i) (ezp K pr p Q θ (x :: del a i) b)) (rng (p + 1))) := by
  show sum (toSemi K) (fun i => K.mul (sg K i) (ezp K pr p Q θ (del (x :: a) i) b)) (rng (p + 1 + 1)) = _
  rw [sum_shift K _ (p + 1)]
  rw [show sum (toSemi K) (fun j => K.mul (sg K (j + 1)) (ezp K pr p Q θ (del (x :: a) (j + 1)) b)) (rng (p + 1))
      = K.neg (sum (toSemi K) (fun i => K.mul (sg K i) (ezp K pr p Q θ (x :: del a i) b)) (rng (p + 1)))
      from sum_neg_sg K (fun i => ezp K pr p Q θ (x :: del a i) b) _]
  show K.add (K.mul K.one (ezp K pr p Q θ a b)) _ = K.add _ _
  lib_ring

theorem TB_shift (P q : Nat) (θ : List Nat → R) (a : List Nat) (y : Nat) (b : List Nat) :
    TB K pr P q θ a (y :: b)
      = sub K (ezp K pr P q θ a b)
          (sum (toSemi K) (fun j => K.mul (sg K j) (ezp K pr P q θ a (y :: del b j))) (rng (q + 1))) := by
  show sum (toSemi K) (fun j => K.mul (sg K j) (ezp K pr P q θ a (del (y :: b) j))) (rng (q + 1 + 1)) = _
  rw [sum_shift K _ (q + 1)]
  rw [show sum (toSemi K) (fun j => K.mul (sg K (j + 1)) (ezp K pr P q θ a (del (y :: b) (j + 1)))) (rng (q + 1))
      = K.neg (sum (toSemi K) (fun j => K.mul (sg K j) (ezp K pr P q θ a (y :: del b j))) (rng (q + 1)))
      from sum_neg_sg K (fun j => ezp K pr P q θ a (y :: del b j)) _]
  show K.add (K.mul K.one (ezp K pr P q θ a b)) _ = K.add _ _
  lib_ring

theorem sum_lin (s : R) (X Y : Nat → R) : ∀ l : List Nat,
    sum (toSemi K) (fun i => K.mul (sg K i) (K.add (X i) (K.mul s (Y i)))) l
      = K.add (sum (toSemi K) (fun i => K.mul (sg K i) (X i)) l) (K.mul s (sum (toSemi K) (fun i => K.mul (sg K i) (Y i)) l))
  | [] => by show K.zero = K.add K.zero (K.mul s K.zero); lib_ring
  | i :: l => by
    show K.add (K.mul (sg K i) (K.add (X i) (K.mul s (Y i))))
        (sum (toSemi K) (fun i => K.mul (sg K i) (K.add (X i) (K.mul s (Y i)))) l)
      = K.add (K.add (K.mul (sg K i) (X i)) (sum (toSemi K) (fun i => K.mul (sg K i) (X i)) l))
          (K.mul s (K.add (K.mul (sg K i) (Y i)) (sum (toSemi K) (fun i => K.mul (sg K i) (Y i)) l)))
    rw [sum_lin s X Y l]; lib_ring

end LibEZCobAux

#print axioms LibEZCobAux.ezp_ext
#print axioms LibEZCobAux.ezp_sub
#print axioms LibEZCobAux.ezp_cone
#print axioms LibEZCobAux.TA_shift
#print axioms LibEZCobAux.TB_shift
#print axioms LibEZCobAux.sum_lin
