/-
  ym/GroupMv — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 24-5): the moves Mv of ym/CellPair exist for every kernel
  ex(ac(x,y)) on a group with an invariant weighted sum.
  For a pair (y,z) let g_t be any path in the group with g_0 = 1 and g_T = y⁻¹ z.  The pair (x,u) is moved to (x g_t, u g_t⁻¹), in the
  opposite direction to (x g_t⁻¹, u g_t); then the ends are (z, y) and (y z⁻¹ y, z y⁻¹ z).
    mv        **the data Mv**, the costs being the exact differences of the action ac
    sd        their sum d is the second difference of ac at x plus that at u, both along g
  So for a kernel of this kind only the statement Mean of ym/CellPair is left, with the free choice of the path g for every pair (y,z).
  The configurations of a slice are such a group with ac the exponent of ym/FlatStep; the instance is not written here.
  Finite sums over an ordered commutative ring with an exponential function.  Lean 4 core only, no axioms.
-/
import ym.CellPair

namespace GroupMv

open YMChain QBinom UVRec GaussSum CellLoss PathShift FlatStep PathMean TwoLoop CellPair

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the laws of a group which are used -/
structure Gp (A : Type) where
  mu : A → A → A
  iv : A → A
  on : A
  mu1 : ∀ x, mu x on = x
  iv1 : iv on = on
  can : ∀ y z, mu y (mu (iv y) z) = z
  rev : ∀ y z, mu z (iv (mu (iv y) z)) = y

section
variable {A : Type} (G : Gp A) (w : A → R) (l : List A) (ac : A → A → R) (ex : R → R)

/-- the kernel -/
def kr (x y : A) : R := ex (ac x y)

/-- invariance of the double sum -/
theorem inv2 (hi : ∀ g (f : A → R), sm K (fun z => K.mul (w z) (f (G.mu z g))) l = sm K (fun z => K.mul (w z) (f z)) l) (g h : A) (f : A × A → R) :
    sm K (fun p => K.mul (w2 K w p) (f (G.mu p.1 g, G.mu p.2 h))) (prs l l) = sm K (fun p => K.mul (w2 K w p) (f p)) (prs l l) := by
  rw [sm_prs, sm_prs]
  have s1 : ∀ x, sm K (fun u => K.mul (w2 K w (x, u)) (f (G.mu x g, G.mu u h))) l = K.mul (w x) (sm K (fun u => K.mul (w u) (f (G.mu x g, u))) l) := fun x => by
    rw [← hi h (fun u => f (G.mu x g, u)), ← sm_sc]
    exact sm_cg K _ _ (fun u => by
      show K.mul (K.mul (w x) (w u)) (f (G.mu x g, G.mu u h)) = _
      lib_ring) l
  have s2 : ∀ x, sm K (fun u => K.mul (w2 K w (x, u)) (f (x, u))) l = K.mul (w x) (sm K (fun u => K.mul (w u) (f (x, u))) l) := fun x => by
    rw [← sm_sc]
    exact sm_cg K _ _ (fun u => by
      show K.mul (K.mul (w x) (w u)) (f (x, u)) = _
      lib_ring) l
  rw [sm_cg K _ _ s1 l, sm_cg K _ _ s2 l]
  exact hi g (fun x => sm K (fun u => K.mul (w u) (f (x, u))) l)

/-- the loss of action of a pair of steps moved by g to g' and by h to h' -/
def ds (g g' h h' : A) (p q : A × A) : R :=
  K.add (K.add (ac p.1 q.1) (ac p.2 q.2)) (K.neg (K.add (ac (G.mu p.1 g) (G.mu q.1 g')) (ac (G.mu p.2 h) (G.mu q.2 h'))))

/-- the second difference of the action at one step -/
def s2 (g g' x y : A) : R := K.add (K.add (ac x y) (ac x y)) (K.neg (K.add (ac (G.mu x g) (G.mu y g')) (ac (G.mu x (G.iv g)) (G.mu y (G.iv g')))))

/-- **the sum of the two costs is the second difference** -/
theorem sd (g g' : A) (p q : A × A) : K.add (ds K G ac g g' (G.iv g) (G.iv g') p q) (ds K G ac (G.iv g) (G.iv g') g g' p q) =
    K.add (s2 K G ac g g' p.1 q.1) (s2 K G ac g g' p.2 q.2) := by
  unfold ds s2
  lib_ring

/-- the kernel of the moved pair -/
theorem st (E : Ex K O ex) (g g' h h' : A) (p q : A × A) : K.mul (ex (K.neg (ds K G ac g g' h h' p q))) (V2 K (kr ac ex) p q) =
    V2 K (kr ac ex) (G.mu p.1 g, G.mu p.2 h) (G.mu q.1 g', G.mu q.2 h') := by
  show K.mul (ex (K.neg (ds K G ac g g' h h' p q))) (K.mul (ex (ac p.1 q.1)) (ex (ac p.2 q.2))) = K.mul (ex (ac (G.mu p.1 g) (G.mu q.1 g'))) (ex (ac (G.mu p.2 h) (G.mu q.2 h')))
  rw [← E.ad, ← E.ad, ← E.ad]
  refine congrArg ex ?_
  unfold ds
  lib_ring

variable (n : Nat)

/-- **the moves** -/
def mv (E : Ex K O ex) (hi : ∀ g (f : A → R), sm K (fun z => K.mul (w z) (f (G.mu z g))) l = sm K (fun z => K.mul (w z) (f z)) l)
    (g : A × A → Nat → A) (g0 : ∀ p, g p 0 = G.on) (gT : ∀ p : A × A, g p (0 + n + 1) = G.mu (G.iv p.1) p.2) : Mv K O w (kr ac ex) l ex n where
  kf := fun i t p q => ds K G ac (g i t) (g i (t + 1)) (G.iv (g i t)) (G.iv (g i (t + 1))) p q
  kb := fun i t p q => ds K G ac (G.iv (g i t)) (G.iv (g i (t + 1))) (g i t) (g i (t + 1)) p q
  d := fun i t p q => K.add (s2 K G ac (g i t) (g i (t + 1)) p.1 q.1) (s2 K G ac (g i t) (g i (t + 1)) p.2 q.2)
  af := fun i t p => (G.mu p.1 (g i t), G.mu p.2 (G.iv (g i t)))
  ab := fun i t p => (G.mu p.1 (G.iv (g i t)), G.mu p.2 (g i t))
  m := fun p => G.mu p.1 (G.iv (G.mu (G.iv p.1) p.2))
  m' := fun p => G.mu p.2 (G.mu (G.iv p.1) p.2)
  ia := fun i t f => inv2 K G w l hi (g i t) (G.iv (g i t)) f
  ib := fun i t f => inv2 K G w l hi (G.iv (g i t)) (g i t) f
  hf := fun i t p q => by
    rw [← st K O G ac ex E]
    exact O.le_refl _
  hb := fun i t p q => by
    rw [← st K O G ac ex E]
    exact O.le_refl _
  hd := fun i t p q => by
    rw [sd]
    exact O.le_refl _
  es := fun p => by
    rw [g0 p, G.iv1, G.mu1, G.mu1]
  et := fun p => by
    rw [gT p, G.can, G.rev]
  bs := fun p => by
    rw [g0 p, G.iv1, G.mu1, G.mu1]
  bt := fun p => by
    rw [gT p]

end

end GroupMv

#print axioms GroupMv.inv2
#print axioms GroupMv.sd
#print axioms GroupMv.st
#print axioms GroupMv.mv
