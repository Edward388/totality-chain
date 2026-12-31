/-
  ym/PushProd — T45, CL1-b3 (Band0, route: the flat directions and the rest, step 29): the property Push of ym/CubeMono for a product of
  groups from the factors, the constants being multiplied.  So for the configurations of a slice one link is enough.
    Wt        a group with an invariant weighted sum, a function χ ≥ 0, a symmetric invariant kernel r with row sums at most 1, and
              Σ_ω β(ω) f(ω³) ≤ C Σ_ω β_r(ω) f(ω) for every f ≥ 0
    au_pr     the autocorrelation of a product is the product;  sp_pr  the same for the spread weight
    prod      **Wt for G and for H gives Wt for G × H with constant C C'**
    conf      **Wt for SU(2) gives Wt for the configurations of n links**, with constant Cⁿ
  The data Wt for one link SU(2) with C near 1 are not constructed here.
  Finite sums over an ordered commutative ring.  Lean 4 core only, no axioms.
-/
import ym.CubeMono

namespace PushProd

open YMChain QBinom UVRec GaussSum CellLoss PathShift PathMean TwoLoop GroupMv PairCube CubeMono SliceGp

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

/-- the data for one group -/
structure Wt {A : Type} (G : Gp A) (w : A → R) (l : List A) (χ : A → R) (r : A → A → R) (C : R) : Prop where
  S : As G
  w0 : ∀ z, O.le K.zero (w z)
  hi : ∀ g (f : A → R), I K w l (fun z => f (G.mu z g)) = I K w l f
  hl : ∀ g (f : A → R), I K w l (fun z => f (G.mu g z)) = I K w l f
  χ0 : ∀ x, O.le K.zero (χ x)
  ri : ∀ g x x', r (G.mu g x) (G.mu g x') = r x x'
  r0 : ∀ x x', O.le K.zero (r x x')
  rs : ∀ x x', r x x' = r x' x
  r1 : ∀ x, O.le (I K w l (r x)) K.one
  C0 : O.le K.zero C
  pu : Push K O G w l χ r C

section
variable {A B : Type} (G : Gp A) (H : Gp B) (w : A → R) (l : List A) (χ : A → R) (r : A → A → R) (C : R) (w' : B → R) (l' : List B) (χ' : B → R) (r' : B → B → R) (C' : R)

/-- the weight, the function and the kernel of the product -/
def ww (p : A × B) : R := K.mul (w p.1) (w' p.2)
def cc (p : A × B) : R := K.mul (χ p.1) (χ' p.2)
def rr (p q : A × B) : R := K.mul (r p.1 q.1) (r' p.2 q.2)

/-- the list of the pairs -/
def rx (x : A) : List B → List (A × B)
  | [] => []
  | y :: m => (x, y) :: rx x m
def px (m : List B) : List A → List (A × B)
  | [] => []
  | x :: k => rx x m ++ px m k

theorem sm_rx (f : A × B → R) (x : A) : ∀ m : List B, sm K f (rx x m) = sm K (fun y => f (x, y)) m
  | [] => rfl
  | y :: m => by
    show K.add (f (x, y)) (sm K f (rx x m)) = K.add (f (x, y)) (sm K (fun y => f (x, y)) m)
    rw [sm_rx f x m]
theorem sm_px (f : A × B → R) (m : List B) : ∀ k : List A, sm K f (px m k) = sm K (fun x => sm K (fun y => f (x, y)) m) k
  | [] => rfl
  | x :: k => by
    show sm K f (rx x m ++ px m k) = K.add (sm K (fun y => f (x, y)) m) (sm K (fun x => sm K (fun y => f (x, y)) m) k)
    rw [sm_app, sm_rx, sm_px f m k]

/-- a sum over the product -/
theorem I_pr (F : A × B → R) : I K (ww K w w') (px l' l) F = I K w l (fun x => I K w' l' (fun y => F (x, y))) := by
  unfold I
  rw [sm_px]
  refine sm_cg K _ _ (fun x => ?_) l
  rw [← sm_sc]
  refine sm_cg K _ _ (fun y => ?_) l'
  show K.mul (K.mul (w x) (w' y)) (F (x, y)) = K.mul (w x) (K.mul (w' y) (F (x, y)))
  lib_ring

/-- the sum of a product -/
theorem I_fg (f : A → R) (g : B → R) : I K w l (fun x => I K w' l' (fun y => K.mul (f x) (g y))) = K.mul (I K w l f) (I K w' l' g) := by
  rw [I_cg K w l _ (fun x => K.mul (I K w' l' g) (f x)) (fun x => by rw [I_c, K.mul_comm]), I_c, K.mul_comm]

theorem au_pr (g : A × B) : au K (prG G H) (ww K w w') (px l' l) (cc K χ χ') g = K.mul (au K G w l χ g.1) (au K H w' l' χ' g.2) := by
  have a := I_pr K w l w' l' (fun u => K.mul (cc K χ χ' ((prG G H).mu g u)) (cc K χ χ' u))
  refine Eq.trans a ?_
  refine Eq.trans ?_ (I_fg K w l w' l' (fun u => K.mul (χ (G.mu g.1 u)) (χ u)) (fun u => K.mul (χ' (H.mu g.2 u)) (χ' u)))
  refine I_cg K w l _ _ (fun x => I_cg K w' l' _ _ (fun y => ?_))
  show K.mul (K.mul (χ (G.mu g.1 x)) (χ' (H.mu g.2 y))) (K.mul (χ x) (χ' y)) = _
  lib_ring

theorem sp_pr (g : A × B) : sp K (prG G H) (ww K w w') (px l' l) (cc K χ χ') (rr K r r') g = K.mul (sp K G w l χ r g.1) (sp K H w' l' χ' r' g.2) := by
  unfold sp
  rw [I_pr, ← I_fg]
  refine I_cg K w l _ _ (fun x => I_cg K w' l' _ _ (fun y => ?_))
  rw [I_pr, ← I_fg]
  refine I_cg K w l _ _ (fun x' => I_cg K w' l' _ _ (fun y' => ?_))
  show K.mul (K.mul (r x x') (r' y y')) (K.mul (K.mul (χ (G.mu g.1 x)) (χ' (H.mu g.2 y))) (K.mul (χ x') (χ' y'))) = _
  lib_ring

/-- **the product** -/
theorem prod (a : Wt K O G w l χ r C) (b : Wt K O H w' l' χ' r' C') :
    Wt K O (prG G H) (ww K w w') (px l' l) (cc K χ χ') (rr K r r') (K.mul C C') where
  S := {
    as := fun x y z => Prod.ext (a.S.as _ _ _) (b.S.as _ _ _)
    il := fun x => Prod.ext (a.S.il _) (b.S.il _)
    ir := fun x => Prod.ext (a.S.ir _) (b.S.ir _)
    lo := fun x => Prod.ext (a.S.lo _) (b.S.lo _) }
  w0 := fun z => O.mul_nonneg _ _ (a.w0 _) (b.w0 _)
  hi := fun g f => by
    rw [I_pr, I_pr, ← a.hi g.1 (fun x => I K w' l' (fun y => f (x, y)))]
    exact I_cg K w l _ _ (fun x => b.hi g.2 (fun y => f (G.mu x g.1, y)))
  hl := fun g f => by
    rw [I_pr, I_pr, ← a.hl g.1 (fun x => I K w' l' (fun y => f (x, y)))]
    exact I_cg K w l _ _ (fun x => b.hl g.2 (fun y => f (G.mu g.1 x, y)))
  χ0 := fun x => O.mul_nonneg _ _ (a.χ0 _) (b.χ0 _)
  ri := fun g x x' => by
    show K.mul (r (G.mu g.1 x.1) (G.mu g.1 x'.1)) (r' (H.mu g.2 x.2) (H.mu g.2 x'.2)) = K.mul (r x.1 x'.1) (r' x.2 x'.2)
    rw [a.ri, b.ri]
  r0 := fun x x' => O.mul_nonneg _ _ (a.r0 _ _) (b.r0 _ _)
  rs := fun x x' => by
    show K.mul (r x.1 x'.1) (r' x.2 x'.2) = K.mul (r x'.1 x.1) (r' x'.2 x.2)
    rw [a.rs x.1 x'.1, b.rs x.2 x'.2]
  r1 := fun x => by
    rw [I_pr]
    have e : I K w l (fun x' => I K w' l' (fun y' => rr K r r' x (x', y'))) = K.mul (I K w l (r x.1)) (I K w' l' (r' x.2)) := I_fg K w l w' l' (r x.1) (r' x.2)
    rw [e]
    refine of_cert K O _ _ _ (nn_add K O _ _ (O.mul_nonneg _ _ (I_nn K O w' l' b.w0 _ (b.r0 x.2)) (to_sub K O _ _ (a.r1 x.1))) (to_sub K O _ _ (b.r1 x.2))) ?_
    generalize I K w l (r x.1) = p
    generalize I K w' l' (r' x.2) = q
    lib_ring
  C0 := O.mul_nonneg _ _ a.C0 b.C0
  pu := fun f f0 => by
    have sp0 : ∀ g, O.le K.zero (sp K H w' l' χ' r' g) := fun g => I_nn K O w' l' b.w0 _ (fun x => I_nn K O w' l' b.w0 _ (fun x' => O.mul_nonneg _ _ (b.r0 _ _) (O.mul_nonneg _ _ (b.χ0 _) (b.χ0 _))))
    have au0 : ∀ g, O.le K.zero (au K G w l χ g) := fun g => I_nn K O w l a.w0 _ (fun x => O.mul_nonneg _ _ (a.χ0 _) (a.χ0 _))
    -- the second factor, for a fixed ratio of the first
    have s1 : O.le (I K w l (fun x => I K w' l' (fun y => K.mul (K.mul (au K G w l χ x) (au K H w' l' χ' y)) (f (G.mu x (G.mu x x), H.mu y (H.mu y y))))))
        (I K w l (fun x => K.mul C' (K.mul (au K G w l χ x) (I K w' l' (fun y => K.mul (sp K H w' l' χ' r' y) (f (G.mu x (G.mu x x), y))))))) := I_mo K O w l a.w0 _ _ (fun x => by
      have q := b.pu (fun y => f (G.mu x (G.mu x x), y)) (fun y => f0 _)
      have e : I K w' l' (fun y => K.mul (K.mul (au K G w l χ x) (au K H w' l' χ' y)) (f (G.mu x (G.mu x x), H.mu y (H.mu y y)))) =
          K.mul (au K G w l χ x) (I K w' l' (fun y => K.mul (au K H w' l' χ' y) (f (G.mu x (G.mu x x), H.mu y (H.mu y y))))) := by
        rw [← I_c]
        exact I_cg K w' l' _ _ (fun y => by lib_ring)
      rw [e]
      exact of_cert K O _ _ _ (O.mul_nonneg _ _ (au0 x) (to_sub K O _ _ q)) (by
        generalize I K w' l' (fun y => K.mul (sp K H w' l' χ' r' y) (f (G.mu x (G.mu x x), y))) = u
        generalize I K w' l' (fun y => K.mul (au K H w' l' χ' y) (f (G.mu x (G.mu x x), H.mu y (H.mu y y)))) = v
        lib_ring))
    -- the first factor
    have s2 := a.pu (fun x => I K w' l' (fun y => K.mul (sp K H w' l' χ' r' y) (f (x, y)))) (fun x => I_nn K O w' l' b.w0 _ (fun y => O.mul_nonneg _ _ (sp0 y) (f0 _)))
    rw [I_c] at s1
    have L : I K (ww K w w') (px l' l) (fun g => K.mul (au K (prG G H) (ww K w w') (px l' l) (cc K χ χ') g) (f ((prG G H).mu g ((prG G H).mu g g)))) =
        I K w l (fun x => I K w' l' (fun y => K.mul (K.mul (au K G w l χ x) (au K H w' l' χ' y)) (f (G.mu x (G.mu x x), H.mu y (H.mu y y))))) := by
      rw [I_pr]
      exact I_cg K w l _ _ (fun x => I_cg K w' l' _ _ (fun y => by
        rw [au_pr]
        rfl))
    have M : I K (ww K w w') (px l' l) (fun g => K.mul (sp K (prG G H) (ww K w w') (px l' l) (cc K χ χ') (rr K r r') g) (f g)) =
        I K w l (fun x => K.mul (sp K G w l χ r x) (I K w' l' (fun y => K.mul (sp K H w' l' χ' r' y) (f (x, y))))) := by
      rw [I_pr]
      refine I_cg K w l _ _ (fun x => ?_)
      rw [← I_c]
      exact I_cg K w' l' _ _ (fun y => by
        rw [sp_pr]
        show K.mul (K.mul (sp K G w l χ r x) (sp K H w' l' χ' r' y)) (f (x, y)) = K.mul (sp K G w l χ r x) (K.mul (sp K H w' l' χ' r' y) (f (x, y)))
        lib_ring)
    rw [L, M]
    refine O.le_trans _ _ _ s1 (of_cert K O _ _ _ (O.mul_nonneg _ _ b.C0 (to_sub K O _ _ s2)) ?_)
    generalize I K w l (fun x => K.mul (sp K G w l χ r x) (I K w' l' (fun y => K.mul (sp K H w' l' χ' r' y) (f (x, y))))) = u
    generalize I K w l (fun x => K.mul (au K G w l χ x) (I K w' l' (fun y => K.mul (sp K H w' l' χ' r' y) (f (G.mu x (G.mu x x), y))))) = v
    lib_ring

end

/-! ## the configurations of n links -/

section
variable (w : Un K → R) (l : List (Un K)) (χ : Un K → R) (r : Un K → Un K → R) (C : R)

def wN : (n : Nat) → Cf K n → R
  | 0 => fun _ => K.one
  | n + 1 => ww K w (wN n)
def lN : (n : Nat) → List (Cf K n)
  | 0 => [()]
  | n + 1 => px (lN n) l
def cN' : (n : Nat) → Cf K n → R
  | 0 => fun _ => K.one
  | n + 1 => cc K χ (cN' n)
def rN : (n : Nat) → Cf K n → Cf K n → R
  | 0 => fun _ _ => K.one
  | n + 1 => rr K r (rN n)
def pC : Nat → R
  | 0 => K.one
  | n + 1 => K.mul C (pC n)

theorem I_u (f : Unit → R) : I K (fun _ : Unit => K.one) [()] f = f () := by
  show K.add (K.mul K.one (f ())) K.zero = f ()
  lib_ring

theorem unit (h1 : O.le K.zero K.one) : Wt K O (cfG K 0) (wN K w 0) (lN K l 0) (cN' K χ 0) (rN K r 0) (pC K C 0) where
  S := { as := fun _ _ _ => rfl, il := fun _ => rfl, ir := fun _ => rfl, lo := fun _ => rfl }
  w0 := fun _ => h1
  hi := fun _ _ => rfl
  hl := fun _ _ => rfl
  χ0 := fun _ => h1
  ri := fun _ _ _ => rfl
  r0 := fun _ _ => h1
  rs := fun _ _ => rfl
  r1 := fun _ => by
    have e : I K (wN K w 0) (lN K l 0) (rN K r 0 ()) = K.one := I_u K (fun _ => K.one)
    exact of_cert K O _ _ _ (O.le_refl K.zero) (by
      show K.add K.one (K.neg (I K (wN K w 0) (lN K l 0) (rN K r 0 ()))) = K.zero
      rw [e]
      lib_ring)
  C0 := h1
  pu := fun f _ => by
    have a : I K (wN K w 0) (lN K l 0) (fun g => K.mul (au K (cfG K 0) (wN K w 0) (lN K l 0) (cN' K χ 0) g) (f ((cfG K 0).mu g ((cfG K 0).mu g g)))) = f () := by
      refine (I_u K _).trans ?_
      show K.mul (K.add (K.mul K.one (K.mul K.one K.one)) K.zero) (f ()) = f ()
      lib_ring
    have b : I K (wN K w 0) (lN K l 0) (fun g => K.mul (sp K (cfG K 0) (wN K w 0) (lN K l 0) (cN' K χ 0) (rN K r 0) g) (f g)) = f () := by
      refine (I_u K _).trans ?_
      show K.mul (K.add (K.mul K.one (K.add (K.mul K.one (K.mul K.one (K.mul K.one K.one))) K.zero)) K.zero) (f ()) = f ()
      lib_ring
    rw [a, b]
    exact of_cert K O _ _ _ (O.le_refl K.zero) (by
      show K.add (K.mul K.one (f ())) (K.neg (f ())) = K.zero
      lib_ring)

/-- **one link is enough** -/
theorem conf (h1 : O.le K.zero K.one) (a : Wt K O (unG K) w l χ r C) : ∀ n, Wt K O (cfG K n) (wN K w n) (lN K l n) (cN' K χ n) (rN K r n) (pC K C n)
  | 0 => unit K O w l χ r C h1
  | n + 1 => prod K O (unG K) (cfG K n) w l χ r C (wN K w n) (lN K l n) (cN' K χ n) (rN K r n) (pC K C n) a (conf h1 a n)

end

end PushProd

#print axioms PushProd.I_pr
#print axioms PushProd.I_fg
#print axioms PushProd.au_pr
#print axioms PushProd.sp_pr
#print axioms PushProd.prod
#print axioms PushProd.sm_px
#print axioms PushProd.unit
#print axioms PushProd.conf
