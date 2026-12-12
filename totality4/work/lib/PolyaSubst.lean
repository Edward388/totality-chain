/-
  lib/PolyaSubst.lean — T46 shared library (G1910–G1914): substitution in polynomial expressions, Pólya certificates on
  the positive orthant, bounds for rational functions, and Handelman certificates with square factors.

    subst, subst2, subst3, eval_subst, eval_subst2, eval_subst3     evaluation commutes with substitution (G1910)
    polyaOK, polya_sound      (x + y + z)^N·P has coefficients ≥ 0, x, y, z ≥ 0, x + y + z ≠ 0 ⇒ P ≥ 0       (G1911)
    demo_polya                x² − xy + y² + z² ≥ 0 on the orthant (N = 2)                                  (G1912)
    rat_bounds                q > 0, a·q ≤ b·p and d·p ≤ c·q on [0, 1]³ from octree bisection checks (G1913)
    sq_nn, handelSE, handelSOK, handel_sos_sound   terms λ·∏ g^e·s²                                       (G1914)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Handelman

namespace LibPolyaSubst
open DetChain LibRing YMChain LibBernCheck LibBernInterval LibBernSub3 LibBernTri LibBernPos
  LibPolyExpr LibPolyExpr2 LibPolyExpr3 LibExprPos LibExprBounds LibHandelman

def subst (a : PE) : PE → PE
  | .c n => .c n
  | .X => a
  | .add u v => .add (subst a u) (subst a v)
  | .mul u v => .mul (subst a u) (subst a v)
  | .neg u => .neg (subst a u)
  | .pow u k => .pow (subst a u) k

def subst2 (a b : PE2) : PE2 → PE2
  | .c n => .c n
  | .X => a
  | .Y => b
  | .add u v => .add (subst2 a b u) (subst2 a b v)
  | .mul u v => .mul (subst2 a b u) (subst2 a b v)
  | .neg u => .neg (subst2 a b u)
  | .pow u k => .pow (subst2 a b u) k

def subst3 (a b c : PE3) : PE3 → PE3
  | .c n => .c n
  | .X => a
  | .Y => b
  | .Z => c
  | .add u v => .add (subst3 a b c u) (subst3 a b c v)
  | .mul u v => .mul (subst3 a b c u) (subst3 a b c v)
  | .neg u => .neg (subst3 a b c u)
  | .pow u k => .pow (subst3 a b c u) k

def polyaOK (P : PE3) (N : Nat) : Bool := allNN3 (toRows3 (.mul (.pow (.add (.add .X .Y) .Z) N) P))

def handelSE (gs : List PE3) : List (Nat × List Nat × PE3) → PE3
  | [] => .c 0
  | (l, e, s) :: ts => .add (.mul (.mul (.c (Int.ofNat l)) (prodE gs e)) (.mul s s)) (handelSE gs ts)

def handelSOK (P : PE3) (gs : List PE3) (ts : List (Nat × List Nat × PE3)) : Bool :=
  allNN3 (toRows3 (.add P (.neg (handelSE gs ts))))

section
variable {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero)

theorem eval_subst (a : PE) (x : R) : ∀ e : PE, evalE K (subst a e) x = evalE K e (evalE K a x)
  | .c _ => rfl
  | .X => rfl
  | .add u v => by
    show K.add (evalE K (subst a u) x) (evalE K (subst a v) x) = _
    rw [eval_subst a x u, eval_subst a x v]; rfl
  | .mul u v => by
    show K.mul (evalE K (subst a u) x) (evalE K (subst a v) x) = _
    rw [eval_subst a x u, eval_subst a x v]; rfl
  | .neg u => by
    show K.neg (evalE K (subst a u) x) = _
    rw [eval_subst a x u]; rfl
  | .pow u k => by
    show pw K (evalE K (subst a u) x) k = _
    rw [eval_subst a x u]; rfl

theorem eval_subst2 (a b : PE2) (x y : R) :
    ∀ e : PE2, evalE2 K (subst2 a b e) x y = evalE2 K e (evalE2 K a x y) (evalE2 K b x y)
  | .c _ => rfl
  | .X => rfl
  | .Y => rfl
  | .add u v => by
    show K.add (evalE2 K (subst2 a b u) x y) (evalE2 K (subst2 a b v) x y) = _
    rw [eval_subst2 a b x y u, eval_subst2 a b x y v]; rfl
  | .mul u v => by
    show K.mul (evalE2 K (subst2 a b u) x y) (evalE2 K (subst2 a b v) x y) = _
    rw [eval_subst2 a b x y u, eval_subst2 a b x y v]; rfl
  | .neg u => by
    show K.neg (evalE2 K (subst2 a b u) x y) = _
    rw [eval_subst2 a b x y u]; rfl
  | .pow u k => by
    show pw K (evalE2 K (subst2 a b u) x y) k = _
    rw [eval_subst2 a b x y u]; rfl

/-- **G1910: evaluation commutes with substitution.** -/
theorem eval_subst3 (a b c : PE3) (x y z : R) :
    ∀ e : PE3, evalE3 K (subst3 a b c e) x y z = evalE3 K e (evalE3 K a x y z) (evalE3 K b x y z) (evalE3 K c x y z)
  | .c _ => rfl
  | .X => rfl
  | .Y => rfl
  | .Z => rfl
  | .add u v => by
    show K.add (evalE3 K (subst3 a b c u) x y z) (evalE3 K (subst3 a b c v) x y z) = _
    rw [eval_subst3 a b c x y z u, eval_subst3 a b c x y z v]; rfl
  | .mul u v => by
    show K.mul (evalE3 K (subst3 a b c u) x y z) (evalE3 K (subst3 a b c v) x y z) = _
    rw [eval_subst3 a b c x y z u, eval_subst3 a b c x y z v]; rfl
  | .neg u => by
    show K.neg (evalE3 K (subst3 a b c u) x y z) = _
    rw [eval_subst3 a b c x y z u]; rfl
  | .pow u k => by
    show pw K (evalE3 K (subst3 a b c u) x y z) k = _
    rw [eval_subst3 a b c x y z u]; rfl

include h10 in
/-- **G1911: Pólya certificate.** -/
theorem polya_sound (P : PE3) (N : Nat) (h : polyaOK P N = true) (x y z : R)
    (hx : O.le K.zero x) (hy : O.le K.zero y) (hz : O.le K.zero z) (hs : K.add (K.add x y) z ≠ K.zero) :
    O.le K.zero (evalE3 K P x y z) := by
  have h1 := pev3_nn K O x y z hx hy hz _ h
  rw [← eval3_toRows3] at h1
  have hS : O.le K.zero (K.add (K.add x y) z) := nn_add K O _ _ (nn_add K O _ _ hx hy) hz
  exact cancel_nn K O _ _ (LibChebPow.pw_nonneg K O _ hS N) (pw_pos K O h10 _ hS hs N) h1

theorem sq_nn (t : R) : O.le K.zero (K.mul t t) := by
  cases O.le_total K.zero t with
  | inl h => exact O.mul_nonneg _ _ h h
  | inr h =>
    have e := O.add_le_add _ _ _ _ h (O.le_refl (K.neg t))
    rw [show K.add t (K.neg t) = K.zero by lib_ring, show K.add K.zero (K.neg t) = K.neg t by lib_ring] at e
    have m := O.mul_nonneg _ _ e e
    rw [show K.mul (K.neg t) (K.neg t) = K.mul t t by lib_ring] at m
    exact m

theorem handelSE_nn (x y z : R) (gs : List PE3) (hg : GensNN K O x y z gs) :
    ∀ ts : List (Nat × List Nat × PE3), O.le K.zero (evalE3 K (handelSE gs ts) x y z)
  | [] => O.le_refl _
  | (l, e, _s) :: ts =>
    nn_add K O _ _ (O.mul_nonneg _ _ (O.mul_nonneg _ _ (LibLCHeat.castN_nonneg K O l) (prodE_nn K O x y z gs e hg))
      (sq_nn K O _)) (handelSE_nn x y z gs hg ts)

/-- **G1914: Handelman certificate with square factors ⇒ P ≥ 0.** -/
theorem handel_sos_sound (P : PE3) (gs : List PE3) (ts : List (Nat × List Nat × PE3)) (h : handelSOK P gs ts = true)
    (x y z : R) (hx : O.le K.zero x) (hy : O.le K.zero y) (hz : O.le K.zero z) (hg : GensNN K O x y z gs) :
    O.le K.zero (evalE3 K P x y z) := by
  have h1 := pev3_nn K O x y z hx hy hz _ h
  rw [← eval3_toRows3] at h1
  exact split_nn K O _ _ h1 (handelSE_nn K O x y z gs hg ts)

include h10 in
/-- **G1913: bounds a/b ≤ p/q ≤ c/d on [0, 1]³ in multiplied form**, from three octree bisection checks (q > 0 by margin). -/
theorem rat_bounds (p q : PE3) (a b c d : Int) (N m mm r k : Nat)
    (hq : LibBernSub3.subOK3 (toRows3 (marginE3 q N)) m mm r k 0 0 0 0 0 0 = true)
    (hl : LibBernSub3.subOK3 (toRows3 (.add (.mul (.c b) p) (.neg (.mul (.c a) q)))) m mm r k 0 0 0 0 0 0 = true)
    (hu : LibBernSub3.subOK3 (toRows3 (.add (.mul (.c c) q) (.neg (.mul (.c d) p)))) m mm r k 0 0 0 0 0 0 = true)
    (x y z : R) (hx : O.le K.zero x) (hx1 : O.le K.zero (K.add K.one (K.neg x)))
    (hy : O.le K.zero y) (hy1 : O.le K.zero (K.add K.one (K.neg y)))
    (hz : O.le K.zero z) (hz1 : O.le K.zero (K.add K.one (K.neg z))) :
    (O.le K.zero (evalE3 K q x y z) ∧ evalE3 K q x y z ≠ K.zero) ∧
    O.le (K.mul (castZ K a) (evalE3 K q x y z)) (K.mul (castZ K b) (evalE3 K p x y z)) ∧
    O.le (K.mul (castZ K d) (evalE3 K p x y z)) (K.mul (castZ K c) (evalE3 K q x y z)) :=
  ⟨expr3_pos_sub K O h10 q N m mm r k hq x y z hx hx1 hy hy1 hz hz1,
   le_of_nn K O _ _ (expr3_sub K O h10 _ m mm r k hl x y z hx hx1 hy hy1 hz hz1),
   le_of_nn K O _ _ (expr3_sub K O h10 _ m mm r k hu x y z hx hx1 hy hy1 hz hz1)⟩

end

/-- x² − xy + y² + z² (strictly positive on the simplex) -/
def Pp : PE3 := .add (.add (.add (.pow .X 2) (.neg (.mul .X .Y))) (.pow .Y 2)) (.pow .Z 2)

example : polyaOK Pp 1 = false := rfl

/-- **Example (G1912): x² − xy + y² + z² ≥ 0 for x, y, z ≥ 0 not all 0** (Pólya with N = 2: (x + y + z)²·P has
    coefficients ≥ 0, N = 1 does not suffice; one `rfl`). -/
theorem demo_polya {R : Type} (K : CRing R) (O : ORing K) (h10 : K.one ≠ K.zero) (x y z : R)
    (hx : O.le K.zero x) (hy : O.le K.zero y) (hz : O.le K.zero z) (hs : K.add (K.add x y) z ≠ K.zero) :
    O.le K.zero (evalE3 K Pp x y z) :=
  polya_sound K O h10 Pp 2 rfl x y z hx hy hz hs

/-- Example: 1 − 2x + 2x² = x² + (1 − x)² ≥ 0 for x ≥ 0 by one square term (generators none). -/
theorem demo_sos {R : Type} (K : CRing R) (O : ORing K) (x y z : R)
    (hx : O.le K.zero x) (hy : O.le K.zero y) (hz : O.le K.zero z) :
    O.le K.zero (evalE3 K (.add (.add (.c 1) (.mul (.c (-2)) .X)) (.mul (.c 2) (.pow .X 2))) x y z) :=
  handel_sos_sound K O _ [] [(1, [], .add (.c 1) (.neg .X))] rfl x y z hx hy hz trivial

end LibPolyaSubst

#print axioms LibPolyaSubst.eval_subst
#print axioms LibPolyaSubst.eval_subst2
#print axioms LibPolyaSubst.eval_subst3
#print axioms LibPolyaSubst.polya_sound
#print axioms LibPolyaSubst.sq_nn
#print axioms LibPolyaSubst.handelSE_nn
#print axioms LibPolyaSubst.handel_sos_sound
#print axioms LibPolyaSubst.rat_bounds
#print axioms LibPolyaSubst.demo_polya
#print axioms LibPolyaSubst.demo_sos
