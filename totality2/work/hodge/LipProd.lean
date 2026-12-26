/-
  hodge/LipProd.lean — HODGE goal HC-T1d-2c-6a (the product rule at the rational level, toward the smoothness of
  the Segre product maps): for maps f, g : simplex -> Q(i) with value bounds X, Y, a derivative bound D1 for f,
  Lipschitz constants and quadratic C^1 remainders,
      |f g|  <= X Y                                   (bd_mul)
      |f g (s) - f g (t)| <= (K1 Y + X K2) delta      (lip_mul, CloseL s t delta)
      |f + g| <= X + Y, Lip(f + g) <= K1 + K2          (bd_add, lip_add)
      remainder of f g with derivative f' g + f g' <= (L1 Y + X L2 + D1 K2) h^2   (rem_mul)
  from a1 b1 - a0 b0 - h (a' b0 + a0 b') = r_a b1 + a0 r_b + h a' (b1 - b0) (rem_alg), hodge/GProd.mul_bd,
  prod_bd and hodge/GTri.tri_sq.
    BdOn, LipOn, LipB, rem, RemOn, fmul, fadd, dmul, absq, bd_mul, lip_mul, bd_add, lip_add, rem_alg, h0_bd, rem_mul
  Lean 4 core plus hodge/GProd, hodge/QAbs, hodge/PpLip. Proofs by hand.
-/
import hodge.GProd
import hodge.QAbs
import hodge.PpLip

namespace LipProd
open Open.HodgeF LibRat Open.RQ LibRing GTri GProd

local notation "A" => ratR.add
local notation "M" => ratR.mul
local notation "N" => ratR.neg

/-- |f| <= B on the simplex. -/
def BdOn (d : Nat) (f : List Q → GQ) (B : Q) : Prop :=
  ∀ t, InSimplex d t → ratPos.nn (A (M B B) (N (gnorm2 (f t))))

/-- |f s - f t| <= K delta when s, t are delta-close. -/
def LipOn (d : Nat) (f : List Q → GQ) (K : Q) : Prop :=
  ∀ s t δ, InSimplex d s → InSimplex d t → ratPos.nn δ → CloseL s t δ →
    ratPos.nn (A (M (M K δ) (M K δ)) (N (gnorm2 (gsub (f s) (f t)))))

/-- |f (t + h e_b) - f t| <= K |h|. -/
def LipB (d : Nat) (f : List Q → GQ) (K : Q) : Prop :=
  ∀ t b h, b < d → InSimplex d t → InSimplex d (bump t b h) →
    ratPos.nn (A (M (M K (absQ h)) (M K (absQ h))) (N (gnorm2 (gsub (f (bump t b h)) (f t)))))

/-- The C^1 remainder f (t + h e_b) - f t - h f'_b t. -/
def rem (f : List Q → GQ) (f' : Nat → List Q → GQ) (t : List Q) (b : Nat) (h : Q) : GQ :=
  gsub (gsub (f (bump t b h)) (f t)) (gmul (h, zeroQ) (f' b t))

/-- The remainder is at most L h^2. -/
def RemOn (d : Nat) (f : List Q → GQ) (f' : Nat → List Q → GQ) (L : Q) : Prop :=
  ∀ t b h, b < d → InSimplex d t → InSimplex d (bump t b h) →
    ratPos.nn (A (M (M L (M h h)) (M L (M h h))) (N (gnorm2 (rem f f' t b h))))

def fmul (f g : List Q → GQ) : List Q → GQ := fun t => gmul (f t) (g t)

def fadd (f g : List Q → GQ) : List Q → GQ := fun t => gadd (f t) (g t)

/-- The derivative of a product. -/
def dmul (f g : List Q → GQ) (f' g' : Nat → List Q → GQ) : Nat → List Q → GQ :=
  fun b t => gadd (gmul (f' b t) (g t)) (gmul (f t) (g' b t))

theorem absq (x : Q) : M (absQ x) (absQ x) = M x x := QAbs.abs_sq x

/-- **Bound of a product.** -/
theorem bd_mul (d : Nat) (f g : List Q → GQ) (X Y : Q) (hY : ratPos.nn Y) (hf : BdOn d f X) (hg : BdOn d g Y) :
    BdOn d (fmul f g) (M X Y) :=
  fun t ht => mul_bd (f t) (g t) X Y hY (hf t ht) (hg t ht)

/-- **Lipschitz constant of a product.** -/
theorem lip_mul (d : Nat) (f g : List Q → GQ) (X Y K1 K2 : Q) (hX : ratPos.nn X) (hY : ratPos.nn Y)
    (hK1 : ratPos.nn K1) (hK2 : ratPos.nn K2) (bf : BdOn d f X) (bg : BdOn d g Y) (lf : LipOn d f K1)
    (lg : LipOn d g K2) : LipOn d (fmul f g) (A (M K1 Y) (M X K2)) := fun s t δ hs ht hδ hc => by
  have p := prod_bd (f s) (f t) (g s) (g t) X Y (M K1 δ) (M K2 δ) hX hY (ratPos.nn_mul _ _ hK1 hδ)
    (ratPos.nn_mul _ _ hK2 hδ) (lf s t δ hs ht hδ hc) (bg s hs) (bf t ht) (lg s t δ hs ht hδ hc)
  show ratPos.nn (A (M (M (A (M K1 Y) (M X K2)) δ) (M (A (M K1 Y) (M X K2)) δ))
    (N (gnorm2 (gsub (gmul (f s) (g s)) (gmul (f t) (g t))))))
  revert p
  generalize gnorm2 (gsub (gmul (f s) (g s)) (gmul (f t) (g t))) = G
  intro p
  exact PpLip.nn_eq (by lib_ring) p

theorem gsub_add (a b c e : GQ) : gsub (gadd a b) (gadd c e) = gadd (gsub a c) (gsub b e) :=
  g_ext _ _
    (show (A (A a.1 b.1) (N (A c.1 e.1))) = (A (A a.1 (N c.1)) (A b.1 (N e.1))) by lib_ring)
    (show (A (A a.2 b.2) (N (A c.2 e.2))) = (A (A a.2 (N c.2)) (A b.2 (N e.2))) by lib_ring)

/-- **Bound of a sum.** -/
theorem bd_add (d : Nat) (f g : List Q → GQ) (X Y : Q) (hX : ratPos.nn X) (hY : ratPos.nn Y) (hf : BdOn d f X)
    (hg : BdOn d g Y) : BdOn d (fadd f g) (A X Y) :=
  fun t ht => tri_sq (f t) (g t) X Y hX hY (hf t ht) (hg t ht)

/-- **Lipschitz constant of a sum.** -/
theorem lip_add (d : Nat) (f g : List Q → GQ) (K1 K2 : Q) (hK1 : ratPos.nn K1) (hK2 : ratPos.nn K2)
    (lf : LipOn d f K1) (lg : LipOn d g K2) : LipOn d (fadd f g) (A K1 K2) := fun s t δ hs ht hδ hc => by
  have p := tri_sq (gsub (f s) (f t)) (gsub (g s) (g t)) (M K1 δ) (M K2 δ) (ratPos.nn_mul _ _ hK1 hδ)
    (ratPos.nn_mul _ _ hK2 hδ) (lf s t δ hs ht hδ hc) (lg s t δ hs ht hδ hc)
  rw [← gsub_add] at p
  show ratPos.nn (A (M (M (A K1 K2) δ) (M (A K1 K2) δ)) (N (gnorm2 (gsub (gadd (f s) (g s)) (gadd (f t) (g t))))))
  revert p
  generalize gnorm2 (gsub (gadd (f s) (g s)) (gadd (f t) (g t))) = G
  intro p
  exact PpLip.nn_eq (by lib_ring) p

/-- **The product remainder identity.** -/
theorem rem_alg (a0 a1 da b0 b1 db : GQ) (h : Q) :
    gsub (gsub (gmul a1 b1) (gmul a0 b0)) (gmul (h, zeroQ) (gadd (gmul da b0) (gmul a0 db)))
      = gadd (gadd (gmul (gsub (gsub a1 a0) (gmul (h, zeroQ) da)) b1) (gmul a0 (gsub (gsub b1 b0) (gmul (h, zeroQ) db))))
          (gmul (gmul (h, zeroQ) da) (gsub b1 b0)) :=
  g_ext _ _
    (show (A (A (A (M a1.1 b1.1) (N (M a1.2 b1.2))) (N (A (M a0.1 b0.1) (N (M a0.2 b0.2))))) (N (A (M h (A (A (M da.1 b0.1) (N (M da.2 b0.2))) (A (M a0.1 db.1) (N (M a0.2 db.2))))) (N (M ratR.zero (A (A (M da.1 b0.2) (M da.2 b0.1)) (A (M a0.1 db.2) (M a0.2 db.1))))))))
        = (A (A (A (M (A (A a1.1 (N a0.1)) (N (A (M h da.1) (N (M ratR.zero da.2))))) b1.1) (N (M (A (A a1.2 (N a0.2)) (N (A (M h da.2) (M ratR.zero da.1)))) b1.2))) (A (M a0.1 (A (A b1.1 (N b0.1)) (N (A (M h db.1) (N (M ratR.zero db.2)))))) (N (M a0.2 (A (A b1.2 (N b0.2)) (N (A (M h db.2) (M ratR.zero db.1)))))))) (A (M (A (M h da.1) (N (M ratR.zero da.2))) (A b1.1 (N b0.1))) (N (M (A (M h da.2) (M ratR.zero da.1)) (A b1.2 (N b0.2)))))) by lib_ring)
    (show (A (A (A (M a1.1 b1.2) (M a1.2 b1.1)) (N (A (M a0.1 b0.2) (M a0.2 b0.1)))) (N (A (M h (A (A (M da.1 b0.2) (M da.2 b0.1)) (A (M a0.1 db.2) (M a0.2 db.1)))) (M ratR.zero (A (A (M da.1 b0.1) (N (M da.2 b0.2))) (A (M a0.1 db.1) (N (M a0.2 db.2))))))))
        = (A (A (A (M (A (A a1.1 (N a0.1)) (N (A (M h da.1) (N (M ratR.zero da.2))))) b1.2) (M (A (A a1.2 (N a0.2)) (N (A (M h da.2) (M ratR.zero da.1)))) b1.1)) (A (M a0.1 (A (A b1.2 (N b0.2)) (N (A (M h db.2) (M ratR.zero db.1))))) (M a0.2 (A (A b1.1 (N b0.1)) (N (A (M h db.1) (N (M ratR.zero db.2)))))))) (A (M (A (M h da.1) (N (M ratR.zero da.2))) (A b1.2 (N b0.2))) (M (A (M h da.2) (M ratR.zero da.1)) (A b1.1 (N b0.1))))) by lib_ring)

/-- |(h, 0)| <= |h|. -/
theorem h0_bd (h : Q) : ratPos.nn (A (M (absQ h) (absQ h)) (N (gnorm2 (h, zeroQ)))) := by
  show ratPos.nn (A (M (absQ h) (absQ h)) (N (A (M h h) (M ratR.zero ratR.zero))))
  rw [absq]
  exact PpLip.nn_eq (b := M ratR.zero ratR.zero) (by lib_ring) (ratPos.nn_sq ratR.zero)

/-- **The remainder of a product: at most (L1 Y + X L2 + D1 K2) h^2.** -/
theorem rem_mul (d : Nat) (f g : List Q → GQ) (f' g' : Nat → List Q → GQ) (X Y D1 K2 L1 L2 : Q)
    (hX : ratPos.nn X) (hY : ratPos.nn Y) (hD1 : ratPos.nn D1) (hK2 : ratPos.nn K2) (hL1 : ratPos.nn L1)
    (hL2 : ratPos.nn L2) (bf : BdOn d f X) (bg : BdOn d g Y) (bf' : ∀ b, b < d → BdOn d (f' b) D1)
    (lg : LipB d g K2) (rf : RemOn d f f' L1) (rg : RemOn d g g' L2) :
    RemOn d (fmul f g) (dmul f g f' g') (A (A (M L1 Y) (M X L2)) (M D1 K2)) := fun t b h hb ht hbt => by
  show ratPos.nn (A (M (M (A (A (M L1 Y) (M X L2)) (M D1 K2)) (M h h)) (M (A (A (M L1 Y) (M X L2)) (M D1 K2)) (M h h)))
    (N (gnorm2 (gsub (gsub (gmul (f (bump t b h)) (g (bump t b h))) (gmul (f t) (g t)))
      (gmul (h, zeroQ) (gadd (gmul (f' b t) (g t)) (gmul (f t) (g' b t))))))))
  rw [rem_alg]
  have hh : ratPos.nn (M h h) := ratPos.nn_sq h
  have ha : ratPos.nn (absQ h) := QAbs.abs_nn h
  have p1 := mul_bd (rem f f' t b h) (g (bump t b h)) (M L1 (M h h)) Y hY (rf t b h hb ht hbt) (bg _ hbt)
  have p2 := mul_bd (f t) (rem g g' t b h) X (M L2 (M h h)) (ratPos.nn_mul _ _ hL2 hh) (bf t ht) (rg t b h hb ht hbt)
  have p30 := mul_bd (h, zeroQ) (f' b t) (absQ h) D1 hD1 (h0_bd h) (bf' b hb t ht)
  have p3 := mul_bd (gmul (h, zeroQ) (f' b t)) (gsub (g (bump t b h)) (g t)) (M (absQ h) D1) (M K2 (absQ h))
    (ratPos.nn_mul _ _ hK2 ha) p30 (lg t b h hb ht hbt)
  have hx : ratPos.nn (M (M L1 (M h h)) Y) := ratPos.nn_mul _ _ (ratPos.nn_mul _ _ hL1 hh) hY
  have hy : ratPos.nn (M X (M L2 (M h h))) := ratPos.nn_mul _ _ hX (ratPos.nn_mul _ _ hL2 hh)
  have hz : ratPos.nn (M (M (absQ h) D1) (M K2 (absQ h))) :=
    ratPos.nn_mul _ _ (ratPos.nn_mul _ _ ha hD1) (ratPos.nn_mul _ _ hK2 ha)
  have t12 := tri_sq _ _ _ _ hx hy p1 p2
  have t123 := tri_sq _ _ _ _ (ratPos.nn_add _ _ hx hy) hz t12 p3
  have ez : M (M (absQ h) D1) (M K2 (absQ h)) = M (M D1 K2) (M h h) := by
    have e1 : M (M (absQ h) D1) (M K2 (absQ h)) = M (M D1 K2) (M (absQ h) (absQ h)) := by
      generalize absQ h = ah
      lib_ring
    rw [e1, absq]
  have eB : A (A (M (M L1 (M h h)) Y) (M X (M L2 (M h h)))) (M (M (absQ h) D1) (M K2 (absQ h)))
      = M (A (A (M L1 Y) (M X L2)) (M D1 K2)) (M h h) := by
    rw [ez]
    lib_ring
  rw [eB] at t123
  exact t123

end LipProd

#print axioms LipProd.BdOn
#print axioms LipProd.LipOn
#print axioms LipProd.LipB
#print axioms LipProd.rem
#print axioms LipProd.RemOn
#print axioms LipProd.fmul
#print axioms LipProd.fadd
#print axioms LipProd.dmul
#print axioms LipProd.absq
#print axioms LipProd.bd_mul
#print axioms LipProd.lip_mul
#print axioms LipProd.gsub_add
#print axioms LipProd.bd_add
#print axioms LipProd.lip_add
#print axioms LipProd.rem_alg
#print axioms LipProd.h0_bd
#print axioms LipProd.rem_mul
