/-
  T330 piece 3144. found/Pnp3144 -- chain 3, step C3-7 s4 (TLA9f-16i, route R2): window 4's coefficient and coefficient
  vector of the seed field on value lists. coef x y i = idxA (trc (y x^i) E) p (AccFqVec) is coefN, the index search
  idxN of trcN applied to qmulN y (powN x i) (vl_coef, from vl_idxA, vl_trc, vl_qmul, vl_pw of Pnp3140–3142), and the
  coefficient vector vecA x y i n = (coef i, ..., coef (i + n - 1)) is vecN (vl_vecA).
    * coefN, vl_coef, vecN, vl_vecA.
  CIC dependence: none.
-/
import found.Pnp3143
namespace Found.Pnp3144
set_option autoImplicit false
open DetChain LibRing LibMod
open Found.Pnp3116 (vl)
open Found.Pnp3132 (qmulN vl_qmul)
open Found.Pnp3138 (powN)
open Found.Pnp3140 (qoneN trcN vl_trc vl_pw)
open Found.Pnp3142 (idxN vl_idxA)

/-- the coefficient on value lists. -/
def coefN (q : Nat) (g : List Nat) (E : Nat) (xv yv : List Nat) (i : Nat) : Nat :=
  idxN q g (trcN q g (qmulN q g yv (powN q g xv (qoneN q g) i)) E) (q + 1)

theorem vl_coef (q : Nat) (F : ResEuclid.FieldT (znR q)) (h : List (ZN q)) (d : DecidableEq (PolQuot.QT (znR q) F h))
    (E : Nat) (x y : PolQuot.QT (znR q) F h) (i : Nat) :
    @LibAccFqVec.coef (PolQuot.QT (znR q) F h) d (PolQuot.qRing (znR q) F h) q E x y i =
      coefN q (vl q h) E (vl q x.1.1) (vl q y.1.1) i := by
  unfold LibAccFqVec.coef
  rw [vl_idxA, vl_trc, vl_qmul, vl_pw]
  rfl

/-- the coefficient vector on value lists. -/
def vecN (q : Nat) (g : List Nat) (E : Nat) (xv yv : List Nat) : Nat -> Nat -> List Nat
  | _, 0 => []
  | i, n + 1 => coefN q g E xv yv i :: vecN q g E xv yv (i + 1) n

/-- **window 4's coefficient vector on value lists.** -/
theorem vl_vecA (q : Nat) (F : ResEuclid.FieldT (znR q)) (h : List (ZN q)) (d : DecidableEq (PolQuot.QT (znR q) F h))
    (E : Nat) (x y : PolQuot.QT (znR q) F h) : forall i n : Nat,
    @LibAccFqVec.vecA (PolQuot.QT (znR q) F h) d (PolQuot.qRing (znR q) F h) q E x y i n =
      vecN q (vl q h) E (vl q x.1.1) (vl q y.1.1) i n
  | _, 0 => rfl
  | i, n + 1 => by
    show @LibAccFqVec.coef (PolQuot.QT (znR q) F h) d (PolQuot.qRing (znR q) F h) q E x y i ::
      @LibAccFqVec.vecA (PolQuot.QT (znR q) F h) d (PolQuot.qRing (znR q) F h) q E x y (i + 1) n = _
    rw [vl_coef, vl_vecA q F h d E x y (i + 1) n]
    rfl

end Found.Pnp3144

#print axioms Found.Pnp3144.vl_coef
#print axioms Found.Pnp3144.vl_vecA
