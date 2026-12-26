/-
  T330 piece 3087. found/Pnp3087 -- H67 route (i), MagU piece MU3c-19d: the loop-state bound as a polynomial.
  stPE builds a polynomial expression from expressions for the seed count, candidate count, count bound, seed length,
  candidate length, point-code length and context length, with pe stPE n = stBound of their values (pe_stPE).
  stBound is monotone in every argument (stBound_mono). So if each of these quantities at input z is at most the
  matching polynomial in |z|, every invariant loop state at z has length at most pe stPE |z| (hL_poly) — the size
  hypothesis hL of the round loop as a theorem.
    * stPE, pe_stPE, stBound_mono, hL_poly.
  CIC dependence: none.
-/
import found.Pnp3086
namespace Found.Pnp3087
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3 (PE pe)
open Found.Pnp3080 (InvL)
open Found.Pnp3082 (BdS)
open Found.Pnp3086 (stBound invL_len)

variable {T : Ty}

/-- the polynomial of the loop-state bound. -/
def stPE (nx ny m L K P c : PE) : PE :=
  .add (.add (.add (.add (.mul (.c 4) (.mul nx (.add (.mul (.c 2) L) (.c 2))))
    (.mul (.c 4) (.add (.add (.mul (.c 12) m) (.c 6)) P))) (.mul (.c 2) c))
    (.mul (.c 2) (.mul ny (.add (.mul (.c 2) K) (.c 2))))) (.c 12)

theorem pe_stPE (nx ny m L K P c : PE) (n : Nat) :
    pe (stPE nx ny m L K P c) n = stBound (pe nx n) (pe ny n) (pe m n) (pe L n) (pe K n) (pe P n) (pe c n) := rfl

theorem lin_mono (a b : Nat) {x y : Nat} (h : x <= y) : a * x + b <= a * y + b :=
  Nat.add_le_add (Nat.mul_le_mul_left a h) (Nat.le_refl b)

/-- **stBound is monotone.** -/
theorem stBound_mono (nx ny m L K P c nx' ny' m' L' K' P' c' : Nat) (h1 : nx <= nx') (h2 : ny <= ny') (h3 : m <= m')
    (h4 : L <= L') (h5 : K <= K') (h6 : P <= P') (h7 : c <= c') :
    stBound nx ny m L K P c <= stBound nx' ny' m' L' K' P' c' :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left 4 (Nat.mul_le_mul h1 (lin_mono 2 2 h4)))
    (Nat.mul_le_mul_left 4 (Nat.add_le_add (lin_mono 12 6 h3) h6)))
    (Nat.mul_le_mul_left 2 h7))
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul h2 (lin_mono 2 2 h5)))) (Nat.le_refl 12)

/-- **the size hypothesis hL of the round loop as a theorem.** -/
theorem hL_poly (PB : List Bool -> Ty.D T -> Prop) (xsF ysF : List Bool -> List (List Bool)) (cRF : List Bool -> List Bool)
    (mF LF KF PF : List Bool -> Nat) (Qx Qy Qm QL QK QP Qc : PE) (z : List Bool)
    (hP : forall q, PB z q -> (cV (vc T q)).length <= PF z)
    (hx : forall x, List.Mem x (xsF z) -> x.length <= LF z) (hy : forall y, List.Mem y (ysF z) -> y.length <= KF z)
    (b1 : (xsF z).length <= pe Qx z.length) (b2 : (ysF z).length <= pe Qy z.length) (b3 : mF z <= pe Qm z.length)
    (b4 : LF z <= pe QL z.length) (b5 : KF z <= pe QK z.length) (b6 : PF z <= pe QP z.length)
    (b7 : (cRF z).length <= pe Qc z.length) (s : List Bool)
    (h : InvL (BdS (mF z) (PB z)) (xsF z) (ysF z) (cRF z) s) :
    s.length <= pe (stPE Qx Qy Qm QL QK QP Qc) z.length :=
  Nat.le_trans (invL_len (mF z) (LF z) (KF z) (PF z) (PB z) hP (xsF z) (ysF z) (cRF z) s hx hy h)
    (stBound_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ b1 b2 b3 b4 b5 b6 b7)

end Found.Pnp3087

#print axioms Found.Pnp3087.pe_stPE
#print axioms Found.Pnp3087.lin_mono
#print axioms Found.Pnp3087.stBound_mono
#print axioms Found.Pnp3087.hL_poly
