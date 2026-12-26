/-
  T330 piece 3132. found/Pnp3132 -- chain 3, step C3-7 s4 (TLA9f-16a, route R2): the multiplication of the seed field
  F_p[x]/(g) on value lists. Window 4's ffPoly takes the quotient ring PolQuot.qRing over znR q, whose product of a and
  b is red (pMul a b): the trimmed remainder by g ++ [1] of the trimmed polynomial product. A TL term only sees value
  lists, so addLN, scalN, mulLN, czN and trimN mirror Mot58.addR, scal, mulR and Mot57.cz, trim with md (q + 1) and the
  zero test val == 0 (any zero test of znR q is that one, Pnp3118.isZ_val). Their value maps agree (vl_addR, vl_scal,
  vl_mulR, vl_cz, vl_trim), and so the values of a product in qRing are qmulN q (vl g) (vl a) (vl b) =
  trimN (divN g (trimN (mulLN a b))).2 (vl_qmul).
    * addLN, scalN, mulLN, czN, trimN, qmulN, vl_addR, vl_scal, vl_mulR, vl_cz, vl_trim, vl_pMul, vl_red, vl_qmul.
  CIC dependence: none.
-/
import found.Pnp3118
import lang.PolQuot
namespace Found.Pnp3132
set_option autoImplicit false
open DetChain LibRing LibMod
open Found.Pnp3116 (vl divN vl_divM addN mulN)
open Found.Mot57 (trim cz)
open Found.Mot58 (addR scal mulR)

/-- coefficientwise sum on values. -/
def addLN (q : Nat) : List Nat -> List Nat -> List Nat
  | [], r => r
  | a :: p, [] => a :: p
  | a :: p, b :: r => addN q a b :: addLN q p r

/-- c times every entry. -/
def scalN (q c : Nat) : List Nat -> List Nat
  | [] => []
  | x :: l => mulN q c x :: scalN q c l

/-- the polynomial product on values. -/
def mulLN (q : Nat) : List Nat -> List Nat -> List Nat
  | [], _ => []
  | a :: p, r => addLN q (scalN q a r) (md (q + 1) 0 :: mulLN q p r)

/-- put a in front, dropping a lone zero. -/
def czN (a : Nat) : List Nat -> List Nat
  | [] => cond (Nat.beq a 0) [] [a]
  | b :: t => a :: b :: t

/-- remove trailing zeros. -/
def trimN : List Nat -> List Nat
  | [] => []
  | a :: l => czN a (trimN l)

/-- the product in F_p[x]/(g ++ [1]) on values. -/
def qmulN (q : Nat) (g a b : List Nat) : List Nat := trimN (divN q g (trimN (mulLN q a b))).2

theorem vl_addR (q : Nat) : forall p r : List (ZN q), vl q (addR (znR q) p r) = addLN q (vl q p) (vl q r)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: p, _ :: r => congrArg (List.cons _) (vl_addR q p r)

theorem vl_scal (q : Nat) (c : ZN q) : forall l : List (ZN q), vl q (scal (znR q) c l) = scalN q c.val (vl q l)
  | [] => rfl
  | _ :: l => congrArg (List.cons _) (vl_scal q c l)

theorem vl_mulR (q : Nat) : forall p r : List (ZN q), vl q (mulR (znR q) p r) = mulLN q (vl q p) (vl q r)
  | [], _ => rfl
  | a :: p, r => by
    show vl q (addR (znR q) (scal (znR q) a r) ((znR q).zero :: mulR (znR q) p r)) = _
    rw [vl_addR, vl_scal]
    show addLN q (scalN q a.val (vl q r)) ((znR q).zero.val :: vl q (mulR (znR q) p r)) = _
    rw [vl_mulR q p r]
    rfl

theorem vl_cz (q : Nat) (Z : Found.Mot60.ZTest (znR q)) (a : ZN q) :
    forall l : List (ZN q), vl q (cz Z.isZ a l) = czN a.val (vl q l)
  | [] => by
    show vl q (match Z.isZ a with | true => [] | false => [a]) = cond (Nat.beq a.val 0) [] [a.val]
    rw [Found.Pnp3118.isZ_val q Z a]
    cases Nat.beq a.val 0 with
    | true => rfl
    | false => rfl
  | _ :: _ => rfl

theorem vl_trim (q : Nat) (Z : Found.Mot60.ZTest (znR q)) : forall l : List (ZN q), vl q (trim Z.isZ l) = trimN (vl q l)
  | [] => rfl
  | a :: l => by
    show vl q (cz Z.isZ a (trim Z.isZ l)) = czN a.val (trimN (vl q l))
    rw [vl_cz q Z a, vl_trim q Z l]

theorem vl_pMul (q : Nat) (Z : Found.Mot60.ZTest (znR q)) (p r : Found.Mot60.PolT (znR q) Z) :
    vl q (Found.Mot60.pMul (znR q) Z p r).1 = trimN (mulLN q (vl q p.1) (vl q r.1)) := by
  show vl q (trim Z.isZ (mulR (znR q) p.1 r.1)) = _
  rw [vl_trim, vl_mulR]

theorem vl_red (q : Nat) (F : ResEuclid.FieldT (znR q)) (h : List (ZN q)) (x : Found.Mot60.PolT (znR q) F.Z) :
    vl q (PolQuot.red (znR q) F h x).1 = trimN (divN q (vl q h) (vl q x.1)).2 := by
  show vl q (trim F.Z.isZ (MonicDiv.divM (znR q) h x.1).2) = _
  rw [vl_trim, (vl_divM q h x.1).2]

/-- **the product of the seed field on values.** -/
theorem vl_qmul (q : Nat) (F : ResEuclid.FieldT (znR q)) (h : List (ZN q)) (a b : PolQuot.QT (znR q) F h) :
    vl q ((PolQuot.qRing (znR q) F h).mul a b).1.1 = qmulN q (vl q h) (vl q a.1.1) (vl q b.1.1) := by
  show vl q (PolQuot.red (znR q) F h (Found.Mot60.pMul (znR q) F.Z a.1 b.1)).1 = _
  rw [vl_red, vl_pMul]
  rfl

end Found.Pnp3132

#print axioms Found.Pnp3132.vl_addR
#print axioms Found.Pnp3132.vl_scal
#print axioms Found.Pnp3132.vl_mulR
#print axioms Found.Pnp3132.vl_cz
#print axioms Found.Pnp3132.vl_trim
#print axioms Found.Pnp3132.vl_pMul
#print axioms Found.Pnp3132.vl_red
#print axioms Found.Pnp3132.vl_qmul
