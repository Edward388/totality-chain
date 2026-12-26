/-
  T330 piece 3116. found/Pnp3116 -- chain 3, step C3-7 s4 (TLA9f-12, route R2): a Nat-list model of monic division
  over Z/(q+1). The seed search of the table front program tests irreducibility with window 4's AccIrrB.irrB, which
  divides by monic polynomials with lang/MonicDiv.divM over the ring znR q (elements ZN q = values below q + 1). A TL
  term only sees lists of natural numbers, so this piece gives the same division on value lists: vl maps a list of ZN q
  to its values, redN, zerosN, lastN and divN mirror MonicDiv.redL, zerosL, lastD and divM with md (q + 1) in place of
  the ring operations, and vl_divM shows that vl of the quotient and of the remainder of divM are the two components of
  divN on the value lists. Every step is definitional at the level of values.
    * vl, len_vl, addN, mulN, negN, lastN, redN, zerosN, divN, val_lastD, vl_redL, vl_zerosL, vl_divM.
  CIC dependence: none.
-/
import lang.MonicDiv
import lib.ModN
namespace Found.Pnp3116
set_option autoImplicit false
open DetChain LibRing LibMod

/-- the values of a list over Z/(q+1). -/
def vl (q : Nat) : List (ZN q) -> List Nat
  | [] => []
  | a :: l => a.val :: vl q l

theorem len_vl (q : Nat) : forall l : List (ZN q), (vl q l).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (len_vl q l)

/-- addition, multiplication and negation of values mod q + 1, as in znR q. -/
def addN (q a b : Nat) : Nat := md (q + 1) (a + b)
def mulN (q a b : Nat) : Nat := md (q + 1) (a * b)
def negN (q a : Nat) : Nat := md (q + 1) (q * a)

/-- the last entry (d for the empty list). -/
def lastN : Nat -> List Nat -> Nat
  | d, [] => d
  | _, a :: l => lastN a l

/-- the first g.length entries of s - t (g ++ [1]) on values. -/
def redN (q t : Nat) : List Nat -> List Nat -> List Nat
  | s0 :: s, g0 :: g => addN q s0 (negN q (mulN q t g0)) :: redN q t s g
  | [], g0 :: g => negN q (mulN q t g0) :: redN q t [] g
  | [], [] => []
  | _ :: _, [] => []

/-- n zero values. -/
def zerosN (q : Nat) : Nat -> List Nat
  | 0 => []
  | n + 1 => md (q + 1) 0 :: zerosN q n

/-- quotient and remainder of p by g ++ [1] on values, by recursion from the top as in divM. -/
def divN (q : Nat) (g : List Nat) : List Nat -> List Nat × List Nat
  | [] => ([], zerosN q g.length)
  | c :: p =>
    (lastN (md (q + 1) 0) (c :: (divN q g p).2) :: (divN q g p).1,
     redN q (lastN (md (q + 1) 0) (c :: (divN q g p).2)) (c :: (divN q g p).2) g)

theorem val_lastD (q : Nat) : forall (d : ZN q) (s : List (ZN q)), (MonicDiv.lastD d s).val = lastN d.val (vl q s)
  | _, [] => rfl
  | _, a :: l => val_lastD q a l

theorem vl_redL (q : Nat) (t : ZN q) : forall (s g : List (ZN q)),
    vl q (MonicDiv.redL (znR q) t s g) = redN q t.val (vl q s) (vl q g)
  | _ :: s, _ :: g => congrArg (List.cons _) (vl_redL q t s g)
  | [], _ :: g => congrArg (List.cons _) (vl_redL q t [] g)
  | [], [] => rfl
  | _ :: _, [] => rfl

theorem vl_zerosL (q : Nat) : forall n : Nat, vl q (MonicDiv.zerosL (znR q) n) = zerosN q n
  | 0 => rfl
  | n + 1 => congrArg (List.cons _) (vl_zerosL q n)

/-- **division on values**: the values of the quotient and remainder of divM are those of divN. -/
theorem vl_divM (q : Nat) (g : List (ZN q)) : forall p : List (ZN q),
    vl q (MonicDiv.divM (znR q) g p).1 = (divN q (vl q g) (vl q p)).1 /\
    vl q (MonicDiv.divM (znR q) g p).2 = (divN q (vl q g) (vl q p)).2
  | [] => by
    refine ⟨rfl, ?_⟩
    show vl q (MonicDiv.zerosL (znR q) g.length) = zerosN q (vl q g).length
    rw [len_vl]
    exact vl_zerosL q g.length
  | c :: p => by
    have ih := vl_divM q g p
    have hl : (MonicDiv.lastD (znR q).zero (c :: (MonicDiv.divM (znR q) g p).2)).val =
        lastN (md (q + 1) 0) (c.val :: (divN q (vl q g) (vl q p)).2) :=
      (val_lastD q (znR q).zero (c :: (MonicDiv.divM (znR q) g p).2)).trans
        (congrArg (fun z => lastN (md (q + 1) 0) (c.val :: z)) ih.2)
    refine ⟨?_, ?_⟩
    · show (MonicDiv.lastD (znR q).zero (c :: (MonicDiv.divM (znR q) g p).2)).val ::
          vl q (MonicDiv.divM (znR q) g p).1 = _
      rw [hl, ih.1]
      rfl
    · show vl q (MonicDiv.redL (znR q) (MonicDiv.lastD (znR q).zero (c :: (MonicDiv.divM (znR q) g p).2))
          (c :: (MonicDiv.divM (znR q) g p).2) g) = _
      rw [vl_redL, hl]
      show redN q _ (c.val :: vl q (MonicDiv.divM (znR q) g p).2) (vl q g) = _
      rw [ih.2]
      rfl

end Found.Pnp3116

#print axioms Found.Pnp3116.len_vl
#print axioms Found.Pnp3116.val_lastD
#print axioms Found.Pnp3116.vl_redL
#print axioms Found.Pnp3116.vl_zerosL
#print axioms Found.Pnp3116.vl_divM
