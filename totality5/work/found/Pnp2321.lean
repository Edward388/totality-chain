/-
  T330 piece 2321. found/Pnp2321 -- the length of circuit descriptions and of formula codes (cell 3, ACC0 formulas
  as circuits 5).

  The code encFa g r of a gate is r followed by lf g bits (lenF), where lf counts 3 bits per node and i + 1 bits for a
  wire or variable number i. The code of a circuit has 1 + the sum of lf g + 1 bits (lenC), and the description
  encD C o has sumG C + o + 2 bits (lenD). If every gate code has at most B bits then sumG C <= |C| (B + 1) (sumG_le).
  On the formula side the code encA f r has at least |r| + mz f + vs f bits, where vs is the sum of all variable
  numbers (encA_ge): the nesting measure and every variable number of f are bounded by its code length.
    * len_unA_eq, lf, lenF, sumG, lenC, lenD, allB, allB_app, sumG_le, le_via, vs, vsL, encA_ge, encAL_ge.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2319
import lib.Semi

namespace Found.Pnp2321

set_option autoImplicit false

open Found.Pnp314 (FmV)
open Found.Pnp679 (Circ)
open Found.Pnp760 (unA encFa encCa encD)
open Found.Pnp815 (AF AFL)
open Found.Pnp821 (encA encAL mz mzL)

theorem len_unA_eq : forall (i : Nat) (r : List Bool), (unA i r).length = r.length + i + 1
  | 0, _ => rfl
  | i + 1, r => by
    show (unA i r).length + 1 = r.length + (i + 1) + 1
    rw [len_unA_eq i r]
    lib_nat

def lf : FmV (Sum Nat Nat) -> Nat
  | .var (.inl i) => i + 4
  | .var (.inr w) => w + 4
  | .cst _ => 3
  | .neg f => lf f + 3
  | .and f g => lf f + lf g + 3
  | .or f g => lf f + lf g + 3

theorem lenF : forall (g : FmV (Sum Nat Nat)) (r : List Bool), (encFa g r).length = r.length + lf g
  | .var (.inl i), r => by
    show (unA i r).length + 1 + 1 + 1 = r.length + (i + 4)
    rw [len_unA_eq]
    lib_nat
  | .var (.inr w), r => by
    show (unA w r).length + 1 + 1 + 1 = r.length + (w + 4)
    rw [len_unA_eq]
    lib_nat
  | .cst _, r => rfl
  | .neg f, r => by
    show (encFa f r).length + 1 + 1 + 1 = r.length + (lf f + 3)
    rw [lenF f r]
    lib_nat
  | .and f g, r => by
    show (encFa f (encFa g r)).length + 1 + 1 + 1 = r.length + (lf f + lf g + 3)
    rw [lenF f, lenF g r]
    lib_nat
  | .or f g, r => by
    show (encFa f (encFa g r)).length + 1 + 1 + 1 = r.length + (lf f + lf g + 3)
    rw [lenF f, lenF g r]
    lib_nat

def sumG : Circ -> Nat
  | [] => 0
  | g :: C => lf g + 1 + sumG C

theorem lenC : forall (C : Circ) (r : List Bool), (encCa C r).length = r.length + 1 + sumG C
  | [], _ => rfl
  | g :: C, r => by
    show (encFa g (encCa C r)).length + 1 = r.length + 1 + (lf g + 1 + sumG C)
    rw [lenF, lenC C r]
    lib_nat

theorem lenD (C : Circ) (o : Nat) : (encD C o).length = sumG C + o + 2 := by
  show (unA o (encCa C [])).length = _
  rw [len_unA_eq, lenC]
  show 0 + 1 + sumG C + o + 1 = sumG C + o + 2
  lib_nat

def allB (B : Nat) : Circ -> Prop
  | [] => True
  | g :: C => lf g <= B /\ allB B C

theorem allB_app (B : Nat) : forall (C D : Circ), allB B C -> allB B D -> allB B (C ++ D)
  | [], _, _, hD => hD
  | _ :: C, D, hC, hD => And.intro hC.1 (allB_app B C D hC.2 hD)

theorem sumG_le (B : Nat) : forall (C : Circ), allB B C -> sumG C <= C.length * (B + 1)
  | [], _ => Nat.zero_le _
  | g :: C, h => by
    show lf g + 1 + sumG C <= (C.length + 1) * (B + 1)
    rw [Nat.succ_mul, Nat.add_comm (C.length * (B + 1))]
    exact Nat.add_le_add (Nat.succ_le_succ h.1) (sumG_le B C h.2)

theorem le_via (a b a' b' : Nat) (h : a' <= b') (h1 : a = a') (h2 : b' = b) : a <= b := by
  rw [h1, <- h2]
  exact h

mutual
def vs : AF -> Nat
  | .var i => i
  | .neg f => vs f
  | .andG l => vsL l
  | .orG l => vsL l
  | .modG _ l => vsL l
def vsL : AFL -> Nat
  | .nil => 0
  | .cons f l => vs f + vsL l
end

mutual
theorem encA_ge : forall (f : AF) (r : List Bool), r.length + mz f + vs f <= (encA f r).length
  | .var i, r => by
    show r.length + 0 + i <= (unA i r).length + 1 + 1
    rw [len_unA_eq]
    exact le_via _ _ (r.length + i) (r.length + i + 3) (Nat.le_add_right _ 3) (by lib_nat) (by lib_nat)
  | .neg f, r => by
    show r.length + (mz f + 1) + vs f <= (encA f r).length + 1 + 1
    exact le_via _ _ (r.length + mz f + vs f + 1) ((encA f r).length + 2)
      (Nat.add_le_add (encA_ge f r) (Nat.le_succ 1)) (by lib_nat) (by lib_nat)
  | .andG l, r => by
    show r.length + (mzL l + 1) + vsL l <= (encAL l r).length + 1 + 1 + 1
    exact le_via _ _ (r.length + mzL l + vsL l + 1) ((encAL l r).length + 3)
      (Nat.add_le_add (encAL_ge l r) (Nat.le_add_left 1 2)) (by lib_nat) (by lib_nat)
  | .orG l, r => by
    show r.length + (mzL l + 1) + vsL l <= (encAL l r).length + 1 + 1 + 1
    exact le_via _ _ (r.length + mzL l + vsL l + 1) ((encAL l r).length + 3)
      (Nat.add_le_add (encAL_ge l r) (Nat.le_add_left 1 2)) (by lib_nat) (by lib_nat)
  | .modG m l, r => by
    show r.length + (mzL l + 1) + vsL l <= (unA m (encAL l r)).length + 1 + 1
    rw [len_unA_eq]
    exact le_via _ _ (r.length + mzL l + vsL l + 1) ((encAL l r).length + (m + 3))
      (Nat.add_le_add (encAL_ge l r) (Nat.le_add_left 1 (m + 2))) (by lib_nat) (by lib_nat)

theorem encAL_ge : forall (l : AFL) (r : List Bool), r.length + mzL l + vsL l <= (encAL l r).length
  | .nil, r => by
    show r.length + 0 + 0 <= r.length + 1
    exact le_via _ _ r.length (r.length + 1) (Nat.le_succ _) (by lib_nat) rfl
  | .cons f l, r => by
    have h1 := encAL_ge l r
    have h2 := encA_ge f (encAL l r)
    show r.length + (mz f + mzL l + 1) + (vs f + vsL l) <= (encA f (encAL l r)).length + 1
    have h3 : r.length + mzL l + vsL l + (mz f + vs f) <= (encAL l r).length + mz f + vs f :=
      le_via _ _ _ _ (Nat.add_le_add_right h1 (mz f + vs f)) rfl (by lib_nat)
    exact le_via _ _ (r.length + mzL l + vsL l + (mz f + vs f) + 1) ((encA f (encAL l r)).length + 1)
      (Nat.succ_le_succ (Nat.le_trans h3 h2)) (by lib_nat) rfl
end

end Found.Pnp2321
#print axioms Found.Pnp2321.len_unA_eq
#print axioms Found.Pnp2321.lf
#print axioms Found.Pnp2321.lenF
#print axioms Found.Pnp2321.sumG
#print axioms Found.Pnp2321.lenC
#print axioms Found.Pnp2321.lenD
#print axioms Found.Pnp2321.allB
#print axioms Found.Pnp2321.allB_app
#print axioms Found.Pnp2321.sumG_le
#print axioms Found.Pnp2321.le_via
#print axioms Found.Pnp2321.vs
#print axioms Found.Pnp2321.vsL
#print axioms Found.Pnp2321.encA_ge
#print axioms Found.Pnp2321.encAL_ge
