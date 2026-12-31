/-
  T330 piece 3263. found/Pnp3263 -- H67 route (i), step MU3c UniGood U3b-3: the seed goodness test as one Boolean
  function under NPinP. goodT = allW gV bG (Pnp3256 over the pairwise verifier gV of Pnp3261, witness bound
  pe bG k = k + k) is computed by a register program when NP_RM is in P_RM (bf_goodT; NPinP stays a hypothesis).
  On the honest context of a round, goodT accepts exactly when at most one good circuit agrees with f on the points
  (goodT_iff), since the context carries 1^L and so has length at least L.
    * bG, goodT, bf_goodT, L_le_gIn, goodT_of_ec, ec_of_goodT, goodT_iff.
  CIC dependence: none.
-/
import found.Pnp3261
import found.Pnp3256
import found.Pnp983
namespace Found.Pnp3263
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp3 (PE pe)
open Found.Pnp1010 (BF)
open Found.Pnp2641 (Ec)
open Found.Pnp2665 (RW)
open Found.Pnp3256 (allW allW_iff bf_allW)
open Found.Pnp3261 (gV bf_gV gIn gV_of_ec ec_of_gV)

/-- the witness bound k + k. -/
def bG : PE := .add .x .x

/-- the seed goodness test. -/
def goodT : List Bool -> Bool := allW gV bG

/-- **under NPinP the goodness test is one register program.** -/
theorem bf_goodT (hp : Found.Pnp3035.NPinP) : BF Found.Pnp267.T goodT := bf_allW gV bG hp bf_gV

theorem L_le_gIn (n L : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) :
    L <= (gIn n L f q).length := by
  have h1 : (tr L).length <= (enc (tr L) (enc (tr (Found.Pnp2673.pairsOf f (q.1 ++ [q.2])).length)
      (Found.Pnp2629.pchain (Found.Pnp2673.pairsOf f (q.1 ++ [q.2]))))).length := Found.Pnp983.le_enc _ _
  rw [Found.Owf147.tr_len] at h1
  exact Nat.le_trans h1 (Found.Pnp242.len_enc _ _)

theorem goodT_of_ec (n L : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool))
    (hE : Ec f (RW n L L) (q.1 ++ [q.2]) <= 1) : goodT (gIn n L f q) = true :=
  (allW_iff gV bG (gIn n L f q)).mpr (fun W _ => gV_of_ec n L f q hE W)

theorem ec_of_goodT (n L : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool))
    (hg : goodT (gIn n L f q) = true) : Ec f (RW n L L) (q.1 ++ [q.2]) <= 1 := by
  have hall := (allW_iff gV bG (gIn n L f q)).mp hg
  refine ec_of_gV n L f q (fun W hW => hall W ?_)
  show W.length <= (gIn n L f q).length + (gIn n L f q).length
  rw [hW]
  exact Nat.add_le_add (L_le_gIn n L f q) (L_le_gIn n L f q)

/-- **the goodness test accepts exactly when at most one good circuit agrees.** -/
theorem goodT_iff (n L : Nat) (f : List Bool -> Bool) (q : Prod (List (List Bool)) (List Bool)) :
    goodT (gIn n L f q) = true <-> Ec f (RW n L L) (q.1 ++ [q.2]) <= 1 :=
  ⟨ec_of_goodT n L f q, goodT_of_ec n L f q⟩

end Found.Pnp3263

#print axioms Found.Pnp3263.bf_goodT
#print axioms Found.Pnp3263.L_le_gIn
#print axioms Found.Pnp3263.goodT_of_ec
#print axioms Found.Pnp3263.ec_of_goodT
#print axioms Found.Pnp3263.goodT_iff
