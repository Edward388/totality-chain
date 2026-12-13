/-
  T330 piece 1390. found/Pnp1390 -- adding and comparing on the tape (route (a)-2, step (viii),
  PNP_MAP note 91 progress 75; the sum conjuncts of cntOk, Pnp1382): AddEqAt q o p v t c e Y Nn is the
  binary adder of Pnp1302 (AddAtB, into p, ending at e) followed by the equality check of Pnp1353
  (EqBAt, p against c, at e). addeq_run: from p holding a, v holding b, t empty and c holding lc it
  ends at bsel (eqB (addL false a b) lc) Y Nn with t empty, keeping every register other than p, v, t and c).

  AddEqAt; addeq_run.
    * AddEqAt; addeq_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1389
import found.Pnp1302

namespace Found.Pnp1390

open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp70 (bsel)
open Found.Pnp1302 (addL AddAtB add_run)
open Found.Pnp1353 (eqB EqBAt eqb_run)

structure AddEqAt (q : List IIns) (o p v t c e Y Nn : Nat) : Prop where
  ad : AddAtB q o p v t e
  eq : EqBAt q e p c Y Nn

theorem addeq_run (xs : List (List Bool)) (q : List IIns) (o p v t c e Y Nn : Nat) (he : AddEqAt q o p v t c e Y Nn)
    (hpv : Nat.beq p v = false) (hvp : Nat.beq v p = false) (hpt : Nat.beq p t = false) (htp : Nat.beq t p = false)
    (hvt : Nat.beq v t = false) (htv : Nat.beq t v = false) (hpc : Nat.beq p c = false) (hcp : Nat.beq c p = false)
    (hcv : Nat.beq c v = false) (hct : Nat.beq c t = false)
    (a b lc : List Bool) (x : Nat -> List Bool) (hp : x p = a) (hv : x v = b) (ht : x t = []) (hc : x c = lc) :
    Exists fun N => Exists fun y =>
      N <= 4 * (a.length + b.length) + 4 + (3 * (addL false a b).length + 1) + (2 * (addL false a b).length + 2) /\
      IRuns xs q N o x (bsel (eqB (addL false a b) lc) Y Nn) y /\ y t = [] /\
      forall r, Nat.beq r p = false -> Nat.beq r v = false -> Nat.beq r t = false -> Nat.beq r c = false -> y r = x r := by
  obtain ⟨N1, y1, b1, R1, p1, _, t1, k1⟩ := add_run xs q o p v t e he.ad hpv hvp hpt htp hvt htv a b x hp hv ht
  have hc1 : y1 c = lc := by rw [k1 c hcp hcv hct]; exact hc
  obtain ⟨N2, y2, b2, R2, _, k2⟩ := eqb_run xs q e p c Y Nn he.eq hpc _ lc y1 p1 hc1
  exact ⟨N1 + N2, y2, Nat.add_le_add b1 b2, iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2,
    by rw [k2 t htp (Found.Pnp1289.hcd' _ _ hct)]; exact t1,
    fun r h1 h2 h3 h4 => by rw [k2 r h1 h4, k1 r h1 h2 h3]⟩

end Found.Pnp1390

#print axioms Found.Pnp1390.addeq_run
