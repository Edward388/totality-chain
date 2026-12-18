/-
  T330 piece 1567. found/Pnp1567 -- the source hypothesis from the record condition (route (a)-2,
  PNP_MAP note 91 progress 202, step (c3-b)): Pnp1566 asked for the node field of the claim to be the
  node bits bitsW W u, which fails by the flag bit (the claim cell is fl :: L with L one bit
  shorter). The record condition EntOk.on (Pnp1429) instead ties the own slot read at L to the value
  at the claimed position: decC (ownO ps L) = appO (f r) (nN k') where the predecessor value is
  (pc, gLL f nk). Padding with none cells does not change a cell read (nthC_pad). So with a checked
  claim (true, u) of (r, 0), the claim cell true :: L read by the readout, the record fact on, and
  the source field o with segI(bottom of j + 1) b = segI(bottom of u) b + o, the window cell is cell
  o + e of the decoded readout slot lstC: the hypothesis hsrc for register r with no covering or node
  bits condition (hsrc_ent).

  nthC_nN, nthC_pad, hsrc_ent.
    * nthC_pad, hsrc_ent.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1566
import found.Pnp1346

namespace Found.Pnp1567

open Found.Pnp20 (Cfg)
open Found.Pnp707 (segI)
open Found.Pnp740 (nthP)
open Found.Pnp731 (nthC)
open Found.Pnp741 (nthA)
open Found.Pnp743 (Val v0 rdC nthLL gLL)
open Found.Pnp774 (binV)
open Found.Pnp1286 (LCk)
open Found.Pnp1287 (tp)
open Found.Pnp1289 (rdL)
open Found.Pnp1294 (rA)
open Found.Pnp1338 (decC)
open Found.Pnp1346 (nN appO)
open Found.Pnp1350 (ownO)
open Found.Pnp1359 (lstC)

theorem nthC_nN : forall (k i : Nat), nthC (nN k) i = none
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | k + 1, i + 1 => nthC_nN k i

/-- Padding with none cells does not change a cell read. -/
theorem nthC_pad : forall (l : List (Option Bool)) (k i : Nat), nthC (appO l (nN k)) i = nthC l i
  | [], k, i => nthC_nN k i
  | _ :: _, _, 0 => rfl
  | _ :: l, k, i + 1 => nthC_pad l k i

/-- The source hypothesis for one register from the record condition. -/
theorem hsrc_ent (c : Cfg) (b : Nat) (hb : 1 <= b) (H : Nat -> List (Prod Nat Nat)) (vals : List Val)
    (xs : List (List Bool)) (kx W nk : Nat) (psC ps jv L : List Bool) (f : Nat -> List (Option Bool))
    (pc j r u o e k' : Nat) (hrn : r < nk) (he : e < b)
    (hck : forall w', LCk (tp b H r 0 (j + 1)) (j + 1) true u w')
    (hval : nthA v0 vals (r + r + 0 + 1) = (pc, gLL f nk))
    (hcell : rdL xs kx (binV (rA psC jv)) W [] = true :: L)
    (hon : decC (ownO xs kx W ps L) = appO (f r) (nN k'))
    (hoff : segI b (nthP (H (j + 1)) r).1 * b = segI b (nthP (H u) r).1 * b + o) :
    rdC c b H vals (j + 1) r (segI b (nthP (H (j + 1)) r).1 * b + e) =
      nthC (decC (lstC xs kx W psC ps jv)) (o + e) := by
  have hE := Found.Pnp1566.segE_low b hb (nthP (H (j + 1)) r).1 e he
  rw [Found.Pnp1563.rdC_clm c b H vals (j + 1) r _ true u (by rw [hE]; exact hck)]
  show nthC (nthLL (nthA v0 vals (r + r + Found.Pnp1563.segE b (segI b (nthP (H (j + 1)) r).1 * b + e)
    (nthP (H (j + 1)) r).1 + 1)).2 r) _ = _
  rw [hE, hval]
  show nthC (nthLL (gLL f nk) r) _ = _
  rw [Found.Pnp743.nthLL_gLL f nk r hrn]
  show _ = nthC (decC (rdL xs kx (binV (rA ps (Found.Pnp1357.fldC (Found.Pnp1357.fixC
    (rdL xs kx (binV (rA psC jv)) W []))))) W [])) (o + e)
  rw [hcell]
  show _ = nthC (decC (ownO xs kx W ps L)) (o + e)
  rw [hon, nthC_pad, hoff, Nat.add_assoc, Found.Pnp1494.add_sub_l]

end Found.Pnp1567

#print axioms Found.Pnp1567.nthC_nN
#print axioms Found.Pnp1567.nthC_pad
#print axioms Found.Pnp1567.hsrc_ent
