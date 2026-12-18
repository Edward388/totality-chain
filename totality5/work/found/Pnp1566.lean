/-
  T330 piece 1566. found/Pnp1566 -- the source hypothesis hsrc for one register (route (a)-2,
  PNP_MAP note 91 progress 201, step (c3-b) close): a cell i = segI(bottom) b + e with e < b lies in
  the bottom segment, so its direction is e = 0 (segE_low). With the claim of (r, 0) of block j + 1
  checked and naming a covered node u (rdC_own, Pnp1565), the node field of the fixed claim read by
  the readout being bitsW W u (so lstC is the own slot of u, ownO), and the source field o with
  segI(bottom of j + 1) b = segI(bottom of u) b + o, the window cell is the cell o + e of the decoded
  claimed slot: the hypothesis hsrc of item_hW (Pnp1480) and out_F2S for register r (hsrc_one).

  segE_low, hsrc_one.
    * segE_low, hsrc_one.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1565
import found.Pnp1494
import found.Pnp1359

namespace Found.Pnp1566

open Found.Pnp20 (Cfg)
open Found.Pnp690 (look)
open Found.Pnp707 (segI)
open Found.Pnp740 (nthP)
open Found.Pnp731 (nthC)
open Found.Pnp743 (rdC)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp774 (binV)
open Found.Pnp1279 (vw lk)
open Found.Pnp1286 (LCk clm)
open Found.Pnp1287 (tp prP)
open Found.Pnp1289 (rdL)
open Found.Pnp1338 (decC)
open Found.Pnp1350 (ownO)
open Found.Pnp1294 (rA)
open Found.Pnp1357 (fixC fldC)
open Found.Pnp1359 (lstC)
open Found.Pnp1385 (bitsW)
open Found.Pnp1479 (tv)
open Found.Pnp1563 (segE)

/-- A cell in the bottom segment has direction 0. -/
theorem segE_low (b : Nat) (hb : 1 <= b) (bot e : Nat) (he : e < b) :
    segE b (segI b bot * b + e) bot = 0 := by
  have s : segI b (segI b bot * b + e) = segI b bot :=
    Found.Pnp713.segI_eq b hb _ _ (Nat.le_add_right _ e) (Nat.add_lt_add_left he _)
  show (match Nat.beq (segI b (segI b bot * b + e)) (segI b bot) with | true => 0 | false => 1) = 0
  rw [s, Found.Pnp20.beq_refl' (segI b bot)]

/-- The source hypothesis for one register from a checked claim. -/
theorem hsrc_one (c : Cfg) (b : Nat) (hb : 1 <= b) (H : Nat -> List (Prod Nat Nat)) (xs : List (List Bool))
    (kx W nk : Nat) (Ps : Nat -> List Bool) (psO : List Bool) (jv : List Bool) (pcT : Nat -> Nat)
    (skT : Nat -> List (Prod Nat Nat)) (d : V2) (J : Nat -> Bool)
    (w : List (Prod Nat V2)) (hw : forall e, e ∈ w -> e.2 = tv xs kx W nk Ps pcT skT e.1)
    (k : Nat) (C : Nat -> Nat -> Nat -> Prod Bool Nat) (j r u o e : Nat) (hr : r < k) (hrn : r < nk) (he : e < b)
    (hck : forall w', LCk (tp b H r 0 (j + 1)) (j + 1) (C (j + 1) r 0).1 (C (j + 1) r 0).2 w')
    (hcl : clm (C (j + 1) r 0).1 (C (j + 1) r 0).2 = some u)
    (hcov : J u = true \/ Exists fun a => lk w u = some a)
    (hnode : fldC (fixC (rdL xs kx (binV (rA psO jv)) W [])) = bitsW W u)
    (hoff : segI b (nthP (H (j + 1)) r).1 * b = segI b (nthP (H u) r).1 * b + o) :
    rdC c b H (mapFst (look (vw d J (tv xs kx W nk Ps pcT skT) w) (prP k C (j + 1)))) (j + 1) r
        (segI b (nthP (H (j + 1)) r).1 * b + e) =
      nthC (decC (lstC xs kx W psO (Ps r) jv)) (o + e) := by
  have hE := segE_low b hb (nthP (H (j + 1)) r).1 e he
  have t := Found.Pnp1565.rdC_own c b H xs kx W nk Ps pcT skT d J w hw k C j r
    (segI b (nthP (H (j + 1)) r).1 * b + e) u hr hrn (by rw [hE]; exact hck) (by rw [hE]; exact hcl) hcov
  rw [t]
  show _ = nthC (decC (ownO xs kx W (Ps r) (fldC (fixC (rdL xs kx (binV (rA psO jv)) W []))))) (o + e)
  rw [hnode, hoff, Nat.add_assoc, Found.Pnp1494.add_sub_l]

end Found.Pnp1566

#print axioms Found.Pnp1566.segE_low
#print axioms Found.Pnp1566.hsrc_one
