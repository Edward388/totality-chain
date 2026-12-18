/-
  T330 piece 1565. found/Pnp1565 -- the window cell from the claimed node's own slot (route (a)-2,
  PNP_MAP note 91 progress 200, step (c3-b) path (2')): when the predecessor values are the table
  values tv (Pnp1479) on the covered nodes (vw_tv), register r < nk of the value of node u is the
  decoded own slot of r at the node bits of u (tvF, nthLL_gLL). So with a checked claim (true, u) of
  (r, e), cell i of register r at the start of block j + 1 is cell i - segI(bottom of u) b of the
  decoded own slot ownO of r at bitsW W u (rdC_own, with rdC_look of Pnp1564). The readout side lstC
  reads the same slot at the node field of the fixed claim, so hsrc becomes a compare of that node
  field with bitsW W u and of the two cell offsets.

  rdC_own.
    * rdC_own.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1564
import found.Pnp1479

namespace Found.Pnp1565

open Found.Pnp20 (Cfg)
open Found.Pnp690 (look)
open Found.Pnp707 (segI)
open Found.Pnp740 (nthP)
open Found.Pnp731 (nthC)
open Found.Pnp743 (rdC)
open Found.Pnp752 (V2 mapFst)
open Found.Pnp1279 (vw lk)
open Found.Pnp1286 (LCk clm)
open Found.Pnp1287 (tp prP)
open Found.Pnp1338 (decC)
open Found.Pnp1350 (ownO)
open Found.Pnp1385 (bitsW)
open Found.Pnp1479 (tv)
open Found.Pnp1563 (segE)

/-- The window cell from the own slot of the claimed node. -/
theorem rdC_own (c : Cfg) (b : Nat) (H : Nat -> List (Prod Nat Nat)) (xs : List (List Bool)) (kx W nk : Nat)
    (Ps : Nat -> List Bool) (pcT : Nat -> Nat) (skT : Nat -> List (Prod Nat Nat)) (d : V2) (J : Nat -> Bool)
    (w : List (Prod Nat V2)) (hw : forall e, e ∈ w -> e.2 = tv xs kx W nk Ps pcT skT e.1)
    (k : Nat) (C : Nat -> Nat -> Nat -> Prod Bool Nat) (j r i u : Nat) (hr : r < k) (hrn : r < nk)
    (hck : forall w', LCk (tp b H r (segE b i (nthP (H (j + 1)) r).1) (j + 1)) (j + 1)
      (C (j + 1) r (segE b i (nthP (H (j + 1)) r).1)).1 (C (j + 1) r (segE b i (nthP (H (j + 1)) r).1)).2 w')
    (hcl : clm (C (j + 1) r (segE b i (nthP (H (j + 1)) r).1)).1 (C (j + 1) r (segE b i (nthP (H (j + 1)) r).1)).2 = some u)
    (hcov : J u = true \/ Exists fun a => lk w u = some a) :
    rdC c b H (mapFst (look (vw d J (tv xs kx W nk Ps pcT skT) w) (prP k C (j + 1)))) (j + 1) r i =
      nthC (decC (ownO xs kx W (Ps r) (bitsW W u))) (i - segI b (nthP (H u) r).1 * b) := by
  rw [Found.Pnp1564.rdC_look c b H _ k C j r i hr hck, hcl]
  show nthC (Found.Pnp743.nthLL (vw d J (tv xs kx W nk Ps pcT skT) w u).1.2 r) _ = _
  rw [Found.Pnp1479.vw_tv d J _ w hw u hcov]
  show nthC (Found.Pnp743.nthLL (Found.Pnp743.gLL (Found.Pnp1479.tvF xs kx W Ps u) nk) r) _ = _
  rw [Found.Pnp743.nthLL_gLL _ nk r hrn]
  rfl

end Found.Pnp1565

#print axioms Found.Pnp1565.rdC_own
