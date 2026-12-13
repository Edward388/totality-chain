/-
  T330 piece 1328. found/Pnp1328 -- the loaded register is the window register (route (a)-2, step
  (viii), PNP_MAP note 91 progress 45, part (c5): lreg_run (Pnp1326) leaves on register r the two
  decodes of the stored lists l0, l1 with the binary fields k0, n1, k1, n2. When the fields and lists
  are the ones of the skeleton and the predecessor values (binV k0 = lo - srcK 0, binV k1 =
  (s + 1) b - srcK 1, l0 = srcL 0, l1 = srcL 1, binV n1 + binV n2 the window length with the segment
  split of Pnp1322), this is register r of winCfg (load_win). The checker reads lo and the length
  from the skeleton and checks the fields against them; the lists come through pointers).

  load_win.
    * load_win.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1327
import found.Pnp746

namespace Found.Pnp1328

open Found.Pnp20 (Cfg)
open Found.Pnp774 (binV)
open Found.Pnp707 (segI)
open Found.Pnp740 (nthP)
open Found.Pnp743 (Val rdC)
open Found.Pnp746 (winCfg)
open Found.Pnp1294 (rA)
open Found.Pnp1318 (dropC decL)
open Found.Pnp1320 (srcL srcK)

/-- The two decodes with the true fields are register r of the window configuration. -/
theorem load_win (c : Cfg) (b : Nat) (hb : 1 <= b) (H : Nat -> List (Prod Nat Nat)) (vals : List Val) (w r : Nat)
    (hc : c.regs r = []) (k0 n1 k1 n2 : List Bool) (l0 l1 : List (Option Bool))
    (hk0 : binV k0 = (nthP (H w) r).1 - srcK b H w r 0)
    (hk1 : binV k1 = (segI b (nthP (H w) r).1 + 1) * b - srcK b H w r 1)
    (hl0 : l0 = srcL b H vals w r 0) (hl1 : l1 = srcL b H vals w r 1)
    (hn : binV n1 + binV n2 = (nthP (H w) r).2)
    (h1 : (nthP (H w) r).1 + binV n1 <= (segI b (nthP (H w) r).1 + 1) * b)
    (h2 : 0 < binV n2 -> (nthP (H w) r).1 + binV n1 = (segI b (nthP (H w) r).1 + 1) * b) (h3 : binV n2 <= b) :
    rA (decL (binV n2) (dropC (binV k1) l1)) (rA (decL (binV n1) (dropC (binV k0) l0)) []) =
      (winCfg c b H vals w).regs r := by
  show _ = Found.Pnp738.mkL (fun e => rdC c b H vals w r ((nthP (H w) r).1 + e)) (nthP (H w) r).2
  rw [<- hn, Found.Pnp1322.win_reg c b hb H vals w r hc (binV n1) (binV n2) h1 h2 h3, hk0, hk1, hl0, hl1]

end Found.Pnp1328

#print axioms Found.Pnp1328.load_win
