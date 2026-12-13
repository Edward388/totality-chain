/-
  T330 piece 1322. found/Pnp1322 -- a window register from two decodes (route (a)-2, step (viii),
  PNP_MAP note 91 progress 44, part (c5): the window register r of winCfg (Pnp746) is
  mkL (fun e => rdC c b H vals w r (lo + e)) len with lo the window bottom. Split len = n1 + n2 so that
  the first n1 cells stay in the segment s of lo (lo + n1 <= (s + 1) b) and, when n2 > 0, the rest
  start the next segment (lo + n1 = (s + 1) b) with n2 <= b. Then the register is the result of two
  skip-and-decode runs (Pnp1318) on the source lists of Pnp1320: n1 cells after lo - srcK 0 cells of
  srcL 0, then n2 cells after (s + 1) b - srcK 1 cells of srcL 1 (win_reg). The checker reads lo and
  len from the skeleton and checks the split itself).

  e_seg, win_reg.
    * win_reg.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1321

namespace Found.Pnp1322

open Found.Pnp20 (Cfg)
open Found.Pnp707 (segI segI_spec)
open Found.Pnp740 (nthP)
open Found.Pnp743 (Val rdC)
open Found.Pnp738 (mkL)
open Found.Pnp1294 (rA)
open Found.Pnp1318 (dropC decL)
open Found.Pnp1320 (srcL srcK)

theorem e_seg (s b : Nat) : (s + 1) * b = s * b + b := Nat.succ_mul s b

/-- The window register is two skip-and-decode runs. -/
theorem win_reg (c : Cfg) (b : Nat) (hb : 1 <= b) (H : Nat -> List (Prod Nat Nat)) (vals : List Val) (w r : Nat)
    (hc : c.regs r = []) (n1 n2 : Nat)
    (h1 : (nthP (H w) r).1 + n1 <= (segI b (nthP (H w) r).1 + 1) * b)
    (h2 : 0 < n2 -> (nthP (H w) r).1 + n1 = (segI b (nthP (H w) r).1 + 1) * b) (h3 : n2 <= b) :
    mkL (fun e => rdC c b H vals w r ((nthP (H w) r).1 + e)) (n1 + n2) =
      rA (decL n2 (dropC ((segI b (nthP (H w) r).1 + 1) * b - srcK b H w r 1) (srcL b H vals w r 1)))
        (rA (decL n1 (dropC ((nthP (H w) r).1 - srcK b H w r 0) (srcL b H vals w r 0))) []) := by
  apply (Found.Pnp1319.dec2_mkL _ _ _ _ _ _ _ _ _).symm
  · intro e he
    apply Found.Pnp1321.cell0 c b hb H vals w r e hc
    apply Found.Pnp713.segI_eq b hb
    · exact Nat.le_trans (segI_spec b hb _).1 (Nat.le_add_right _ e)
    · rw [<- e_seg]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left he _) h1
  · intro e he
    have hn : 0 < n2 := Nat.lt_of_le_of_lt (Nat.zero_le e) he
    show rdC c b H vals w r ((nthP (H w) r).1 + (n1 + e)) = _
    rw [<- Nat.add_assoc, h2 hn]
    exact Found.Pnp1321.cell1 c b hb H vals w r e hc (Nat.lt_of_lt_of_le he h3)

end Found.Pnp1322

#print axioms Found.Pnp1322.e_seg
#print axioms Found.Pnp1322.win_reg
