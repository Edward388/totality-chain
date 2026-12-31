/-
  T330 piece 3395. found/Pnp3395 -- H67 route (i), near-linear decider, step (c4g-8): the scan step in the round program.
  Under NPinP (a theorem hypothesis, never an axiom) the scan step stepH of Pnp3385 is a register program F with a step
  polynomial e (rm_of_cf of Pnp3352 on cf_stepH). Taking the clock m = pe e (LS + 1) with the state bound LS of Pnp3389,
  the GoodF hypothesis holds (good_stepH), so the round program roundP of Pnp3392 for F, started with the scan state
  stS (M + 1) [] y0 C it in S and the table bits bs in Tb, runs within (bodyB LS m LS (maxR F + 17) + 2) |bs| + 1 steps and
  leaves in S the scan state whose best point is the round's choice (fold_scan of Pnp3386, round_scanN of Pnp3387)
  (round_stepH).
    * round_stepH.
  CIC dependence: none.
-/
import found.Pnp3389
import found.Pnp3392
import found.Pnp3387
namespace Found.Pnp3395
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp21 (Runs)
open Found.Pnp614 (cList)
open Found.Owf127 (maxR)
open Found.Pnp3035 (NPinP)
open Found.Pnp3366 (bodyB)
open Found.Pnp3368 (scanP pickA)
open Found.Pnp3379 (cSP itemM)
open Found.Pnp3384 (nxR)
open Found.Pnp3385 (stS stepH StIn)
open Found.Pnp3386 (candN)
open Found.Pnp3389 (LS)
open Found.Pnp3392 (roundP exR)
open Found.Pnp3112 (seedL)

/-- **one round of the scan as one register program.** -/
theorem round_stepH (hp : NPinP) : Exists fun F : List Ins => Exists fun e : PE =>
    forall (n L l hh M k : Nat) (g : Nat -> List (List Bool)) (P : List (Prod (List Bool) Bool)) (y0 : List Bool)
      (_ : y0.length = k) (bs : List Bool) (s S T C Tc U Tb : Nat)
      (_ : S < s) (_ : T < s) (_ : C < s) (_ : Tc < s) (_ : U < s) (_ : Tb < s)
      (_ : Nat.beq S T = false) (_ : Nat.beq S C = false) (_ : Nat.beq S Tc = false) (_ : Nat.beq S U = false)
      (_ : Nat.beq T C = false) (_ : Nat.beq T Tc = false) (_ : Nat.beq T U = false)
      (_ : Nat.beq C Tc = false) (_ : Nat.beq C U = false) (_ : Nat.beq Tc U = false)
      (_ : Nat.beq Tb S = false) (_ : Nat.beq Tb T = false) (_ : Nat.beq Tb C = false)
      (_ : Nat.beq Tb Tc = false) (_ : Nat.beq Tb U = false) (x : Nat -> List Bool)
      (_ : x S = stS (M + 1) [] y0 (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)))
      (_ : x Tb = bs) (_ : x T = []) (_ : x C = []) (_ : x Tc = []) (_ : x U = [])
      (_ : forall d, x (d + s) = []),
    Exists fun N => Exists fun y =>
      N <= (bodyB (LS (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) M k)
          (pe e (LS (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) M k + 1))
          (LS (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) M k) (maxR F + 17) + 2) * bs.length + 1 /\
      Runs (roundP s S T C Tc U Tb (pe e (LS (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) M k + 1)) F)
        N 0 x (exR s (pe e (LS (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) M k + 1)) F) y /\
      y S = stS (scanP (pickA (fun p : Prod Nat (List Bool) => p.1)) (candN n L l M hh g P) nxR ((M + 1, []), y0) bs).1.1
        (scanP (pickA (fun p : Prod Nat (List Bool) => p.1)) (candN n L l M hh g P) nxR ((M + 1, []), y0) bs).1.2
        (scanP (pickA (fun p : Prod Nat (List Bool) => p.1)) (candN n L l M hh g P) nxR ((M + 1, []), y0) bs).2
        (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) := by
  have ⟨F, e, hF⟩ := Found.Pnp3352.rm_of_cf StIn stepH (Found.Pnp3385.cf_stepH hp)
  refine ⟨F, e, ?_⟩
  intro n L l hh M k g P y0 hy0 bs s S T C Tc U Tb hSs hTs hCs hTcs hUs hTbs hST hSC hSTc hSU hTC hTTc hTU hCTc hCU hTcU
    bTbS bTbT bTbC bTbTc bTbU x xS xTb xT xC xTc xU xs
  have hG := Found.Pnp3389.good_stepH n L l hh M k g P e
    (pe e (LS (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) M k + 1)) (Nat.le_refl _) y0 hy0 bs
  have ⟨N, y, h1, h2, h3, _⟩ := Found.Pnp3392.round_prog StIn F e stepH hF s S T C Tc U Tb
    (pe e (LS (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) M k + 1))
    (LS (cSP n L l hh P) (cList (fun x => x) (seedL (itemM L l g) M)) M k)
    hSs hTs hCs hTcs hUs hTbs hST hSC hSTc hSU hTC hTTc hTU hCTc hCU hTcU bTbS bTbT bTbC bTbTc bTbU
    _ bs hG x xS xTb xT xC xTc xU xs
  exact ⟨N, y, h1, h2, h3.trans (Found.Pnp3386.fold_scan n L l hh M g P bs (M + 1) [] y0)⟩

end Found.Pnp3395

#print axioms Found.Pnp3395.round_stepH
