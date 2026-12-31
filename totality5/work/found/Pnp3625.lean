/-
  T330 piece 3625. found/Pnp3625 -- H67 route (i), step 8f-8e (path P6, wrapping): the yes instances give the decider's
  good vote circuit.
  A table srcF k f whose length is 2^(lg of its length) has lg = k (lg_srcP). A yes instance yesG k of the form
  srcF (n+1) f has a circuit C with at most (n+1)^k gates and output o whose table is srcF (n+1) f; the pair (C, o) is a
  good vote circuit of size (n+1)^k (GoodR) and its vote at every point y of length n + 1 is f y (yes_good), which is
  the yes hypothesis of the seedless decider (Sn3575.dec_linYes) with s0 = (n+1)^k.
    * lg_srcP, yes_good.
  CIC dependence: none.
-/
import found.Pnp3621
import found.Pnp2694
namespace Found.Pnp3625
set_option autoImplicit false
open Found.Pnp8 (allBits)
open Found.Pnp679 (rdW)
open Found.Pnp2512 (NG runN WFC tabN)
open Found.Pnp2600 (votes)
open Found.Pnp2603 (GoodR)
open Found.Pnp2514 (yesG)
open Found.Pnp3455 (srcF)

theorem lg_srcP (k : Nat) (f : List Bool -> Bool) (h : (srcF k f).length = 2 ^ Found.Pnp2507.lg (srcF k f).length) :
    Found.Pnp2507.lg (srcF k f).length = k := by
  have e := Found.Pnp3463.lg_tab (srcF k f) h
  rw [← e, Found.Pnp3517.len_src]
  exact Found.Pnp3463.lg_pow k

/-- **a yes instance gives a good vote circuit agreeing with f everywhere.** -/
theorem yes_good (k n : Nat) (f : List Bool -> Bool) (hY : yesG k (srcF (n + 1) f)) :
    Exists fun V : Prod (List NG) Nat => GoodR (n + 1) ((n + 1) ^ k) V /\
      forall y : List Bool, y.length = n + 1 -> votes y V = f y := by
  have hl := lg_srcP (n + 1) f hY.1
  match hY.2 with
  | ⟨C, o, hs, hW, ho, ht⟩ =>
    rw [hl] at hs hW ho ht
    refine ⟨(C, o), ⟨hW, ho, hs⟩, fun y hy => ?_⟩
    rw [Found.Pnp2851.yes_votes (n + 1) C o y hy, ht]
    show rdW ((allBits (n + 1)).map f) (Found.Pnp2694.idx y) = f y
    rw [← Found.Pnp2951.bits_eq, ← Found.Pnp3621.mapL_map]
    exact Found.Pnp2694.rdW_tab (n + 1) f y hy

end Found.Pnp3625

#print axioms Found.Pnp3625.lg_srcP
#print axioms Found.Pnp3625.yes_good
