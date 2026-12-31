/-
  T330 piece 3416. found/Pnp3416 -- chain 3, step 18t-11h-20x(b4c-3): the value bound of the piece slots of one MOD gate.
  The piece list piecesRT R h psL Wt ks maps the piece slot of Pnp3414 over the certificate entries ks. If the
  bounds of vb_pieceT hold at every entry of ks, ks has value bound W and the code of the whole piece list (and of
  the empty list) is at most W, every value met is at most W (vb_piecesRT): the code of each slot is at most the code
  of the list.
    * vb_piecesRT.
  CIC dependence: none.
-/
import found.Pnp3414
namespace Found.Pnp3416
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3334 (wrTy srTy pieceT piecesRT)
open LibAccPrimeList (idxOf)
open LibAccFqRounds (mapL)

variable {G : List Ty}

/-- **the value bound of the piece slots of one MOD gate.** -/
theorem vb_piecesRT (W M : Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W) (R h : Tm G .nat) (psL : Tm G (.list .nat))
    (Wt : Tm G (.list wrTy)) (ks : Tm G (.list (.prod .nat .nat))) (r : Env G)
    (hR : VB W R r) (hh : VB W h r) (hps : VB W psL r) (hWt : VB W Wt r) (hks : VB W ks r)
    (bR : Nat.le (Nat.succ (den R r)) M) (bh : Nat.le (den h r) M)
    (bm : Nat.le (Nat.mul (Nat.succ (den R r)) (Nat.sub (den h r) 1)) M)
    (bke : forall ke : Ty.D (.prod .nat .nat), List.Mem ke (den ks r) ->
      Nat.le (Nat.add (Nat.mul (Nat.succ (den R r)) (Nat.sub (den h r) 1)) (Nat.succ (idxOf ke.1 (den psL r)))) M /\
        Nat.le (Nat.succ ke.1) M /\ Nat.le ke.2 M)
    (bps : forall y : Nat, List.Mem y (den psL r) -> Nat.le y M) (bl : Nat.le (Nat.succ (den psL r).length) M)
    (hn : (cV (vc (.list srTy) ([] : Ty.D (.list srTy)))).length <= W)
    (hc : (cV (vc (.list srTy) (mapL (fun x => den (pieceT R h psL Wt) (Env.cons x r)) (den ks r)))).length <= W) :
    VB W (piecesRT R h psL Wt ks) r :=
  Found.Pnp3154.vb_mapGT W (pieceT R h psL Wt) r ks hks hn
    (fun ke hke => Found.Pnp3414.vb_pieceT W M h8 h3 R h psL Wt r ke hR hh hps hWt bR bh bm (bke ke hke).1 (bke ke hke).2.1
      (bke ke hke).2.2 bps bl
      (Nat.le_trans (Found.Pnp3404.memc (t := srTy) _ _
        (Found.Pnp3407.mem_mapF (fun x => den (pieceT R h psL Wt) (Env.cons x r)) ke (den ks r) hke)) hc)) hc

end Found.Pnp3416

#print axioms Found.Pnp3416.vb_piecesRT
