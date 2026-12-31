/-
  T330 piece 3512. found/Pnp3512 -- chain 3, step c5d-13h: value bound for the msOf loop msOfT.
  msOfT runs stepMT |Gt| times from (Gt, Bt, D, N, []) and keeps the moduli field. It stays below W when the inputs do,
  the start state and the final state code at most W, 6|Gt|+2 is at most W, and every step j below |Gt| is bounded
  (vb_stepMT of Pnp3511 at the j-th state) (vb_msOfT).
    * msSt, vb_msOfT.
  CIC dependence: none.
-/
import found.Pnp3511
namespace Found.Pnp3512
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2989 (lenT den_len)
open Found.Pnp3001 (VB vb_res)
open Found.Pnp3306 (glTy)
open Found.Pnp3308 (msTy stepMT msOfT)
open Found.Pnp3404 (cl cr)

variable {G : List Ty}

/-- the j-th state of the msOf loop. -/
def msSt (Gt : Tm G (.list glTy)) (Bt : Tm G (.list (.prod .nat .nat))) (Dt Nt : Tm G .nat) (r : Env G) (j : Nat) :
    Ty.D msTy :=
  nrec (den (G := G) (Tm.pair Gt (Tm.pair Bt (Tm.pair Dt (Tm.pair Nt (Tm.nil (t := .nat)))))) r)
    (fun i acc => den (stepMT (G := G)) (Env.cons (t := msTy) acc (Env.cons (t := .nat) i r))) j

/-- **the msOf loop.** -/
theorem vb_msOfT (V : Nat) (Gt : Tm G (.list glTy)) (Bt : Tm G (.list (.prod .nat .nat))) (Dt Nt : Tm G .nat)
    (r : Env G) (hG : VB V Gt r) (hB : VB V Bt r) (hD : VB V Dt r) (hN : VB V Nt r)
    (hlen : 6 * (den Gt r).length + 2 <= V)
    (h0 : (cV (vc msTy (msSt Gt Bt Dt Nt r 0))).length <= V)
    (hfin : (cV (vc msTy (msSt Gt Bt Dt Nt r (den Gt r).length))).length <= V)
    (hstep : forall j, j < (den Gt r).length ->
      VB V (stepMT (G := G)) (Env.cons (t := msTy) (msSt Gt Bt Dt Nt r j) (Env.cons (t := .nat) j r))) :
    VB V (msOfT Gt Bt Dt Nt) r := by
  have eL : den (lenT Gt) r = (den Gt r).length := den_len Gt r
  have hfin' : (cV (vc msTy (msSt Gt Bt Dt Nt r (den (lenT Gt) r)))).length <= V := by
    rw [eL]; exact hfin
  have c2 := Nat.le_trans (cr _) h0
  have c22 := Nat.le_trans (cr _) c2
  have c222 := Nat.le_trans (cr _) c22
  have c2222 := Nat.le_trans (cr _) c222
  have vInit : VB V (Tm.pair Gt (Tm.pair Bt (Tm.pair Dt (Tm.pair Nt (Tm.nil (t := .nat)))))) r :=
    ⟨h0, hG, ⟨c2, hB, ⟨c22, hD, ⟨c222, hN, c2222⟩⟩⟩⟩
  have vLoop : VB V (Tm.natrec (lenT Gt) (Tm.pair Gt (Tm.pair Bt (Tm.pair Dt (Tm.pair Nt (Tm.nil (t := .nat))))))
      (stepMT (G := G))) r :=
    ⟨hfin', Found.Pnp3003.vb_len V Gt r hG hlen, vInit,
      fun j hj => hstep j (Eq.mp (congrArg (fun y : Nat => Nat.lt j y) eL) hj)⟩
  have f1 := Nat.le_trans (cr _) hfin'
  have f2 := Nat.le_trans (cr _) f1
  have f3 := Nat.le_trans (cr _) f2
  have f4 := Nat.le_trans (cr _) f3
  exact ⟨f4, ⟨f3, ⟨f2, ⟨f1, vLoop⟩⟩⟩⟩

end Found.Pnp3512

#print axioms Found.Pnp3512.vb_msOfT
