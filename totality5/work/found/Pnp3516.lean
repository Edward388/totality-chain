/-
  T330 piece 3516. found/Pnp3516 -- chain 3, step c5d-13j: the msOf loop bound with conditions on plain recursions.
  NumX L B D N bundles the numeric conditions of one msOf step (Pnp3511) in terms of the head layer of L and the
  bound list B, D and N. With the state fields in closed form (msSt_fields, Pnp3514) the loop bound vb_msOfT
  (Pnp3512) needs, at step j, only NumX (tlN j Gl) and the fields of dnS j, plus code bounds on the states (vb_msOfN).
    * hdL, NumX, vb_stepN, vb_msOfN.
  CIC dependence: none.
-/
import found.Pnp3514
namespace Found.Pnp3516
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3306 (glTy)
open Found.Pnp3308 (msTy stepMT dGL msOfT)
open Found.Pnp3512 (msSt)
open Found.Pnp3514 (tlN dnS msSt_fields)

/-- the head layer (default when empty). -/
def hdL (L : List (Ty.D glTy)) : Ty.D glTy :=
  lcase ((([] : List (Ty.D Found.Pnp3304.lgTy)), ((0 : Nat), ((0 : Nat), (0 : Nat)))) : Ty.D glTy) (fun x _ => x) L

/-- the numeric conditions of one msOf step. -/
def NumX (M : Nat) (L : List (Ty.D glTy)) (B : List (Nat × Nat)) (D N : Nat) : Prop :=
  Nat.le (Nat.mul 2 N) M /\
  (Nat.mul 2 N + Nat.mul 2 N + 2) + (Nat.mul 2 N + Nat.mul 2 N + 2) <= M /\
  (LibAccAmpDepth.depth (Nat.mul 2 N) + LibAccAmpDepth.depth (Nat.mul 2 N) + 2) +
    (LibAccAmpDepth.depth (Nat.mul 2 N) + LibAccAmpDepth.depth (Nat.mul 2 N) + 2) <= M /\
  (forall j, Nat.le j (LibAccDepth2.depth2 N) -> Nat.le (Nat.pow 3 j) M) /\
  Nat.le (LibAccDepthBd.hdB B).1 M /\
  Nat.le (Nat.mul (Nat.pow 3 (LibAccDepth2.depth2 N)) (LibAccDepthBd.hdB B).1) M /\
  Nat.le D M /\
  Nat.le (Nat.mul D (Nat.mul (Nat.pow 3 (LibAccDepth2.depth2 N)) (LibAccDepthBd.hdB B).1)) M /\
  Nat.le (LibAccDepthBd.hdB B).2 M /\
  (forall i, Nat.le i (LibAccDepth2.depth2 N) -> Nat.le (LibAccFoldI.aN i (LibAccDepthBd.hdB B).2) M) /\
  (forall j, Nat.le j D -> Nat.le (Nat.pow (LibAccFoldI.aN (LibAccDepth2.depth2 N) (LibAccDepthBd.hdB B).2) j) M) /\
  Nat.le N M /\
  Nat.le (Nat.mul N (Nat.pow (LibAccFoldI.aN (LibAccDepth2.depth2 N) (LibAccDepthBd.hdB B).2) D)) M /\
  Nat.le (Nat.succ (hdL L).2.1) M /\
  (forall j, Nat.le j (LibAccDepth2.depth2 N) -> Nat.le (LibAccEvalI.sqNat (Nat.succ (hdL L).2.1) j) M)

variable {G : List Ty}

theorem vb_stepN (M V : Nat) (h3 : 3 * (6 * M + 2) + 2 <= V) (h8 : 8 <= V) (hS : Found.Pnp3486.stc M <= V)
    (h3M : 3 <= M) (s : Ty.D msTy) (i : Nat) (r : Env G)
    (hs : (cV (vc msTy s)).length <= V)
    (hres : (cV (vc msTy (den (stepMT (G := G)) (Env.cons (t := msTy) s (Env.cons (t := .nat) i r))))).length <= V)
    (hdg : (cV (vc glTy (hdL []))).length <= V)
    (hn : NumX M s.1 s.2.1 s.2.2.1 s.2.2.2.1) :
    VB V (stepMT (G := G)) (Env.cons (t := msTy) s (Env.cons (t := .nat) i r)) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15⟩ := hn
  exact Found.Pnp3511.vb_stepMT M V h3 h8 hS h3M s i r hs hres hdg a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15

/-- **the msOf loop bound with conditions on the plain recursions.** -/
theorem vb_msOfN (M V : Nat) (h3 : 3 * (6 * M + 2) + 2 <= V) (h8 : 8 <= V) (hS : Found.Pnp3486.stc M <= V)
    (h3M : 3 <= M) (Gt : Tm G (.list glTy)) (Bt : Tm G (.list (.prod .nat .nat))) (Dt Nt : Tm G .nat)
    (r : Env G) (hG : VB V Gt r) (hB : VB V Bt r) (hD : VB V Dt r) (hN : VB V Nt r)
    (hlen : 6 * (den Gt r).length + 2 <= V)
    (hcode : forall j, Nat.le j (den Gt r).length -> (cV (vc msTy (msSt Gt Bt Dt Nt r j))).length <= V)
    (hdg : (cV (vc glTy (hdL []))).length <= V)
    (hnum : forall j, j < (den Gt r).length ->
      NumX M (tlN j (den Gt r)) (dnS (den Bt r) (den Dt r) (den Nt r) j).1
        (dnS (den Bt r) (den Dt r) (den Nt r) j).2.1 (dnS (den Bt r) (den Dt r) (den Nt r) j).2.2) :
    VB V (msOfT Gt Bt Dt Nt) r :=
  Found.Pnp3512.vb_msOfT V Gt Bt Dt Nt r hG hB hD hN hlen (hcode 0 (Nat.zero_le _))
    (hcode _ (Nat.le_refl _))
    (fun j hj => by
      obtain ⟨f1, f2, f3, f4⟩ := msSt_fields Gt Bt Dt Nt r j
      have hn := hnum j hj
      rw [<- f1, <- f2, <- f3, <- f4] at hn
      exact vb_stepN M V h3 h8 hS h3M _ j r (hcode j (Nat.le_of_lt hj)) (hcode (j + 1) hj) hdg hn)

end Found.Pnp3516

#print axioms Found.Pnp3516.vb_stepN
#print axioms Found.Pnp3516.vb_msOfN
