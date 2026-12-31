/-
  T330 piece 3249. found/Pnp3249 -- chain 3, step C3-7 s4 (TLA9f-18s-8): value bounds for the front term frontG tm
  (Pnp3240). If the seed search, every input variable and the ng term are bounded at width W and the table term tm is
  bounded on the seed-table environment envF q r, then every value of frontG tm is bounded (vb_frontG): each let-level
  computes the same final value den tm (envF q r) (res_frontG), and the table term is reached by renaming (vb_ren).
    * res_frontG, vb_frontG.
  CIC dependence: none.
-/
import found.Pnp3240
import found.Pnp3248
namespace Found.Pnp3249
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2987 (ren den_ren)
open Found.Pnp3001 (VB vb_res)
open Found.Pnp3011 (vb_ren)
open Found.Pnp3070 (SFd)
open Found.Pnp3126 (den_ngT)
open Found.Pnp3128 (vecsT)
open Found.Pnp3130 (seedI)
open Found.Pnp3225 (GE)
open Found.Pnp3240 (wkV envA get_wkA GI hvF env7 envF G8 env8 ngE frontG)

theorem res_frontG {X : Ty} (tm : Tm GE X) (q : Nat) (r : Env GI) (hp : r.get (.s .z) = q + 1) :
    den (ren tm (fun v => wkV (SFd :: GI) v))
      (envA (Env.cons (t := SFd) (hvF r) r) (Env.cons (t := .list .nat) (den ngE (env8 r)) (env7 r))) = den tm (envF q r) :=
  (den_ren tm (fun v => wkV (SFd :: GI) v) (Env.cons (t := .list .nat) (den ngE (env8 r)) (env7 r)) _
    (fun _ v => get_wkA (Env.cons (t := SFd) (hvF r) r) v (Env.cons (t := .list .nat) (den ngE (env8 r)) (env7 r)))).trans
    (congrArg (fun x => den tm (Env.cons (t := .list .nat) x (env7 r))) (den_ngT _ _ (env8 r) q hp))

/-- **the front term has bounded values.** -/
theorem vb_frontG {X : Ty} (W : Nat) (tm : Tm GE X) (q : Nat) (r : Env GI) (hp : r.get (.s .z) = q + 1)
    (vS : VB W (seedI (G := GI) (.var .z) (.var (.s .z)) (vecsT (.var .z) (.var (.s (.s .z)))) .nil) r)
    (hvar : forall (t : Ty) (v : Var GI t), (cV (vc t (r.get v))).length <= W)
    (vng : VB W ngE (env8 r)) (vtm : VB W tm (envF q r)) :
    VB W (frontG tm) r := by
  have hres : (cV (vc X (den (ren tm (fun v => wkV (SFd :: GI) v))
      (envA (Env.cons (t := SFd) (hvF r) r) (Env.cons (t := .list .nat) (den ngE (env8 r)) (env7 r)))))).length <= W :=
    Eq.mpr (congrArg (fun x => (cV (vc X x)).length <= W) (res_frontG tm q r hp)) (vb_res W tm (envF q r) vtm)
  have vtm' : VB W (ren tm (fun v => wkV (SFd :: GI) v))
      (envA (Env.cons (t := SFd) (hvF r) r) (Env.cons (t := .list .nat) (den ngE (env8 r)) (env7 r))) := by
    refine vb_ren W tm _ (Env.cons (t := .list .nat) (den ngE (env8 r)) (env7 r)) _
      (fun _ v => get_wkA (Env.cons (t := SFd) (hvF r) r) v (Env.cons (t := .list .nat) (den ngE (env8 r)) (env7 r))) ?_
    exact Eq.mpr (congrArg (fun x => VB W tm (Env.cons (t := .list .nat) x (env7 r))) (den_ngT _ _ (env8 r) q hp)) vtm
  exact ⟨hres, vS, hres, hvar .nat (.s (.s (.s (.s (.s .z))))), hres, hvar .nat (.s (.s (.s (.s .z)))),
    hres, hvar .nat (.s (.s (.s .z))), hres, hvar .nat (.s (.s .z)), hres, hvar .nat (.s (.s .z)),
    hres, hvar .nat (.s .z), hres, hvar (.list .nat) .z, hres, vng, vtm'⟩

end Found.Pnp3249

#print axioms Found.Pnp3249.res_frontG
#print axioms Found.Pnp3249.vb_frontG
