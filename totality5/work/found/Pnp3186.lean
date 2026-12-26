/-
  T330 piece 3186. found/Pnp3186 -- chain 3, step C3-7 s4 (TLA9f-17a, route R2): the value bound of the seed-field sum.
  addLT a b p = mapMT (addRT a b) p. With den p = q + 1, the entries of a and b at most q and their lengths at most N,
  the ragged sum addRT a b has entries at most M (q + q <= M) and length at most N (Pnp3179), so the reduction mapMT
  satisfies the value bound (vb_mapMT, Pnp3161) and so does addLT (vb_addLT).
    * vb_addLT.
  CIC dependence: none.
-/
import found.Pnp3183
import found.Pnp3138
namespace Found.Pnp3186
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp3001 (VB)
open Found.Pnp3005 (allB cL)
open Found.Pnp3134 (addRT den_addRT)
open Found.Pnp3138 (addLT)
open Found.Pnp3159 (le3)
open Found.Pnp3161 (vb_mapMT)
open Found.Pnp3179 (cPP vb_addRT allB_addRS len_addRS)

section
variable {G : List Ty}

/-- **the value bound of the seed-field sum.** -/
theorem vb_addLT (q M N W : Nat) (h8 : 8 <= W) (h3 : 3 * (6 * M + 2) + 2 <= W)
    (hW : cL M N + cL M N + 2 + (6 * M + 2) <= W) (hPP : cPP M N <= W) (hq2 : q + q <= M) (hq1 : Nat.lt (q + 1) M)
    (a b : Tm G (.list .nat)) (p : Tm G .nat) (r : Env G) (ha : VB W a r) (hb : VB W b r) (hpv : VB W p r)
    (hp : den p r = q + 1) (haB : allB q (den a r)) (haN : (den a r).length <= N)
    (hbB : allB q (den b r)) (hbN : (den b r).length <= N) :
    VB W (addLT a b p) r := by
  have hM : 6 * M + 2 <= W := le3 (6 * M + 2) W h3
  have vR := vb_addRT q M N W hM hPP hq2 a b r ha hb haB haN hbB hbN
  have e := den_addRT a b r
  have hRB : allB M (den (addRT a b) r) := Eq.mpr (congrArg (allB M) e) (allB_addRS q M hq2 _ _ haB hbB)
  have hRN : (den (addRT a b) r).length <= N := Eq.mpr (congrArg (fun l : List Nat => l.length <= N) e) (len_addRS N _ _ haN hbN)
  have hP0 : Nat.lt 0 (den p r) := Eq.mpr (congrArg (Nat.lt 0) hp) (Nat.zero_lt_succ q)
  have hP1 : Nat.lt (den p r) M := Eq.mpr (congrArg (fun x => Nat.lt x M) hp) hq1
  exact vb_mapMT M N W h8 h3 hW (addRT a b) p r vR hpv hP0 hP1 hRB hRN

end

end Found.Pnp3186

#print axioms Found.Pnp3186.vb_addLT
