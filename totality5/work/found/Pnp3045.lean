/-
  T330 piece 3045. found/Pnp3045 -- H67 route (i), MagU piece MU2c4: value bounds (VB) for one round roundT.
  roundT y0 cands = aminT y0 (candT cands). The counted candidates mapC u all satisfy Bd W M when every answer list of u
  has length at most M (a count is at most the list length, cntL_le) and the code of mapC u is at most W (an entry's
  code is at most the code of the list it heads) (allB_mapC). With vb_cand (Pnp3041) and vb_aminT (Pnp3043) the round
  term satisfies VB W (vb_roundT).
    * LenOk, len_ok_tail, allB_mapC, vb_roundT.
  CIC dependence: none.
-/
import found.Pnp3043
import found.Pnp3033
namespace Found.Pnp3045
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2965 (cV)
open Found.Pnp3001 (VB)
open Found.Pnp3028 (CT)
open Found.Pnp3030 (cntL mapC)
open Found.Pnp3039 (cntL_le)
open Found.Pnp3041 (CQ cons_l cons_r vb_cand)
open Found.Pnp3043 (Bd AllB vb_aminT)
open Found.Pnp3033 (roundT)

variable {G : List Ty} {T : Ty} (W M : Nat)

/-- every answer list has length at most M. -/
def LenOk : List (List Bool × Ty.D T) -> Prop
  | [] => True
  | p :: l => p.1.length <= M /\ LenOk l

theorem len_ok_tail (p : List Bool × Ty.D T) (l : List (List Bool × Ty.D T)) (h : LenOk M (p :: l)) : LenOk M l := h.2

/-- **the counted candidates are bounded.** -/
theorem allB_mapC : forall u : List (List Bool × Ty.D T), LenOk M u ->
    (cV (vc (.list (CT T)) (mapC u))).length <= W -> AllB W M (mapC u)
  | [], _, _ => True.intro
  | (a, _) :: u, hl, hc =>
    ⟨⟨Nat.le_trans (cons_l _ _) hc, Nat.le_trans (cntL_le a) hl.1⟩,
      allB_mapC u hl.2 (Nat.le_trans (cons_r _ _) hc)⟩

/-- **one round satisfies the value bound.** -/
theorem vb_roundT (y0 : Tm G (CT T)) (cands : Tm G (.list (.prod (.list .bool) T))) (r : Env G)
    (hy : VB W y0 r) (hy0 : Bd W M (den y0 r)) (hc : VB W cands r) (hq : CQ W (den cands r))
    (hlen : LenOk M (den cands r)) (h8 : 8 <= W) (hM : 6 * M + 2 <= W) :
    VB W (roundT y0 cands) r :=
  vb_aminT W M y0 (Found.Pnp3030.candT cands) r hy (vb_cand W cands r hc hq h8) hy0
    (Eq.subst (motive := fun L : List (Nat × Ty.D T) => AllB W M L) (Found.Pnp3030.den_candT cands r).symm
      (allB_mapC W M (den cands r) hlen hq.2.1)) h8 hM

end Found.Pnp3045

#print axioms Found.Pnp3045.len_ok_tail
#print axioms Found.Pnp3045.allB_mapC
#print axioms Found.Pnp3045.vb_roundT
