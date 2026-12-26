/-
  T330 piece 3052. found/Pnp3052 -- H67 route (i), MagU piece MU3b: one round as a register program when the current
  point and the candidate list sit in the environment. With y0 = the first variable and cands = the second, the value
  bounds VB of cf_roundT are just code bounds (vb_y, vb_c). If the candidate list has at most pe QK |z| entries, every
  answer list has length at most pe QM |z| and every point code is at most pe QP |z|, and candW (pe QK) (pe QM) (pe QP)
  together with the code of the current point stay below pe QW |z|, then the round is a CompF (cf_round_env).
    * vb_y, vb_c, cf_round_env.
  CIC dependence: none.
-/
import found.Pnp3047
import found.Pnp3051
namespace Found.Pnp3052
set_option autoImplicit false
open Found.Pnp2968
open Found.Pnp2965 (cV)
open Found.Pnp3 (PE pe)
open Found.Owf219 (CompF)
open Found.Pnp3001 (VB)
open Found.Pnp3028 (CT)
open Found.Pnp3043 (Bd)
open Found.Pnp3033 (roundT)
open Found.Pnp3047 (cf_roundT)
open Found.Pnp3051 (candW list_code cq_cands)

variable {G : List Ty} {T : Ty}

abbrev GR (G : List Ty) (T : Ty) : List Ty := CT T :: .list (.prod (.list .bool) T) :: G

theorem vb_y (W : Nat) (a : Ty.D (CT T)) (u : Ty.D (.list (.prod (.list .bool) T))) (r : Env G)
    (h : (cV (vc (CT T) a)).length <= W) :
    VB W (Tm.var (G := GR G T) .z) (Env.cons a (Env.cons u r)) := h

theorem vb_c (W : Nat) (a : Ty.D (CT T)) (u : Ty.D (.list (.prod (.list .bool) T))) (r : Env G)
    (h : (cV (vc (.list (.prod (.list .bool) T)) u)).length <= W) :
    VB W (Tm.var (G := GR G T) (.s .z)) (Env.cons a (Env.cons u r)) := h

/-- **one round with the point and the candidates in the environment.** -/
theorem cf_round_env (R : List Bool -> Prop) (X : List Bool -> List Bool) (ya : List Bool -> Ty.D (CT T))
    (us : List Bool -> List (List Bool × Ty.D T)) (rs : List Bool -> Env G) (QW QM QE QK QP : PE)
    (cX : CompF R X) (hX : forall z, R z -> X z = cV (envCode (Env.cons (ya z) (Env.cons (t := .list (.prod (.list .bool) T)) (us z) (rs z)))))
    (hK : forall z, R z -> (us z).length <= pe QK z.length)
    (hp : forall z, R z -> forall p, List.Mem p (us z) -> p.1.length <= pe QM z.length /\ (cV (vc T p.2)).length <= pe QP z.length)
    (hW : forall z, R z -> candW (pe QK z.length) (pe QM z.length) (pe QP z.length) <= pe QW z.length)
    (hy : forall z, R z -> (cV (vc (CT T) (ya z))).length <= pe QW z.length /\ Nat.le (ya z).1 (pe QM z.length))
    (h8 : forall z, R z -> 8 <= pe QW z.length) (hM : forall z, R z -> 6 * pe QM z.length + 2 <= pe QW z.length)
    (hE : forall z, R z -> (cV (envCode (Env.cons (ya z) (Env.cons (t := .list (.prod (.list .bool) T)) (us z) (rs z))))).length <= pe QE z.length) :
    CompF R (fun z => cV (vc (CT T) (den (roundT (Tm.var (G := GR G T) .z) (Tm.var (G := GR G T) (.s .z)))
      (Env.cons (ya z) (Env.cons (t := .list (.prod (.list .bool) T)) (us z) (rs z)))))) :=
  cf_roundT (Tm.var .z) (Tm.var (.s .z)) R X (fun z => Env.cons (ya z) (Env.cons (us z) (rs z))) QW QM QE cX hX
    (fun z hz => vb_y _ (ya z) (us z) (rs z) (hy z hz).1)
    (fun z hz => (hy z hz))
    (fun z hz => vb_c _ (ya z) (us z) (rs z)
      (Nat.le_trans (list_code _ _ _ (us z) (hK z hz) (hp z hz)) (hW z hz)))
    (fun z hz => Found.Pnp3049.cq_of_code _ (us z) (Nat.le_trans (list_code _ _ _ (us z) (hK z hz) (hp z hz)) (hW z hz)))
    (fun z hz => (cq_cands _ _ _ (us z) (hK z hz) (hp z hz)).2)
    h8 hM hE

end Found.Pnp3052

#print axioms Found.Pnp3052.vb_y
#print axioms Found.Pnp3052.vb_c
#print axioms Found.Pnp3052.cf_round_env
