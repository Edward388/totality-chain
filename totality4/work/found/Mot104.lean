/-
  T333 piece Mot104. found/Mot104 -- one step of the weak Nullstellensatz: let g, h_0, ..., h_j be
  polynomials in x over F[y_1, ..., y_k] (coefficient lists), the top coefficient of g a nonzero
  constant, with no common zero in F^(k+1). If the weak Nullstellensatz holds in k variables, then 1
  lies in the ideal (g, h_0, ..., h_j) of F[y][x] (wn_step).

  R(t) = Res_x(g, h_0 + t h_1 + ...) in F[y][t]. For t0 in F, R(t0) = Res_x(g, h_0 + t0 h_1 + ...)
  (Mot103 evRK) lies in the ideal (Mot62 res_ideal, Mot103 comb_inK). Take |R| distinct t0 (Mot74
  dlist). A common zero b of all R(t0) would make t |-> R(t)(b) vanish at |R| points, hence vanish
  (Mot72 roots_zero), and then Mot79 gen_iff (top coefficient e /= 0 at b) gives a root a with
  (a, b) a common zero. So the R(t0) have no common zero, 1 lies in their ideal in F[y] (hypothesis),
  hence in the ideal of F[y][x] (Mot103 in_map, in_sub').
    * NoZ; len_addK, comb_lenK, mem_mapf', ev_R, res_in, wn_step.
  Written with ASCII forms only. CIC dependence: definitional proof irrelevance (through Mot60).
-/
import found.Mot103

namespace Found.Mot104

open DetChain (CRing)
open Found.Mot1 (Fld)
open Found.Mot53 (evalU res)
open Found.Mot55 (RHom)
open Found.Mot57 (coef Ext)
open Found.Mot58 (addR scal)
open Found.Mot60 (ZTest PolT mk polRing)
open Found.Mot61 (evH)
open Found.Mot62 (cH X res_ideal)
open Found.Mot72 (Dst roots_zero)
open Found.Mot74 (dlist)
open Found.Mot78 (combK)
open Found.Mot79 (gen_iff)
open Found.Mot86 (InI in_head in_tail in_add in_mul)
open Found.Mot88 (fZ tow evT)
open Found.Mot90 (cT ev_hom)
open Found.Mot95 (map_mem)
open Found.Mot100 (evT_cT)
open Found.Mot103 (evRK comb_inK in_map in_sub')

/-- No common zero in F^k. -/
def NoZ {R : Type} (F : Fld R) (k : Nat) (Ps : List (tow F k).T) : Prop :=
  forall pt : List R, (forall p, p ∈ Ps -> (evT F k pt).f p = F.zero) -> False

section
variable {R : Type} (K : CRing R)

theorem len_addK : forall (p q : List R), p.length = q.length -> (addR K p q).length = p.length
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | _ :: p, _ :: q, h => congrArg Nat.succ (len_addK p q (Nat.succ.inj h))

theorem comb_lenK (t : R) (n : Nat) : forall (g : List R) (gs : List (List R)), g.length = n + 1 ->
    (forall h, h ∈ gs -> h.length = n + 1) -> (combK K t (g :: gs)).length = n + 1
  | g, [], hg, _ => by
    cases g with
    | nil => exact nomatch hg
    | cons _ _ => exact hg
  | g, g' :: gs, hg, hgs => by
    have ih := comb_lenK t n g' gs (hgs g' (List.Mem.head _)) (fun h hh => hgs h (List.Mem.tail _ hh))
    show (addR K g (scal K t (combK K t (g' :: gs)))).length = n + 1
    have hs : (scal K t (combK K t (g' :: gs))).length = n + 1 := (DetN.len_map' _ _).trans ih
    exact (len_addK K g _ (hg.trans hs.symm)).trans hg

end

theorem mem_mapf' {A B : Type} (g : A -> B) (a : A) : forall l : List A, a ∈ l -> g a ∈ l.map g
  | [], h => nomatch h
  | _ :: _, List.Mem.head _ => List.Mem.head _
  | _ :: l, List.Mem.tail _ h => List.Mem.tail _ (mem_mapf' g a l h)

section
variable {R : Type} (F : Fld R)

theorem ev_R (k : Nat) (b : List R) (t0 : R) (r : PolT (tow F k).K (tow F k).Z) :
    (evT F k b).f ((evH (tow F k).K (tow F k).Z ((cT F k).f t0)).f r) = evalU F.toCRing t0 (r.1.map (evT F k b).f) := by
  show (evT F k b).f (evalU (tow F k).K ((cT F k).f t0) r.1) = _
  rw [ev_hom (tow F k).K F.toCRing (evT F k b), evT_cT]

/-- The value of the resultant system at a constant lies in the ideal. -/
theorem res_in (k : Nat) (g h : List (tow F k).T) (hs : List (List (tow F k).T)) (n m : Nat)
    (hgl : g.length = m + 2) (hh : h.length = n + 1) (hhs : forall x, x ∈ hs -> x.length = n + 1) (t0 : R) :
    InI (polRing (tow F k).K (tow F k).Z) (mk (tow F k).K (tow F k).Z g :: (h :: hs).map (mk (tow F k).K (tow F k).Z))
      ((cH (tow F k).K (tow F k).Z).f (res (tow F k).K g (combK (tow F k).K ((cT F k).f t0) (h :: hs)) n (n + (m + 1)))) := by
  have ⟨A, B, e⟩ := res_ideal (tow F k).K (tow F k).Z g (combK (tow F k).K ((cT F k).f t0) (h :: hs)) n m hgl
    (comb_lenK (tow F k).K ((cT F k).f t0) n h hs hh hhs)
  rw [e, (polRing (tow F k).K (tow F k).Z).mul_comm (mk (tow F k).K (tow F k).Z g),
    (polRing (tow F k).K (tow F k).Z).mul_comm (mk (tow F k).K (tow F k).Z _)]
  exact in_add _ _ _ _ (in_mul _ _ _ _ (in_head _ _ _))
    (in_tail _ _ _ _ (in_mul _ _ _ _ (comb_inK (tow F k).K (tow F k).Z _ (h :: hs))))

/-- One step of the weak Nullstellensatz. -/
theorem wn_step (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero)
    (k : Nat) (WNk : forall Ps : List (tow F k).T, NoZ F k Ps -> InI (tow F k).K Ps (tow F k).K.one)
    (g h : List (tow F k).T) (hs : List (List (tow F k).T)) (n m : Nat)
    (hgl : g.length = m + 2) (e : R) (he : e = F.zero -> False) (hlead : coef (tow F k).K g (m + 1) = (cT F k).f e)
    (hh : h.length = n + 1) (hhs : forall x, x ∈ hs -> x.length = n + 1)
    (noz : forall (a : R) (b : List R), evalU F.toCRing a (g.map (evT F k b).f) = F.zero ->
      (forall x, x ∈ h :: hs -> evalU F.toCRing a (x.map (evT F k b).f) = F.zero) -> False) :
    InI (polRing (tow F k).K (tow F k).Z) (mk (tow F k).K (tow F k).Z g :: (h :: hs).map (mk (tow F k).K (tow F k).Z))
      (polRing (tow F k).K (tow F k).Z).one := by
  let RR := res (polRing (tow F k).K (tow F k).Z) (g.map (cH (tow F k).K (tow F k).Z).f)
    (combK (polRing (tow F k).K (tow F k).Z) (X (tow F k).K (tow F k).Z)
      ((h :: hs).map (fun x => x.map (cH (tow F k).K (tow F k).Z).f))) n (n + (m + 1))
  let Rt : R -> (tow F k).T := fun t0 => (evH (tow F k).K (tow F k).Z ((cT F k).f t0)).f RR
  have hRt : forall t0, Rt t0 = res (tow F k).K g (combK (tow F k).K ((cT F k).f t0) (h :: hs)) n (n + (m + 1)) :=
    fun t0 => evRK (tow F k).K (tow F k).Z g (h :: hs) n _ _
  have ⟨L, hd, hl⟩ := dlist F closed RR.1.length
  have nz : NoZ F k (L.map Rt) := fun b hb => by
    have z : forall t0, t0 ∈ L -> evalU F.toCRing t0 (RR.1.map (evT F k b).f) = F.zero := fun t0 ht =>
      (ev_R F k b t0 RR).symm.trans (hb (Rt t0) (mem_mapf' Rt t0 L ht))
    have E := roots_zero F L _ hd (Nat.le_of_eq ((DetN.len_map' _ _).trans hl.symm)) z
    have hc : (evT F k b).f (coef (tow F k).K g (m + 1)) = F.zero -> False := by
      rw [hlead, evT_cT]
      exact he
    have ⟨a, ha1, ha2⟩ := (gen_iff (tow F k).K (tow F k).Z F (evT F k b) (fZ F) closed g n m hgl hc h hs hh hhs).mpr E
    exact noz a b ha1 (fun x hx => ha2 _ (mem_mapf' (fun g => g.map (evT F k b).f) x _ hx))
  have h1 := in_map (tow F k).K (polRing (tow F k).K (tow F k).Z) (cH (tow F k).K (tow F k).Z) _ _ (WNk _ nz)
  rw [(cH (tow F k).K (tow F k).Z).one] at h1
  refine in_sub' _ _ _ _ (fun y hy => ?_) h1
  exact map_mem (cH (tow F k).K (tow F k).Z).f _ (fun r => InI (polRing (tow F k).K (tow F k).Z) _ ((cH (tow F k).K (tow F k).Z).f r))
    (fun _ hr => hr) (L.map Rt) (map_mem Rt _ (fun _ => True) (fun t0 _ => by rw [hRt]; exact res_in F k g h hs n m hgl hh hhs t0) L
      (fun _ _ => trivial)) y hy

end

end Found.Mot104

#print axioms Found.Mot104.len_addK
#print axioms Found.Mot104.comb_lenK
#print axioms Found.Mot104.mem_mapf'
#print axioms Found.Mot104.ev_R
#print axioms Found.Mot104.res_in
#print axioms Found.Mot104.wn_step
