/-
  T330 piece 1918. found/Pnp1918 -- the goal cell of a later block moves to the certificate set
  through node-bounded lists (route (a)-2, PNP_MAP note 91 progress 588, completeness step
  H9d1e25-10n): lift_cell (Pnp1788) moves the goal cell of block j + 1 from the checker set J (node 0
  in J) to the certificate set jOff J (node 0 outside, Pnp1777) by removing node 0 from the list (rm0,
  Pnp1785). Removing node 0 keeps every node bound and does not lengthen the list (len_rm0), so the
  same move works for checks asked only through lists of bounded length whose nodes are below j + 1
  (lift_cellB), the form of the bounded frame (Pnp1908, Pnp1915).

  len_rm0, lift_cellB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1788

namespace Found.Pnp1918

set_option autoImplicit false

open Found.Pnp690 (look)
open Found.Pnp752 (V2)
open Found.Pnp1279 (vw Cons CovW)
open Found.Pnp1283 (valW)
open Found.Pnp1285 (Qc)
open Found.Pnp1777 (jOff)
open Found.Pnp1785 (rm0)

theorem len_rm0 {α : Type} : forall (w : List (Prod Nat α)), (rm0 w).length <= w.length
  | [] => Nat.le_refl _
  | e :: w => by
    cases he : e.1 with
    | zero =>
      show (match e.1 with | 0 => rm0 w | _ + 1 => e :: rm0 w).length <= w.length + 1
      rw [he]
      exact Nat.le_trans (len_rm0 w) (Nat.le_succ _)
    | succ n =>
      show (match e.1 with | 0 => rm0 w | _ + 1 => e :: rm0 w).length <= w.length + 1
      rw [he]
      exact Nat.succ_le_succ (len_rm0 w)

theorem lift_cellB (d : V2) (pr : Nat -> List Nat) (hp0 : pr 0 = []) (F : Nat -> List V2 -> V2)
    (J : Nat -> Bool) (hJ0 : J 0 = true) (g : Nat -> V2) (Rv : V2 -> V2 -> Prop) (hR : forall a, Rv a a)
    (hR0 : Rv (g 0) (F 0 []))
    (hF : forall j (f f' : Nat -> V2) (is : List Nat), (forall i, i ∈ is -> Rv (f i) (f' i)) ->
      F (j + 1) (look f is) = F (j + 1) (look f' is))
    (H : Nat -> List (Prod Nat Nat)) (Acc : V2 -> Bool) (N j B : Nat)
    (CH : forall w0 : List (Prod Nat V2), (forall e, e ∈ w0 -> e.1 < j + 1) -> w0.length <= B ->
      Cons d pr F J g w0 -> CovW pr J w0 (j + 1) ->
      Qc F J g H Acc N (j + 1) (valW d pr F J g w0 (j + 1)) (look (vw d J g w0) (pr (j + 1)))) :
    forall w : List (Prod Nat V2), (forall e, e ∈ w -> e.1 < j + 1) -> w.length <= B ->
      Cons d pr F (jOff J) g w -> CovW pr (jOff J) w (j + 1) ->
      Qc F (jOff J) g H Acc N (j + 1) (valW d pr F (jOff J) g w (j + 1)) (look (vw d (jOff J) g w) (pr (j + 1))) :=
  fun w hb hl hc hv => Found.Pnp1785.qc_move d pr hp0 F J hJ0 g Rv hR hR0 hF H Acc N j w hc hv
    (CH (rm0 w) (fun e he => hb e (Found.Pnp1785.mem_rm0 e w he).1) (Nat.le_trans (len_rm0 w) hl)
      (Found.Pnp1785.cons_rm0 d pr hp0 F J hJ0 g Rv hR hR0 hF w hc)
      (Found.Pnp1785.covw_rm0 pr J hJ0 w (j + 1) hv))

end Found.Pnp1918

#print axioms Found.Pnp1918.len_rm0
#print axioms Found.Pnp1918.lift_cellB
