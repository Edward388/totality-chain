/-
  T330 piece 502. found/Pnp502 -- the path of a region is at most the number of stars (route W,
  algorithmic side: Impagliazzo, Matthews and Paturi 2012, Section 3; the path of a region queries
  each free variable at most once, so its length is at most the number of stars).

  Concatenated paths stay NF (app_nf), root-to-leaf paths of canonical trees are NF (full_nf), so the
  path of every listed region is NF (regs_nf). An NF path has pairwise distinct variables (nf_dist).
  The path of a region of the next level has its variables free and below l + d, hence among the
  stars, so its length is at most stars x.1.1 (path_len). With Pnp501 this gives the one-level bound
  without a separate path hypothesis (nx_inv2).
    * app_nf, full_nf, regs_nf, upd_self, nf_dist, path_len, nx_inv2.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp501
import found.Pnp494
import found.Pnp492
import found.Pnp489
import found.Pnp475
import found.Pnp364
import found.Pnp346

namespace Found.Pnp502

open Found.Pnp327 (upd)
open Found.Pnp337 (DNF)
open Found.Pnp339 (ct)
open Found.Pnp343 (NF ct_good)
open Found.Pnp344 (updL)
open Found.Pnp346 (dist_len)
open Found.Pnp365 (get)
open Found.Pnp366 (stars)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp373 (mem_filtB)
open Found.Pnp362 (mem_app_inv)
open Found.Pnp123 (Dist)
open Found.Pnp383 (LC)
open Found.Pnp384 (Lay)
open Found.Pnp385 (lvD)
open Found.Pnp387 (AllT)
open Found.Pnp391 (InS)
open Found.Pnp393 (freesK freesK_len freesK_mem)
open Found.Pnp446 (fullP regs mem_bindL fullP_follows)
open Found.Pnp461 (pre)
open Found.Pnp469 (Ok Choice)
open Found.Pnp471 (UM)
open Found.Pnp472 (grp mem_grp bl_len)
open Found.Pnp475 (len_map')
open Found.Pnp483 (fill_len)
open Found.Pnp485 (pre_inS)
open Found.Pnp489 (nf_free regs_path_free)
open Found.Pnp491 (NX)
open Found.Pnp492 (regs_path_in)
open Found.Pnp501 (nb nx_inv)

theorem app_nf : forall (p1 p2 : List (Nat × Bool)) (rho : Nat -> Option Bool),
    NF rho p1 -> NF (updL rho p1) p2 -> NF rho (p1 ++ p2)
  | [], _, _, _, h => h
  | (v, b) :: p1, p2, rho, h1, h2 => And.intro h1.1 (app_nf p1 p2 (upd rho v b) h1.2 h2)

theorem full_nf (D : DNF) (rho : Nat -> Option Bool) (q : List (Nat × Bool)) (hq : q ∈ fullP (ct D rho)) :
    NF rho q := by
  obtain ⟨c, hf⟩ := fullP_follows (ct D rho) q hq
  exact ct_good D rho q (.leaf c) hf

theorem regs_nf (k : Nat) : forall (Ds : List DNF) (rho : Nat -> Option Bool)
    (pm : List (Nat × Bool) × List Bool), pm ∈ regs k Ds rho -> NF rho pm.1
  | [], _, pm, h => by
    cases Found.Pnp115.mem_cons_cases h with
    | inl e => rw [e]; exact True.intro
    | inr h' => exact nomatch h'
  | D :: Ds, rho, pm, h => by
    cases mem_app_inv _ _ h with
    | inl h1 =>
      obtain ⟨pm', hm', e⟩ := mem_map_inv _ _ pm h1
      rw [e]
      exact regs_nf k Ds rho pm' hm'
    | inr h1 =>
      obtain ⟨q, hq, hx2⟩ := mem_bindL _ pm _ h1
      obtain ⟨pm', hm', e⟩ := mem_map_inv _ _ pm hx2
      rw [e]
      exact app_nf q pm'.1 rho (full_nf D rho q (mem_filtB _ _ q hq).1) (regs_nf k Ds (updL rho q) pm' hm')

theorem upd_self (rho : Nat -> Option Bool) (v : Nat) (b : Bool) : upd rho v b v = some b := by
  show (match Nat.beq v v with | true => some b | false => rho v) = some b
  rw [Found.Pnp115.beq_self v]

theorem nf_dist : forall (rho : Nat -> Option Bool) (q : List (Nat × Bool)), NF rho q -> Dist (q.map Prod.fst)
  | _, [], _ => True.intro
  | rho, (v, b) :: q, h => by
    refine And.intro (fun w hw e => ?_) (nf_dist (upd rho v b) q h.2)
    obtain ⟨y, hy, ey⟩ := mem_map_inv Prod.fst q w hw
    have hn := nf_free (upd rho v b) q h.2 y hy
    rw [← ey, ← e, upd_self] at hn
    cases hn

/-- The path of a region of the next level has at most as many literals as there are stars. -/
theorem path_len (k t : Nat) (b : Bool) (f : LC) (l d : Nat) (hS : AllT (InS (fun x => x < l + d)) f)
    (u : List Bool) (hu : u ∈ UM l d) (x : Choice) (hx : x ∈ grp k (lvD (pre (t + 2) b f)) d u) :
    x.1.2.length <= stars x.1.1 := by
  obtain ⟨bs, hbs, ex, hreg⟩ := mem_grp k _ d u x hx
  have hreg' : (x.1.2, x.2) ∈ regs k (lvD (pre (t + 2) b f)) (get x.1.1) := by rw [ex]; exact hreg
  have hvl : x.1.1.length = l + d := by rw [ex]; exact fill_len l d u bs hu (bl_len d bs hbs)
  have hfree := regs_path_free k _ (get x.1.1) (x.1.2, x.2) hreg'
  have hin := regs_path_in (fun w => w < l + d) k _ (pre_inS _ (t + 2) b f hS) (get x.1.1) (x.1.2, x.2) hreg'
  have hd := nf_dist _ _ (regs_nf k _ (get x.1.1) (x.1.2, x.2) hreg')
  have hle := dist_len (x.1.2.map Prod.fst) (freesK 0 x.1.1) hd (fun w hw => by
    obtain ⟨y, hy, ew⟩ := mem_map_inv _ _ w hw
    have hm : 0 + y.1 ∈ freesK 0 x.1.1 :=
      freesK_mem 0 x.1.1 y.1 (hfree y hy) (by rw [hvl]; exact hin y hy)
    rw [Nat.zero_add] at hm
    rw [ew]
    exact hm)
  rw [len_map', freesK_len] at hle
  exact hle

/-- One level keeps the invariant, with at most M (stars + M 2^k + 2) leaves. -/
theorem nx_inv2 (k t : Nat) (hk : 1 <= k) (b : Bool) (f : LC) (l d M : Nat) (hl : Lay (t + 2) b f)
    (hS : AllT (InS (fun x => x < l + d)) f) (hM : (lvD f).length <= M) (u : List Bool) (hu : u ∈ UM l d)
    (x : Choice) (hx : x ∈ grp k (lvD (pre (t + 2) b f)) d u) :
    Lay (t + 1) b (NX k t b f x) /\ AllT (Ok (stars x.1.1) k) (NX k t b f x) /\
      (lvD (NX k t b f x)).length <= nb M (stars x.1.1) k :=
  nx_inv k t hk b f l d M (stars x.1.1) hl hS hM u hu x hx (path_len k t b f l d hS u hu x hx)

end Found.Pnp502

#print axioms Found.Pnp502.app_nf
#print axioms Found.Pnp502.full_nf
#print axioms Found.Pnp502.regs_nf
#print axioms Found.Pnp502.upd_self
#print axioms Found.Pnp502.nf_dist
#print axioms Found.Pnp502.path_len
#print axioms Found.Pnp502.nx_inv2
