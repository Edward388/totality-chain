/-
  T330 piece 582. found/Pnp582 -- the code of a sequence of rounds determines the restriction and
  the path (route W, algorithmic side: q5 of the IMP-style tree, injectivity of the encoding).

  Freeing the round variables in the output of the decoder of rounds (Pnp581.decQ_ok) gives back
  the restriction (decQ_rho). Two restrictions over 0..n-1 with sequences of rounds over the same
  DNFs, round variables below n, the same side information sideQ and the same code vector are equal,
  and when their paths are NF with variables the round variables, the paths are equal too
  (codeQ_inj).
    * mem_fsts, betas_mem, codeQ_none, decQ_rho, codeQ_inj.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp581

namespace Found.Pnp582

open Found.Pnp337 (DNF)
open Found.Pnp343 (NF)
open Found.Pnp344 (updL)
open Found.Pnp351 (updL_out)
open Found.Pnp352 (clr memB mem_of_memB memB_of_mem)
open Found.Pnp357 (clr_congr)
open Found.Pnp364 (fsts)
open Found.Pnp365 (get vecFrom get_out vec_get vec_ext trunc)
open Found.Pnp563 (map_congr' ext_congr' path_rebuild)
open Found.Pnp577 (Round ChainQ allQ betas)
open Found.Pnp581 (sigsQ sideQ PBQ decQ decQ_ok decQ_congr chainQ_free sigsQ_allQ)

theorem mem_fsts : forall (p : List (Nat × Bool)) (x : Nat × Bool), x ∈ p -> x.1 ∈ fsts p
  | [], _, h => nomatch h
  | _ :: p, x, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_fsts p x h')

theorem betas_mem (rs : List Round) (ha : allQ rs = fsts (betas rs)) (x : Nat × Bool) (hx : x ∈ betas rs) :
    x.1 ∈ allQ rs := by
  rw [ha]
  exact mem_fsts _ x hx

theorem codeQ_none (v : List (Option Bool)) (n : Nat) (hv : v.length = n) (rs : List Round)
    (hB : forall u, u ∈ allQ rs -> u < n) : forall w, n <= w -> updL (get v) (sigsQ rs) w = none := by
  intro w hw
  rw [updL_out w (sigsQ rs) (get v) (fun x hx => ?_)]
  · exact get_out v w (by rw [hv]; exact hw)
  · cases e : Nat.beq w x.1 with
    | false => rfl
    | true =>
      have h1 : x.1 < n := hB x.1 (sigsQ_allQ rs x hx)
      rw [← Found.Pnp329.beq_eq w x.1 e] at h1
      exact absurd hw (Nat.not_le_of_lt h1)

/-- Freeing the round variables gives back the restriction. -/
theorem decQ_rho (L : List DNF) (rs : List Round) (a : Nat -> Option Bool) (h : ChainQ L a rs) (hp : PBQ rs)
    (ha : allQ rs = fsts (betas rs)) :
    forall w, clr (decQ (updL a (sigsQ rs)) (sideQ rs)).1 (decQ (updL a (sigsQ rs)) (sideQ rs)).2 w = a w := by
  intro w
  have ok := decQ_ok L rs a h hp
  rw [ok.2, clr_congr _ (updL a (betas rs)) ok.1 (allQ rs) w]
  show (match memB w (allQ rs) with
    | true => none
    | false => updL a (betas rs) w) = a w
  cases e : memB w (allQ rs) with
  | true => exact (chainQ_free L rs a h w (mem_of_memB w (allQ rs) e)).symm
  | false =>
    refine updL_out w (betas rs) a (fun x hx => ?_)
    cases eb : Nat.beq w x.1 with
    | false => rfl
    | true =>
      have h1 : w ∈ allQ rs := by
        rw [Found.Pnp329.beq_eq w x.1 eb]; exact betas_mem rs ha x hx
      rw [memB_of_mem w (allQ rs) h1] at e; cases e

/-- Same side information and same code vector: same restriction and same path. -/
theorem codeQ_inj (L : List DNF) (n : Nat) (v1 v2 : List (Option Bool)) (h1 : v1.length = n) (h2 : v2.length = n)
    (rs1 rs2 : List Round) (c1 : ChainQ L (get v1) rs1) (c2 : ChainQ L (get v2) rs2) (p1 : PBQ rs1) (p2 : PBQ rs2)
    (hB1 : forall u, u ∈ allQ rs1 -> u < n) (hB2 : forall u, u ∈ allQ rs2 -> u < n)
    (ha1 : allQ rs1 = fsts (betas rs1)) (ha2 : allQ rs2 = fsts (betas rs2))
    (hn1 : NF (get v1) (betas rs1)) (hn2 : NF (get v2) (betas rs2))
    (hi : sideQ rs1 = sideQ rs2)
    (hc : vecFrom (updL (get v1) (sigsQ rs1)) 0 n = vecFrom (updL (get v2) (sigsQ rs2)) 0 n) :
    v1 = v2 /\ betas rs1 = betas rs2 := by
  have e1 := trunc _ n (codeQ_none v1 n h1 rs1 hB1)
  have e2 := trunc _ n (codeQ_none v2 n h2 rs2 hB2)
  have hcode : forall w, updL (get v1) (sigsQ rs1) w = updL (get v2) (sigsQ rs2) w := fun w => by
    rw [← e1 w, ← e2 w, hc]
  have hd := decQ_congr (sideQ rs2) _ _ hcode
  have ok1 := decQ_ok L rs1 (get v1) c1 p1
  have ok2 := decQ_ok L rs2 (get v2) c2 p2
  have hpt : forall w, get v1 w = get v2 w := fun w => by
    rw [← decQ_rho L rs1 (get v1) c1 p1 ha1 w, ← decQ_rho L rs2 (get v2) c2 p2 ha2 w, hi]
    rw [hd.2]
    exact clr_congr _ _ hd.1 _ w
  refine ⟨?_, ?_⟩
  · rw [← vec_get v1, ← vec_get v2, h1, h2]
    exact vec_ext _ _ n 0 (fun i _ => hpt i)
  · rw [hi] at ok1
    have hA : allQ rs1 = allQ rs2 := (ok1.2.symm.trans hd.2).trans ok2.2
    have hR : forall w, updL (get v1) (betas rs1) w = updL (get v2) (betas rs2) w := fun w =>
      ((ok1.1 w).symm.trans (hd.1 w)).trans (ok2.1 w)
    rw [path_rebuild (betas rs1) (get v1) hn1, path_rebuild (betas rs2) (get v2) hn2, ← ha1, ← ha2, hA]
    exact map_congr' _ _ (fun u => congrArg (Prod.mk u) (ext_congr' _ _ hR u)) (allQ rs2)

end Found.Pnp582

#print axioms Found.Pnp582.mem_fsts
#print axioms Found.Pnp582.betas_mem
#print axioms Found.Pnp582.codeQ_none
#print axioms Found.Pnp582.decQ_rho
#print axioms Found.Pnp582.codeQ_inj
