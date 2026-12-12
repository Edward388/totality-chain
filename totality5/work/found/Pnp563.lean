/-
  T330 piece 563. found/Pnp563 -- the code determines the path as well as the restriction (route W,
  algorithmic side: counting pairs (restriction, path) instead of restrictions, so that the leaves
  of the adaptive tree are counted and not only its height).

  A path NF for r writes each of its variables once, so the value it writes survives the rest of
  the path (updL_keep) and the path is rebuilt from its variables and the final restriction
  (path_rebuild). The sequence decoder of Pnp435 returns the final restriction updL a (pisS bss)
  and the block variables allBS bss = fsts (pisS bss), so two bad pairs with the same bit side
  information and the same code vector have the same restriction and the same path (codeS_injP).
    * beq_eq', updL_keep, map_congr', ext_congr', path_rebuild, codeS_injP.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp562

namespace Found.Pnp563

open Found.Pnp327 (upd upd_same upd_other)
open Found.Pnp329 (ext)
open Found.Pnp335 (ext_some)
open Found.Pnp337 (DNF)
open Found.Pnp343 (NF)
open Found.Pnp344 (updL)
open Found.Pnp362 (Blocks)
open Found.Pnp364 (fsts)
open Found.Pnp365 (get vecFrom trunc)
open Found.Pnp428 (ChainS sigsS pisS allBS)
open Found.Pnp432 (codeS_none)
open Found.Pnp435 (decS2 info2S PBS decS2_congr decS2_ok codeS_inj2)

theorem beq_eq' : forall w v : Nat, Nat.beq w v = true -> w = v
  | 0, 0, _ => rfl
  | 0, _ + 1, h => Bool.noConfusion h
  | _ + 1, 0, h => Bool.noConfusion h
  | w + 1, v + 1, h => congrArg Nat.succ (beq_eq' w v h)

/-- A value already written survives an NF path. -/
theorem updL_keep : forall (p : List (Nat × Bool)) (r : Nat -> Option Bool) (w : Nat) (c : Bool),
    NF r p -> r w = some c -> updL r p w = some c
  | [], _, _, _, _, hw => hw
  | (v, b) :: p, r, w, c, hn, hw => by
    have hn' : r v = none /\ NF (upd r v b) p := hn
    refine updL_keep p (upd r v b) w c hn'.2 ?_
    cases e : Nat.beq w v with
    | true =>
      have e' := beq_eq' w v e
      rw [e', hn'.1] at hw
      cases hw
    | false => rw [upd_other r v w b e]; exact hw

theorem map_congr' {α β : Type} (f g : α -> β) (h : forall x, f x = g x) : forall l : List α, l.map f = l.map g
  | [] => rfl
  | x :: l => by
    show f x :: l.map f = g x :: l.map g
    rw [h x, map_congr' f g h l]

theorem ext_congr' (r r' : Nat -> Option Bool) (h : forall w, r w = r' w) (u : Nat) : ext r u = ext r' u := by
  show (match r u with
    | some b => b
    | none => false) = (match r' u with
    | some b => b
    | none => false)
  rw [h u]

/-- An NF path is rebuilt from its variables and its final restriction. -/
theorem path_rebuild : forall (p : List (Nat × Bool)) (r : Nat -> Option Bool), NF r p ->
    p = (fsts p).map (fun u => (u, ext (updL r p) u))
  | [], _, _ => rfl
  | (v, b) :: p, r, hn => by
    have hn' : r v = none /\ NF (upd r v b) p := hn
    have e1 : ext (updL (upd r v b) p) v = b :=
      ext_some _ v b (updL_keep p (upd r v b) v b hn'.2 (upd_same r v b))
    show (v, b) :: p = (v, ext (updL (upd r v b) p) v) :: (fsts p).map (fun u => (u, ext (updL (upd r v b) p) u))
    rw [e1]
    exact congrArg (List.cons (v, b)) (path_rebuild p (upd r v b) hn'.2)

/-- Two bad pairs with the same side information and code have the same restriction and path. -/
theorem codeS_injP (Ds : List DNF) (n : Nat) (v1 v2 : List (Option Bool)) (h1 : v1.length = n)
    (h2 : v2.length = n) (bss1 bss2 : List Blocks) (c1 : ChainS Ds (get v1) bss1) (c2 : ChainS Ds (get v2) bss2)
    (p1 : PBS bss1) (p2 : PBS bss2)
    (hB1 : forall u, u ∈ allBS bss1 -> u < n) (hB2 : forall u, u ∈ allBS bss2 -> u < n)
    (ha1 : allBS bss1 = fsts (pisS bss1)) (ha2 : allBS bss2 = fsts (pisS bss2))
    (hn1 : NF (get v1) (pisS bss1)) (hn2 : NF (get v2) (pisS bss2))
    (hi : info2S bss1 = info2S bss2)
    (hc : vecFrom (updL (get v1) (sigsS bss1)) 0 n = vecFrom (updL (get v2) (sigsS bss2)) 0 n) :
    v1 = v2 /\ pisS bss1 = pisS bss2 := by
  refine ⟨codeS_inj2 Ds n v1 v2 h1 h2 bss1 bss2 c1 c2 p1 p2 hB1 hB2 hi hc, ?_⟩
  have e1 := trunc _ n (codeS_none v1 n h1 bss1 hB1)
  have e2 := trunc _ n (codeS_none v2 n h2 bss2 hB2)
  have hcode : forall w, updL (get v1) (sigsS bss1) w = updL (get v2) (sigsS bss2) w := fun w => by
    rw [← e1 w, ← e2 w, hc]
  have hd := decS2_congr (info2S bss2) Ds _ _ hcode
  have ok1 := decS2_ok bss1 Ds (get v1) c1 p1
  have ok2 := decS2_ok bss2 Ds (get v2) c2 p2
  rw [hi] at ok1
  have hA : allBS bss1 = allBS bss2 := (ok1.2.symm.trans hd.2).trans ok2.2
  have hR : forall w, updL (get v1) (pisS bss1) w = updL (get v2) (pisS bss2) w := fun w =>
    ((ok1.1 w).symm.trans (hd.1 w)).trans (ok2.1 w)
  rw [path_rebuild (pisS bss1) (get v1) hn1, path_rebuild (pisS bss2) (get v2) hn2, ← ha1, ← ha2, hA]
  exact map_congr' _ _ (fun u => congrArg (Prod.mk u) (ext_congr' _ _ hR u)) (allBS bss2)

end Found.Pnp563

#print axioms Found.Pnp563.beq_eq'
#print axioms Found.Pnp563.updL_keep
#print axioms Found.Pnp563.map_congr'
#print axioms Found.Pnp563.ext_congr'
#print axioms Found.Pnp563.path_rebuild
#print axioms Found.Pnp563.codeS_injP
