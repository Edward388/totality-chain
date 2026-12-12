/-
  T330 piece 590. found/Pnp590 -- the IMP-style tree carrying its witness trees (route W,
  algorithmic side: the leaves of Pnp572.seqQ with, for every DNF, a tree of height at most k
  computing it on the region, as Pnp555.seqKT does for the adaptive tree).

  procQ_evalL is Pnp575.procQ_eval with the canonical tree itself low on the region that reaches the
  continuation (ht (ct D sigma) <= k, not only some small tree). seqQT h k fuel Ds acc rho is seqQ
  whose leaf h receives the list of witness trees: on leaving the rounds of D at sigma, the
  canonical tree ct D sigma is appended. With fuel at least n and the variables of the DNFs below n,
  seqQT computes P when h computes P wherever the witnesses fit (seqQT_eval).
    * procQ_evalL, seqQT, seqQT_eval.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp589
import found.Pnp555

namespace Found.Pnp590

open Found.Pnp327 (upd)
open Found.Pnp329 (Cons cons_upd)
open Found.Pnp335 (Ext ext_refl)
open Found.Pnp337 (Term DNF)
open Found.Pnp339 (DT evalDT vs ct ct_eval)
open Found.Pnp364 (fsts)
open Found.Pnp422 (ht eval_t eval_f)
open Found.Pnp423 (graft ext_trans ext_upd)
open Found.Pnp426 (graft_path)
open Found.Pnp456 (app_assoc')
open Found.Pnp551 (ble_le)
open Found.Pnp555 (Fit fit_mono fit_snoc app_nil')
open Found.Pnp571 (lpath)
open Found.Pnp572 (full procQ)
open Found.Pnp573 (upd_self)
open Found.Pnp574 (nfree nfree_lt)
open Found.Pnp575 (full_node root_free ct_low)
open Found.Pnp576 (nfree_le)

theorem procQ_evalL (P : (Nat -> Bool) -> Bool) (k : Nat) (D : DNF) (n : Nat)
    (hD : forall t, t ∈ D -> forall u, u ∈ vs t -> u < n) (cont : (Nat -> Option Bool) -> DT) :
    forall (f : Nat) (rho : Nat -> Option Bool), nfree rho n <= f ->
      (forall sigma, Ext rho sigma -> ht (ct D sigma) <= k -> forall a, Cons a sigma -> evalDT a (cont sigma) = P a) ->
      forall a, Cons a rho -> evalDT a (procQ k D cont f rho) = P a
  | 0, rho, hf, H, a, hc => by
    have h0 : nfree rho n = 0 := Nat.le_antisymm hf (Nat.zero_le _)
    exact H rho (ext_refl rho) (ct_low D n k hD rho h0) a hc
  | f + 1, rho, hf, H, a, hc => by
    show evalDT a (Found.Pnp551.stepK (Nat.ble (ht (ct D rho)) k) (cont rho)
      (graft (fun r => procQ k D cont f r) (full (fsts (lpath (ct D rho)))) rho)) = P a
    cases hb : Nat.ble (ht (ct D rho)) k with
    | true => exact H rho (ext_refl rho) (ble_le _ _ hb) a hc
    | false =>
      show evalDT a (graft (fun r => procQ k D cont f r) (full (fsts (lpath (ct D rho)))) rho) = P a
      cases e : ct D rho with
      | leaf _ =>
        rw [e] at hb
        exact Bool.noConfusion hb
      | node v l r =>
        obtain ⟨hv, hvn⟩ := root_free D n hD rho v l r e
        obtain ⟨X, hX⟩ := full_node v l r
        rw [hX]
        have gr : graft (fun r => procQ k D cont f r) (.node v X X) rho =
            .node v (graft (fun r => procQ k D cont f r) X (upd rho v false))
              (graft (fun r => procQ k D cont f r) X (upd rho v true)) := by
          show (match rho v with
            | some true => graft (fun r => procQ k D cont f r) X rho
            | some false => graft (fun r => procQ k D cont f r) X rho
            | none => DT.node v (graft (fun r => procQ k D cont f r) X (upd rho v false))
                (graft (fun r => procQ k D cont f r) X (upd rho v true))) = _
          rw [hv]
        rw [gr]
        have step : forall b : Bool, a v = b ->
            evalDT a (graft (fun r => procQ k D cont f r) X (upd rho v b)) = P a := by
          intro b hab
          have hc1 : Cons a (upd rho v b) := cons_upd a rho v b hc hab
          obtain ⟨sigma, h1, h2, h3, _⟩ := graft_path (fun r => procQ k D cont f r) a X (upd rho v b) hc1
          rw [h3]
          have he : Ext rho sigma := ext_trans _ _ _ (ext_upd rho v b hv) h1
          have hs : sigma v = some b := h1 v b (upd_self rho v b)
          have hlt := nfree_lt rho sigma he v b hv hs n hvn
          have hf' : nfree sigma n <= f := Nat.le_of_succ_le_succ (Nat.le_trans hlt hf)
          exact procQ_evalL P k D n hD cont f sigma hf'
            (fun u hu hsm a' ha' => H u (ext_trans _ _ _ he hu) hsm a' ha') a h2
        cases hav : a v with
        | true =>
          rw [eval_t a v _ _ hav]
          exact step true hav
        | false =>
          rw [eval_f a v _ _ hav]
          exact step false hav

/-- The IMP-style tree carrying its witness trees. -/
def seqQT (h : List DT -> (Nat -> Option Bool) -> DT) (k fuel : Nat) : List DNF -> List DT -> (Nat -> Option Bool) -> DT
  | [], acc, rho => h acc rho
  | D :: Ds, acc, rho => procQ k D (fun r => seqQT h k fuel Ds (acc ++ [ct D r]) r) fuel rho

/-- The IMP-style tree with witnesses computes P when h does wherever the witnesses fit. -/
theorem seqQT_eval (P : (Nat -> Bool) -> Bool) (h : List DT -> (Nat -> Option Bool) -> DT) (k n fuel : Nat)
    (hfu : n <= fuel) :
    forall (Ds done : List DNF) (acc : List DT) (rho : Nat -> Option Bool),
      (forall D, D ∈ Ds -> forall t, t ∈ D -> forall u, u ∈ vs t -> u < n) -> Fit k done acc rho ->
      (forall sigma Ts, Ext rho sigma -> Fit k (done ++ Ds) Ts sigma -> forall a, Cons a sigma ->
        evalDT a (h Ts sigma) = P a) ->
      forall a, Cons a rho -> evalDT a (seqQT h k fuel Ds acc rho) = P a
  | [], done, acc, rho, _, hf, H, a, hc => by
    refine H rho acc (ext_refl rho) ?_ a hc
    rw [app_nil']
    exact hf
  | D :: Ds, done, acc, rho, hD, hf, H, a, hc =>
    procQ_evalL P k D n (hD D (List.Mem.head Ds)) (fun r => seqQT h k fuel Ds (acc ++ [ct D r]) r) fuel rho
      (Nat.le_trans (nfree_le rho n) hfu)
      (fun sigma hs hlow a' ha' => seqQT_eval P h k n fuel hfu Ds (done ++ [D]) (acc ++ [ct D sigma]) sigma
        (fun D' hD' => hD D' (List.Mem.tail D hD'))
        (fit_snoc k sigma D (ct D sigma) hlow (fun b hb => (ct_eval b D sigma hb).symm) done acc
          (fit_mono k rho sigma hs done acc hf))
        (fun u Ts hu hF b hb => by
          rw [app_assoc'] at hF
          exact H u Ts (ext_trans _ _ _ hs hu) hF b hb) a' ha')
      a hc

end Found.Pnp590

#print axioms Found.Pnp590.procQ_evalL
#print axioms Found.Pnp590.seqQT_eval
