/-
  T330 piece 591. found/Pnp591 -- the counting algorithm on the IMP-style tree (route W,
  algorithmic side: the sum over the leaves of Pnp590.seqQT, each leaf calling the next level, as
  Pnp557.sumKT does for the adaptive tree).

  procN walks the rounds of one DNF like Pnp572.procQ and adds the continuation over the leaves of
  the full query trees (Pnp557.tSum); sumQT runs procN over a list of DNFs, appending the
  canonical tree of each DNF to the witness list on leaving its rounds. With the variables of the
  DNFs below n and fuel at least n, if every leaf call g Ts sigma is the completion count of P
  wherever the witnesses fit, sumQT is the completion count of P (sumQT_count): a full query tree
  splits on its root, a free variable below n (Pnp335.cmp_split), and every round fixes it.
    * procN, sumQT, lpath_vars, vars_full, tSum_full, procN_count, sumQT_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp590
import found.Pnp557

namespace Found.Pnp591

open Found.Pnp327 (upd upd_same)
open Found.Pnp329 (Cons ext)
open Found.Pnp335 (Ext Resp cmp ext_refl cmp_split)
open Found.Pnp337 (DNF)
open Found.Pnp339 (DT ct vs)
open Found.Pnp364 (fsts)
open Found.Pnp391 (ct_in)
open Found.Pnp422 (VarsDT ht)
open Found.Pnp423 (ext_trans ext_upd)
open Found.Pnp456 (app_assoc')
open Found.Pnp506 (vars_of_pathV)
open Found.Pnp551 (ble_le)
open Found.Pnp555 (Fit fit_mono fit_snoc app_nil')
open Found.Pnp557 (tSum stepN TV tv_snoc tSum_count)
open Found.Pnp571 (lpath)
open Found.Pnp572 (full)
open Found.Pnp573 (upd_self)
open Found.Pnp574 (nfree nfree_lt)
open Found.Pnp575 (full_node root_free ct_low)
open Found.Pnp576 (nfree_le)

/-- The rounds on one DNF, summing the continuation over the leaves. -/
def procN (k : Nat) (D : DNF) (cont : (Nat -> Option Bool) -> Nat) : Nat -> (Nat -> Option Bool) -> Nat
  | 0, rho => cont rho
  | f + 1, rho => stepN (Nat.ble (ht (ct D rho)) k) (cont rho)
      (tSum (fun r => procN k D cont f r) (full (fsts (lpath (ct D rho)))) rho)

/-- The sum over the leaves of the IMP-style tree with witnesses. -/
def sumQT (g : List DT -> (Nat -> Option Bool) -> Nat) (k fuel : Nat) : List DNF -> List DT -> (Nat -> Option Bool) -> Nat
  | [], acc, rho => g acc rho
  | D :: Ds, acc, rho => procN k D (fun r => sumQT g k fuel Ds (acc ++ [ct D r]) r) fuel rho

theorem lpath_vars (n : Nat) : forall T : DT, VarsDT n T -> forall v, v ∈ fsts (lpath T) -> v < n
  | .leaf _, _, _, hv => nomatch hv
  | .node w l r, hT, v, hv => by
    cases hb : Nat.ble (ht r) (ht l) with
    | true =>
      have e : lpath (.node w l r) = (w, false) :: lpath l := by
        show (match Nat.ble (ht r) (ht l) with
          | true => (w, false) :: lpath l
          | false => (w, true) :: lpath r) = _
        rw [hb]
      rw [e] at hv
      cases hv with
      | head => exact hT.1
      | tail _ h' => exact lpath_vars n l hT.2.1 v h'
    | false =>
      have e : lpath (.node w l r) = (w, true) :: lpath r := by
        show (match Nat.ble (ht r) (ht l) with
          | true => (w, false) :: lpath l
          | false => (w, true) :: lpath r) = _
        rw [hb]
      rw [e] at hv
      cases hv with
      | head => exact hT.1
      | tail _ h' => exact lpath_vars n r hT.2.2 v h'

theorem vars_full (n : Nat) : forall vs : List Nat, (forall v, v ∈ vs -> v < n) -> VarsDT n (full vs)
  | [], _ => True.intro
  | v :: vs, h =>
    have h' := vars_full n vs (fun u hu => h u (List.Mem.tail v hu))
    ⟨h v (List.Mem.head vs), h', h'⟩

/-- Summing over a full query tree whose root is free: split on the root. -/
theorem tSum_full (P : (Nat -> Bool) -> Bool) (hP : Resp P) (n : Nat) (g : (Nat -> Option Bool) -> Nat)
    (v : Nat) (X : DT) (rho : Nat -> Option Bool) (hv : rho v = none) (hvn : v < n) (hX : VarsDT n X)
    (H : forall b sigma, Ext (upd rho v b) sigma -> g sigma = cmp P n sigma) :
    tSum g (.node v X X) rho = cmp P n rho := by
  have g1 : tSum g (.node v X X) rho = tSum g X (upd rho v false) + tSum g X (upd rho v true) := by
    show (match rho v with
      | some true => tSum g X rho
      | some false => tSum g X rho
      | none => tSum g X (upd rho v false) + tSum g X (upd rho v true)) = _
    rw [hv]
  have hl := tSum_count P hP n g X (upd rho v false) hX (fun s hs _ => H false s hs)
  have ht' := tSum_count P hP n g X (upd rho v true) hX (fun s hs _ => H true s hs)
  rw [g1, hl, ht', cmp_split P hP n rho v hv hvn]
  exact Nat.add_comm _ _

theorem procN_count (P : (Nat -> Bool) -> Bool) (hP : Resp P) (k : Nat) (D : DNF) (n : Nat)
    (hD : forall t, t ∈ D -> forall u, u ∈ vs t -> u < n) (cont : (Nat -> Option Bool) -> Nat) :
    forall (f : Nat) (rho : Nat -> Option Bool), nfree rho n <= f ->
      (forall sigma, Ext rho sigma -> ht (ct D sigma) <= k -> cont sigma = cmp P n sigma) ->
      procN k D cont f rho = cmp P n rho
  | 0, rho, hf, H => by
    have h0 : nfree rho n = 0 := Nat.le_antisymm hf (Nat.zero_le _)
    exact H rho (ext_refl rho) (ct_low D n k hD rho h0)
  | f + 1, rho, hf, H => by
    show stepN (Nat.ble (ht (ct D rho)) k) (cont rho)
      (tSum (fun r => procN k D cont f r) (full (fsts (lpath (ct D rho)))) rho) = cmp P n rho
    cases hb : Nat.ble (ht (ct D rho)) k with
    | true => exact H rho (ext_refl rho) (ble_le _ _ hb)
    | false =>
      show tSum (fun r => procN k D cont f r) (full (fsts (lpath (ct D rho)))) rho = cmp P n rho
      have hV : VarsDT n (ct D rho) := vars_of_pathV n _ (ct_in _ D hD rho)
      have hF : VarsDT n (full (fsts (lpath (ct D rho)))) :=
        vars_full n _ (lpath_vars n (ct D rho) hV)
      cases e : ct D rho with
      | leaf _ =>
        rw [e] at hb
        exact Bool.noConfusion hb
      | node v l r =>
        obtain ⟨hv, hvn⟩ := root_free D n hD rho v l r e
        obtain ⟨X, hX⟩ := full_node v l r
        rw [e, hX] at hF
        rw [hX]
        refine tSum_full P hP n _ v X rho hv hvn hF.2.1 (fun b sigma hs => ?_)
        have he : Ext rho sigma := ext_trans _ _ _ (ext_upd rho v b hv) hs
        have hsv : sigma v = some b := hs v b (upd_self rho v b)
        have hlt := nfree_lt rho sigma he v b hv hsv n hvn
        exact procN_count P hP k D n hD cont f sigma (Nat.le_of_succ_le_succ (Nat.le_trans hlt hf))
          (fun u hu hk => H u (ext_trans _ _ _ he hu) hk)

/-- The sum over the IMP-style tree counts P when the leaf calls count P wherever the witnesses fit. -/
theorem sumQT_count (P : (Nat -> Bool) -> Bool) (hP : Resp P) (n : Nat) (g : List DT -> (Nat -> Option Bool) -> Nat)
    (k fuel : Nat) (hfu : n <= fuel) : forall (Ds done : List DNF) (acc : List DT) (rho : Nat -> Option Bool),
      (forall D, D ∈ Ds -> forall t, t ∈ D -> forall u, u ∈ vs t -> u < n) -> Fit k done acc rho -> TV n acc ->
      (forall sigma Ts, Ext rho sigma -> Fit k (done ++ Ds) Ts sigma -> TV n Ts -> g Ts sigma = cmp P n sigma) ->
      sumQT g k fuel Ds acc rho = cmp P n rho
  | [], done, acc, rho, _, hf, hv, H => by
    refine H rho acc (ext_refl rho) ?_ hv
    rw [app_nil']
    exact hf
  | D :: Ds, done, acc, rho, hD, hf, hv, H =>
    procN_count P hP k D n (hD D (List.Mem.head Ds)) (fun r => sumQT g k fuel Ds (acc ++ [ct D r]) r) fuel rho (Nat.le_trans (nfree_le rho n) hfu)
      (fun sigma hs hlow => sumQT_count P hP n g k fuel hfu Ds (done ++ [D]) (acc ++ [ct D sigma]) sigma
        (fun D' hD' => hD D' (List.Mem.tail D hD'))
        (fit_snoc k sigma D (ct D sigma) hlow (fun b hb => (Found.Pnp339.ct_eval b D sigma hb).symm) done acc
          (fit_mono k rho sigma hs done acc hf))
        (tv_snoc n _ (vars_of_pathV n _ (ct_in _ D (hD D (List.Mem.head Ds)) sigma)) acc hv)
        (fun u Ts hu hF hT => by
          rw [app_assoc'] at hF
          exact H u Ts (ext_trans _ _ _ hs hu) hF hT))

end Found.Pnp591

#print axioms Found.Pnp591.lpath_vars
#print axioms Found.Pnp591.vars_full
#print axioms Found.Pnp591.tSum_full
#print axioms Found.Pnp591.procN_count
#print axioms Found.Pnp591.sumQT_count
