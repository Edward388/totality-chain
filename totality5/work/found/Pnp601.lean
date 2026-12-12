/-
  T330 piece 601. found/Pnp601 -- bounding the sum over the leaves of the IMP-style tree (route W,
  algorithmic side: the work of the counting algorithm is the sum of the work of the leaf calls).

  The sum over a tree is monotone in the leaf function on the leaves (tSum_mono) and linear in a
  constant factor (tSum_mul); the same holds for the rounds on one DNF (procN_mono, procN_mul, with
  the leaf condition of Pnp591.procN_count) and for the IMP-style tree (sumQT_mono, sumQT_const). So
  if every leaf call, wherever the witnesses fit, costs at most B, the sum is at most B times the
  number of leaves of the IMP-style tree (sumQT_le, by Pnp593.sumQT_one).
    * tS_st, tS_sf, tS_nn, tSum_mono, ldist, tSum_mul, procN_mono, procN_mul, sumQT_mono, sumQT_const,
      sumQT_le.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp593
import lib.Semi

namespace Found.Pnp601

open Found.Pnp327 (upd)
open Found.Pnp335 (Ext ext_refl)
open Found.Pnp337 (DNF)
open Found.Pnp339 (DT ct vs)
open Found.Pnp364 (fsts)
open Found.Pnp391 (ct_in)
open Found.Pnp422 (ht)
open Found.Pnp423 (ext_trans ext_upd)
open Found.Pnp446 (fullP)
open Found.Pnp456 (app_assoc')
open Found.Pnp506 (vars_of_pathV)
open Found.Pnp551 (ble_le)
open Found.Pnp555 (Fit fit_mono fit_snoc app_nil')
open Found.Pnp557 (tSum stepN TV tv_snoc)
open Found.Pnp571 (lpath)
open Found.Pnp572 (full seqQ)
open Found.Pnp573 (upd_self)
open Found.Pnp574 (nfree nfree_lt)
open Found.Pnp575 (full_node root_free ct_low)
open Found.Pnp576 (nfree_le)
open Found.Pnp591 (procN sumQT)
open Found.Pnp593 (tSum_congr procN_congr sumQT_one)

theorem tS_st (g : (Nat -> Option Bool) -> Nat) (rho : Nat -> Option Bool) (v : Nat) (l t : DT)
    (h : rho v = some true) : tSum g (.node v l t) rho = tSum g t rho := by
  show (match rho v with
    | some true => tSum g t rho
    | some false => tSum g l rho
    | none => tSum g l (upd rho v false) + tSum g t (upd rho v true)) = tSum g t rho
  rw [h]

theorem tS_sf (g : (Nat -> Option Bool) -> Nat) (rho : Nat -> Option Bool) (v : Nat) (l t : DT)
    (h : rho v = some false) : tSum g (.node v l t) rho = tSum g l rho := by
  show (match rho v with
    | some true => tSum g t rho
    | some false => tSum g l rho
    | none => tSum g l (upd rho v false) + tSum g t (upd rho v true)) = tSum g l rho
  rw [h]

theorem tS_nn (g : (Nat -> Option Bool) -> Nat) (rho : Nat -> Option Bool) (v : Nat) (l t : DT)
    (h : rho v = none) : tSum g (.node v l t) rho = tSum g l (upd rho v false) + tSum g t (upd rho v true) := by
  show (match rho v with
    | some true => tSum g t rho
    | some false => tSum g l rho
    | none => tSum g l (upd rho v false) + tSum g t (upd rho v true)) =
      tSum g l (upd rho v false) + tSum g t (upd rho v true)
  rw [h]

/-- The sum over a tree is monotone in the leaf function on the extensions. -/
theorem tSum_mono (g g' : (Nat -> Option Bool) -> Nat) : forall (T : DT) (rho : Nat -> Option Bool),
    (forall sigma, Ext rho sigma -> g sigma <= g' sigma) -> tSum g T rho <= tSum g' T rho
  | .leaf _, rho, H => H rho (ext_refl rho)
  | .node v l t, rho, H => by
    cases e : rho v with
    | some b =>
      cases b with
      | true => rw [tS_st g rho v l t e, tS_st g' rho v l t e]; exact tSum_mono g g' t rho H
      | false => rw [tS_sf g rho v l t e, tS_sf g' rho v l t e]; exact tSum_mono g g' l rho H
    | none =>
      rw [tS_nn g rho v l t e, tS_nn g' rho v l t e]
      exact Nat.add_le_add
        (tSum_mono g g' l _ (fun s hs => H s (ext_trans _ _ _ (ext_upd rho v false e) hs)))
        (tSum_mono g g' t _ (fun s hs => H s (ext_trans _ _ _ (ext_upd rho v true e) hs)))

theorem ldist (B x y : Nat) : B * x + B * y = B * (x + y) := by lib_nat

theorem tSum_mul (B : Nat) (g : (Nat -> Option Bool) -> Nat) : forall (T : DT) (rho : Nat -> Option Bool),
    tSum (fun r => B * g r) T rho = B * tSum g T rho
  | .leaf _, _ => rfl
  | .node v l t, rho => by
    cases e : rho v with
    | some b =>
      cases b with
      | true => rw [tS_st _ rho v l t e, tS_st g rho v l t e]; exact tSum_mul B g t rho
      | false => rw [tS_sf _ rho v l t e, tS_sf g rho v l t e]; exact tSum_mul B g l rho
    | none =>
      rw [tS_nn _ rho v l t e, tS_nn g rho v l t e, tSum_mul B g l, tSum_mul B g t, ldist]

/-- The rounds on one DNF are monotone in the continuation where the DNF is small. -/
theorem procN_mono (k : Nat) (D : DNF) (n : Nat) (hD : forall t, t ∈ D -> forall u, u ∈ vs t -> u < n)
    (c c' : (Nat -> Option Bool) -> Nat) : forall (f : Nat) (rho : Nat -> Option Bool), nfree rho n <= f ->
      (forall sigma, Ext rho sigma -> ht (ct D sigma) <= k -> c sigma <= c' sigma) ->
      procN k D c f rho <= procN k D c' f rho
  | 0, rho, hf, H => by
    have h0 : nfree rho n = 0 := Nat.le_antisymm hf (Nat.zero_le _)
    exact H rho (ext_refl rho) (ct_low D n k hD rho h0)
  | f + 1, rho, hf, H => by
    show stepN (Nat.ble (ht (ct D rho)) k) (c rho)
        (tSum (fun r => procN k D c f r) (full (fsts (lpath (ct D rho)))) rho) <=
      stepN (Nat.ble (ht (ct D rho)) k) (c' rho)
        (tSum (fun r => procN k D c' f r) (full (fsts (lpath (ct D rho)))) rho)
    cases hb : Nat.ble (ht (ct D rho)) k with
    | true => exact H rho (ext_refl rho) (ble_le _ _ hb)
    | false =>
      show tSum (fun r => procN k D c f r) (full (fsts (lpath (ct D rho)))) rho <=
        tSum (fun r => procN k D c' f r) (full (fsts (lpath (ct D rho)))) rho
      cases e : ct D rho with
      | leaf _ =>
        rw [e] at hb
        exact Bool.noConfusion hb
      | node v l r =>
        obtain ⟨hv, hvn⟩ := root_free D n hD rho v l r e
        obtain ⟨X, hX⟩ := full_node v l r
        rw [hX, tS_nn _ rho v X X hv, tS_nn (fun r => procN k D c' f r) rho v X X hv]
        have key : forall b : Bool, tSum (fun r => procN k D c f r) X (upd rho v b) <=
            tSum (fun r => procN k D c' f r) X (upd rho v b) := fun b =>
          tSum_mono _ _ X (upd rho v b) (fun sigma hs => by
            have he : Ext rho sigma := ext_trans _ _ _ (ext_upd rho v b hv) hs
            have hsv : sigma v = some b := hs v b (upd_self rho v b)
            have hlt := nfree_lt rho sigma he v b hv hsv n hvn
            exact procN_mono k D n hD c c' f sigma (Nat.le_of_succ_le_succ (Nat.le_trans hlt hf))
              (fun u hu hk => H u (ext_trans _ _ _ he hu) hk))
        exact Nat.add_le_add (key false) (key true)

theorem procN_mul (k : Nat) (D : DNF) (B : Nat) (c : (Nat -> Option Bool) -> Nat) :
    forall (f : Nat) (rho : Nat -> Option Bool), procN k D (fun r => B * c r) f rho = B * procN k D c f rho
  | 0, _ => rfl
  | f + 1, rho => by
    show stepN (Nat.ble (ht (ct D rho)) k) (B * c rho)
        (tSum (fun r => procN k D (fun r => B * c r) f r) (full (fsts (lpath (ct D rho)))) rho) =
      B * stepN (Nat.ble (ht (ct D rho)) k) (c rho)
        (tSum (fun r => procN k D c f r) (full (fsts (lpath (ct D rho)))) rho)
    rw [tSum_congr _ (fun r => B * procN k D c f r) (fun r => procN_mul k D B c f r), tSum_mul]
    cases Nat.ble (ht (ct D rho)) k with
    | true => rfl
    | false => rfl

/-- The sum over the IMP-style tree is monotone in the leaf calls where the witnesses fit. -/
theorem sumQT_mono (g g' : List DT -> (Nat -> Option Bool) -> Nat) (n k fuel : Nat) (hfu : n <= fuel) :
    forall (Ds done : List DNF) (acc : List DT) (rho : Nat -> Option Bool),
      (forall D, D ∈ Ds -> forall t, t ∈ D -> forall u, u ∈ vs t -> u < n) -> Fit k done acc rho -> TV n acc ->
      (forall sigma Ts, Ext rho sigma -> Fit k (done ++ Ds) Ts sigma -> TV n Ts -> g Ts sigma <= g' Ts sigma) ->
      sumQT g k fuel Ds acc rho <= sumQT g' k fuel Ds acc rho
  | [], done, acc, rho, _, hf, hv, H => by
    refine H rho acc (ext_refl rho) ?_ hv
    rw [app_nil']
    exact hf
  | D :: Ds, done, acc, rho, hD, hf, hv, H =>
    procN_mono k D n (hD D (List.Mem.head Ds)) (fun r => sumQT g k fuel Ds (acc ++ [ct D r]) r)
      (fun r => sumQT g' k fuel Ds (acc ++ [ct D r]) r) fuel rho (Nat.le_trans (nfree_le rho n) hfu)
      (fun sigma hs hlow => sumQT_mono g g' n k fuel hfu Ds (done ++ [D]) (acc ++ [ct D sigma]) sigma
        (fun D' hD' => hD D' (List.Mem.tail D hD'))
        (fit_snoc k sigma D (ct D sigma) hlow (fun b hb => (Found.Pnp339.ct_eval b D sigma hb).symm) done acc
          (fit_mono k rho sigma hs done acc hf))
        (tv_snoc n _ (vars_of_pathV n _ (ct_in _ D (hD D (List.Mem.head Ds)) sigma)) acc hv)
        (fun u Ts hu hF hT => by
          rw [app_assoc'] at hF
          exact H u Ts (ext_trans _ _ _ hs hu) hF hT))

/-- A constant leaf call B gives B times the number of leaves. -/
theorem sumQT_const (B k fuel : Nat) : forall (Ds : List DNF) (acc : List DT) (rho : Nat -> Option Bool),
    sumQT (fun _ _ => B) k fuel Ds acc rho = B * sumQT (fun _ _ => 1) k fuel Ds acc rho
  | [], _, _ => (Nat.mul_one B).symm
  | D :: Ds, acc, rho => by
    show procN k D (fun r => sumQT (fun _ _ => B) k fuel Ds (acc ++ [ct D r]) r) fuel rho =
      B * procN k D (fun r => sumQT (fun _ _ => 1) k fuel Ds (acc ++ [ct D r]) r) fuel rho
    rw [procN_congr k D _ (fun r => B * sumQT (fun _ _ => 1) k fuel Ds (acc ++ [ct D r]) r)
      (fun r => sumQT_const B k fuel Ds (acc ++ [ct D r]) r), procN_mul]

/-- Leaf calls of cost at most B: the sum is at most B times the leaves of the IMP-style tree. -/
theorem sumQT_le (g : List DT -> (Nat -> Option Bool) -> Nat) (n k fuel B : Nat) (hfu : n <= fuel)
    (Ds : List DNF) (rho : Nat -> Option Bool) (hD : forall D, D ∈ Ds -> forall t, t ∈ D -> forall u, u ∈ vs t -> u < n)
    (H : forall sigma Ts, Ext rho sigma -> Fit k Ds Ts sigma -> TV n Ts -> g Ts sigma <= B) :
    sumQT g k fuel Ds [] rho <= B * (fullP (seqQ (fun _ => DT.leaf false) k fuel Ds rho)).length := by
  rw [← sumQT_one k fuel Ds [] rho, ← sumQT_const B k fuel Ds [] rho]
  exact sumQT_mono g (fun _ _ => B) n k fuel hfu Ds [] [] rho hD True.intro True.intro
    (fun sigma Ts hs hF hT => H sigma Ts hs hF hT)

end Found.Pnp601

#print axioms Found.Pnp601.tS_st
#print axioms Found.Pnp601.tS_sf
#print axioms Found.Pnp601.tS_nn
#print axioms Found.Pnp601.tSum_mono
#print axioms Found.Pnp601.ldist
#print axioms Found.Pnp601.tSum_mul
#print axioms Found.Pnp601.procN_mono
#print axioms Found.Pnp601.procN_mul
#print axioms Found.Pnp601.sumQT_mono
#print axioms Found.Pnp601.sumQT_const
#print axioms Found.Pnp601.sumQT_le
