/-
  T330 piece 557. found/Pnp557 -- counting by sums over the leaves of a tree (route W, algorithmic
  side: the counting algorithm on the adaptive tree, where each leaf calls the next level).

  tSum g T rho walks T below rho like Pnp423.graft and adds g sigma over the leaves sigma it
  reaches. If g sigma is the completion count of P wherever T is constant on the region of sigma,
  the sum is the completion count of rho (tSum_count, by Pnp335.cmp_split at the free queried
  variables). sumKT is the sum over the leaves of the adaptive tree with witnesses (Pnp555.seqKT):
  at a leaf with witness list Ts it calls g Ts sigma. If g Ts sigma counts P wherever the witnesses
  fit, sumKT counts P (sumKT_count).
    * tSum, stepN, sumKT;
    * TV, tv_snoc, tv_mem, cons_val, tSum_count, sumKT_count.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp556

namespace Found.Pnp557

open Found.Pnp327 (upd upd_same)
open Found.Pnp329 (Cons ext)
open Found.Pnp335 (Ext Resp cmp ext_of_upd cmp_split)
open Found.Pnp337 (DNF evalDNF)
open Found.Pnp339 (DT evalDT ct ct_eval vs)
open Found.Pnp391 (ct_in)
open Found.Pnp422 (VarsDT ht eval_t eval_f)
open Found.Pnp423 (ext_trans)
open Found.Pnp426 (ct_det)
open Found.Pnp506 (vars_of_pathV)
open Found.Pnp551 (ble_le cons0)
open Found.Pnp555 (Fit fit_mono fit_snoc app_nil')
open Found.Pnp456 (app_assoc')

/-- The sum of g over the leaves of T reached below rho. -/
def tSum (g : (Nat -> Option Bool) -> Nat) : DT -> (Nat -> Option Bool) -> Nat
  | .leaf _, rho => g rho
  | .node v l t, rho => match rho v with
    | some true => tSum g t rho
    | some false => tSum g l rho
    | none => tSum g l (upd rho v false) + tSum g t (upd rho v true)

def stepN (c : Bool) (A B : Nat) : Nat :=
  match c with
  | true => A
  | false => B

/-- The sum over the leaves of the adaptive tree with witnesses. -/
def sumKT (g : List DT -> (Nat -> Option Bool) -> Nat) (k : Nat) : List DNF -> List DT -> (Nat -> Option Bool) -> Nat
  | [], acc, rho => g acc rho
  | D :: Ds, acc, rho => stepN (Nat.ble (ht (ct D rho)) k) (sumKT g k Ds (acc ++ [ct D rho]) rho)
      (tSum (fun s => sumKT g k Ds (acc ++ [.leaf (evalDNF (ext s) D)]) s) (ct D rho) rho)

/-- Every tree of the list queries only variables below n. -/
def TV (n : Nat) : List DT -> Prop
  | [] => True
  | T :: Ts => VarsDT n T /\ TV n Ts

theorem tv_snoc (n : Nat) (T : DT) (hT : VarsDT n T) : forall Ts : List DT, TV n Ts -> TV n (Ts ++ [T])
  | [], _ => ⟨hT, True.intro⟩
  | _ :: Ts, h => ⟨h.1, tv_snoc n T hT Ts h.2⟩

theorem tv_mem (n : Nat) : forall (Ts : List DT) (T : DT), TV n Ts -> T ∈ Ts -> VarsDT n T
  | [], _, _, hm => nomatch hm
  | _ :: Ts, T, h, hm => by
    cases hm with
    | head => exact h.1
    | tail _ h' => exact tv_mem n Ts T h.2 h'

theorem cons_val (a : Nat -> Bool) (sigma : Nat -> Option Bool) (v : Nat) (b : Bool) (hc : Cons a sigma)
    (h : sigma v = some b) : a v = b := hc v b h

/-- Summing completion counts over the leaves of T gives the completion count. -/
theorem tSum_count (P : (Nat -> Bool) -> Bool) (hP : Resp P) (n : Nat) (g : (Nat -> Option Bool) -> Nat) :
    forall (T : DT) (rho : Nat -> Option Bool), VarsDT n T ->
      (forall sigma, Ext rho sigma -> (forall a, Cons a sigma -> evalDT a T = evalDT (ext sigma) T) ->
        g sigma = cmp P n sigma) ->
      tSum g T rho = cmp P n rho
  | .leaf _, rho, _, H => H rho (fun _ _ x => x) (fun _ _ => rfl)
  | .node v l t, rho, hv, H => by
    cases e : rho v with
    | some b =>
      cases b with
      | true =>
        have g1 : tSum g (.node v l t) rho = tSum g t rho := by
          show (match rho v with
            | some true => tSum g t rho
            | some false => tSum g l rho
            | none => tSum g l (upd rho v false) + tSum g t (upd rho v true)) = _
          rw [e]
        rw [g1]
        refine tSum_count P hP n g t rho hv.2.2 (fun s hs hk => H s hs ?_)
        intro a ha
        have hsv : s v = some true := hs v true e
        rw [eval_t a v l t (cons_val a s v true ha hsv), eval_t (ext s) v l t (cons_val (ext s) s v true (cons0 s) hsv)]
        exact hk a ha
      | false =>
        have g1 : tSum g (.node v l t) rho = tSum g l rho := by
          show (match rho v with
            | some true => tSum g t rho
            | some false => tSum g l rho
            | none => tSum g l (upd rho v false) + tSum g t (upd rho v true)) = _
          rw [e]
        rw [g1]
        refine tSum_count P hP n g l rho hv.2.1 (fun s hs hk => H s hs ?_)
        intro a ha
        have hsv : s v = some false := hs v false e
        rw [eval_f a v l t (cons_val a s v false ha hsv), eval_f (ext s) v l t (cons_val (ext s) s v false (cons0 s) hsv)]
        exact hk a ha
    | none =>
      have g1 : tSum g (.node v l t) rho = tSum g l (upd rho v false) + tSum g t (upd rho v true) := by
        show (match rho v with
          | some true => tSum g t rho
          | some false => tSum g l rho
          | none => tSum g l (upd rho v false) + tSum g t (upd rho v true)) = _
        rw [e]
      have hl : tSum g l (upd rho v false) = cmp P n (upd rho v false) := by
        refine tSum_count P hP n g l (upd rho v false) hv.2.1 (fun s hs hk => H s (ext_of_upd rho s v false e hs) ?_)
        intro a ha
        have hsv : s v = some false := hs v false (upd_same rho v false)
        rw [eval_f a v l t (cons_val a s v false ha hsv), eval_f (ext s) v l t (cons_val (ext s) s v false (cons0 s) hsv)]
        exact hk a ha
      have ht' : tSum g t (upd rho v true) = cmp P n (upd rho v true) := by
        refine tSum_count P hP n g t (upd rho v true) hv.2.2 (fun s hs hk => H s (ext_of_upd rho s v true e hs) ?_)
        intro a ha
        have hsv : s v = some true := hs v true (upd_same rho v true)
        rw [eval_t a v l t (cons_val a s v true ha hsv), eval_t (ext s) v l t (cons_val (ext s) s v true (cons0 s) hsv)]
        exact hk a ha
      rw [g1, hl, ht', cmp_split P hP n rho v e hv.1]
      exact Nat.add_comm _ _

/-- The sum over the adaptive tree counts P when the leaf calls count P wherever the witnesses fit. -/
theorem sumKT_count (P : (Nat -> Bool) -> Bool) (hP : Resp P) (n : Nat) (g : List DT -> (Nat -> Option Bool) -> Nat)
    (k : Nat) : forall (Ds done : List DNF) (acc : List DT) (rho : Nat -> Option Bool),
      (forall D, D ∈ Ds -> forall t, t ∈ D -> forall u, u ∈ vs t -> u < n) -> Fit k done acc rho -> TV n acc ->
      (forall sigma Ts, Ext rho sigma -> Fit k (done ++ Ds) Ts sigma -> TV n Ts -> g Ts sigma = cmp P n sigma) ->
      sumKT g k Ds acc rho = cmp P n rho
  | [], done, acc, rho, _, hf, hv, H => by
    refine H rho acc (fun _ _ x => x) ?_ hv
    rw [app_nil']
    exact hf
  | D :: Ds, done, acc, rho, hD, hf, hv, H => by
    have hD' : forall D', D' ∈ Ds -> forall t, t ∈ D' -> forall u, u ∈ vs t -> u < n :=
      fun D' h' => hD D' (List.Mem.tail _ h')
    have H' : forall sigma Ts, Ext rho sigma -> Fit k ((done ++ [D]) ++ Ds) Ts sigma -> TV n Ts ->
        g Ts sigma = cmp P n sigma := by
      intro sigma Ts he hF hT
      rw [app_assoc'] at hF
      exact H sigma Ts he hF hT
    show stepN (Nat.ble (ht (ct D rho)) k) (sumKT g k Ds (acc ++ [ct D rho]) rho)
      (tSum (fun s => sumKT g k Ds (acc ++ [.leaf (evalDNF (ext s) D)]) s) (ct D rho) rho) = cmp P n rho
    cases hb : Nat.ble (ht (ct D rho)) k with
    | true =>
      exact sumKT_count P hP n g k Ds (done ++ [D]) (acc ++ [ct D rho]) rho hD'
        (fit_snoc k rho D (ct D rho) (ble_le _ _ hb) (fun b hb' => (ct_eval b D rho hb').symm) done acc hf)
        (tv_snoc n _ (vars_of_pathV n _ (ct_in _ D (hD D (List.Mem.head _)) rho)) acc hv) H'
    | false =>
      refine tSum_count P hP n _ (ct D rho) rho
        (vars_of_pathV n _ (ct_in _ D (hD D (List.Mem.head _)) rho)) (fun s hs hk => ?_)
      have hd := ct_det D rho s (ext s) hs hk
      exact sumKT_count P hP n g k Ds (done ++ [D]) (acc ++ [.leaf (evalDNF (ext s) D)]) s hD'
        (fit_snoc k s D (.leaf (evalDNF (ext s) D)) (Nat.zero_le k) (fun b hb' => hd b (ext s) hb' (cons0 s))
          done acc (fit_mono k rho s hs done acc hf))
        (tv_snoc n (.leaf (evalDNF (ext s) D)) True.intro acc hv)
        (fun u Ts hu hF hT => H' u Ts (ext_trans _ _ _ hs hu) hF hT)

end Found.Pnp557

#print axioms Found.Pnp557.tv_snoc
#print axioms Found.Pnp557.tv_mem
#print axioms Found.Pnp557.cons_val
#print axioms Found.Pnp557.tSum_count
#print axioms Found.Pnp557.sumKT_count
