/-
  T330 piece 555. found/Pnp555 -- the adaptive partial tree with its witness trees (route W,
  algorithmic side: on each leaf the computed list of small trees, one per DNF, from which the next
  level circuit is built).

  seqKT h k Ds acc rho is the adaptive tree of Pnp551 that also carries the list acc of witness
  trees: a skipped DNF adds its canonical tree at the current restriction, a grafted DNF adds, at
  each leaf sigma of its canonical tree, the constant leaf with the value of D on the default
  completion of sigma. Fit k Ds Ts sigma says that Ts lists, in order, trees of height at most k
  computing the DNFs of Ds on the region of sigma. If h Ts sigma computes P wherever Fit holds for
  all DNFs, the tree computes P (seqKT_eval).
    * Fit, seqKT;
    * app_nil', fit_mono, fit_snoc, seqKT_eval.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp554
import found.Pnp456

namespace Found.Pnp555

open Found.Pnp329 (Cons ext)
open Found.Pnp335 (Ext)
open Found.Pnp337 (DNF evalDNF)
open Found.Pnp339 (DT evalDT ct ct_eval)
open Found.Pnp422 (ht)
open Found.Pnp423 (graft ext_trans)
open Found.Pnp426 (cons_of_ext graft_path ct_det)
open Found.Pnp456 (app_assoc')
open Found.Pnp551 (stepK ble_le cons0)

/-- Ts lists trees of height at most k computing the DNFs of Ds, in order, on the region of sigma. -/
def Fit (k : Nat) : List DNF -> List DT -> (Nat -> Option Bool) -> Prop
  | [], [], _ => True
  | [], _ :: _, _ => False
  | _ :: _, [], _ => False
  | D :: Ds, T :: Ts, sigma =>
    ht T <= k /\ (forall a, Cons a sigma -> evalDNF a D = evalDT a T) /\ Fit k Ds Ts sigma

/-- The adaptive partial tree carrying its witness trees. -/
def seqKT (h : List DT -> (Nat -> Option Bool) -> DT) (k : Nat) : List DNF -> List DT -> (Nat -> Option Bool) -> DT
  | [], acc, rho => h acc rho
  | D :: Ds, acc, rho => stepK (Nat.ble (ht (ct D rho)) k) (seqKT h k Ds (acc ++ [ct D rho]) rho)
      (graft (fun s => seqKT h k Ds (acc ++ [.leaf (evalDNF (ext s) D)]) s) (ct D rho) rho)

theorem app_nil' {α : Type} : forall l : List α, l ++ [] = l
  | [] => rfl
  | x :: l => congrArg (List.cons x) (app_nil' l)

theorem fit_mono (k : Nat) (s u : Nat -> Option Bool) (he : Ext s u) :
    forall (Ds : List DNF) (Ts : List DT), Fit k Ds Ts s -> Fit k Ds Ts u
  | [], [], _ => True.intro
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: Ds, _ :: Ts, h =>
    ⟨h.1, fun a ha => h.2.1 a (cons_of_ext a s u he ha), fit_mono k s u he Ds Ts h.2.2⟩

theorem fit_snoc (k : Nat) (sigma : Nat -> Option Bool) (D : DNF) (T : DT) (h1 : ht T <= k)
    (h2 : forall a, Cons a sigma -> evalDNF a D = evalDT a T) :
    forall (Ds : List DNF) (Ts : List DT), Fit k Ds Ts sigma -> Fit k (Ds ++ [D]) (Ts ++ [T]) sigma
  | [], [], _ => ⟨h1, h2, True.intro⟩
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h
  | _ :: Ds, _ :: Ts, h => ⟨h.1, h.2.1, fit_snoc k sigma D T h1 h2 Ds Ts h.2.2⟩

/-- The tree with witnesses computes P when h does wherever the witnesses fit. -/
theorem seqKT_eval (P : (Nat -> Bool) -> Bool) (h : List DT -> (Nat -> Option Bool) -> DT) (k : Nat) :
    forall (Ds done : List DNF) (acc : List DT) (rho : Nat -> Option Bool), Fit k done acc rho ->
      (forall sigma Ts, Ext rho sigma -> Fit k (done ++ Ds) Ts sigma -> forall a, Cons a sigma ->
        evalDT a (h Ts sigma) = P a) ->
      forall a, Cons a rho -> evalDT a (seqKT h k Ds acc rho) = P a
  | [], done, acc, rho, hf, H, a, hc => by
    refine H rho acc (fun _ _ x => x) ?_ a hc
    rw [app_nil']
    exact hf
  | D :: Ds, done, acc, rho, hf, H, a, hc => by
    have H' : forall sigma Ts, Ext rho sigma -> Fit k ((done ++ [D]) ++ Ds) Ts sigma -> forall b, Cons b sigma ->
        evalDT b (h Ts sigma) = P b := by
      intro sigma Ts he hF b hb
      rw [app_assoc'] at hF
      exact H sigma Ts he hF b hb
    show evalDT a (stepK (Nat.ble (ht (ct D rho)) k) (seqKT h k Ds (acc ++ [ct D rho]) rho)
      (graft (fun s => seqKT h k Ds (acc ++ [.leaf (evalDNF (ext s) D)]) s) (ct D rho) rho)) = P a
    cases hb : Nat.ble (ht (ct D rho)) k with
    | true =>
      exact seqKT_eval P h k Ds (done ++ [D]) (acc ++ [ct D rho]) rho
        (fit_snoc k rho D (ct D rho) (ble_le _ _ hb) (fun b hb' => (ct_eval b D rho hb').symm) done acc hf)
        H' a hc
    | false =>
      have ⟨s, h1, h2, h3, h4⟩ := graft_path (fun s => seqKT h k Ds (acc ++ [.leaf (evalDNF (ext s) D)]) s)
        a (ct D rho) rho hc
      show evalDT a (graft (fun s => seqKT h k Ds (acc ++ [.leaf (evalDNF (ext s) D)]) s) (ct D rho) rho) = P a
      rw [h3]
      have hd := ct_det D rho s a h1 h4
      exact seqKT_eval P h k Ds (done ++ [D]) (acc ++ [.leaf (evalDNF (ext s) D)]) s
        (fit_snoc k s D (.leaf (evalDNF (ext s) D)) (Nat.zero_le k) (fun b hb' => hd b (ext s) hb' (cons0 s))
          done acc (fit_mono k rho s h1 done acc hf))
        (fun u Ts hu hF b hbb => H' u Ts (ext_trans _ _ _ h1 hu) hF b hbb) a h2

end Found.Pnp555

#print axioms Found.Pnp555.app_nil'
#print axioms Found.Pnp555.fit_mono
#print axioms Found.Pnp555.fit_snoc
#print axioms Found.Pnp555.seqKT_eval
