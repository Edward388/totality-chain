/-
  T333 piece Mot77. found/Mot77 -- the resultant system for several polynomials in one variable:
  over an algebraically closed field, with f of length m + 2 and top coefficient /= 0 and
  g_0, ..., g_k of length n + 1, the polynomials f, g_0, ..., g_k have a common root iff
  Res_x(f, g_0 + t g_1 + ... + t^k g_k) = 0 for every t.

  Forward: at a common root every combination vanishes (ev_comb, comb_root) and Mot53 res_root
  applies. Backward: Mot70 common_root for each t (the combination keeps length n + 1, comb_len),
  then Mot76 multi_elim.
    * len_add, comb_len, comb_root, multi_iff.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Mot76

namespace Found.Mot77

open DetChain (add_zero' mul_zero)
open Found.Mot1 (Fld)
open Found.Mot53 (evalU res res_root)
open Found.Mot57 (coef)
open Found.Mot58 (addR scal)
open Found.Mot70 (common_root)
open Found.Mot76 (comb ev_comb multi_elim)

section
variable {R : Type} (F : Fld R)

theorem len_add : forall (p q : List R), p.length = q.length -> (addR F.toCRing p q).length = p.length
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | _ :: p, _ :: q, h => congrArg Nat.succ (len_add p q (Nat.succ.inj h))

theorem comb_len (t : R) (n : Nat) : forall (g : List R) (gs : List (List R)), g.length = n + 1 ->
    (forall h, h ∈ gs -> h.length = n + 1) -> (comb F t (g :: gs)).length = n + 1
  | g, [], hg, _ => by
    cases g with
    | nil => exact nomatch hg
    | cons c g => exact hg
  | g, g' :: gs, hg, hgs => by
    have ih := comb_len t n g' gs (hgs g' (List.Mem.head _)) (fun h hh => hgs h (List.Mem.tail _ hh))
    show (addR F.toCRing g (scal F.toCRing t (comb F t (g' :: gs)))).length = n + 1
    have hs : (scal F.toCRing t (comb F t (g' :: gs))).length = n + 1 := (DetN.len_map' _ _).trans ih
    exact (len_add F g _ (hg.trans hs.symm)).trans hg

theorem comb_root (a t : R) : forall gs : List (List R), (forall g, g ∈ gs -> evalU F.toCRing a g = F.zero) ->
    evalU F.toCRing a (comb F t gs) = F.zero
  | [], _ => rfl
  | g :: gs, h => by
    rw [ev_comb]
    show F.add (evalU F.toCRing a g) (F.mul t (evalU F.toCRing t (gs.map (evalU F.toCRing a)))) = F.zero
    rw [<- ev_comb, comb_root a t gs (fun g' hg' => h g' (List.Mem.tail _ hg')), h g (List.Mem.head _),
      mul_zero, add_zero']

/-- The resultant system of several polynomials. -/
theorem multi_iff (closed : forall (h : List R) (k : Nat), (coef F.toCRing h (k + 1) = F.zero -> False) ->
      Exists fun a => evalU F.toCRing a h = F.zero)
    (f : List R) (n m : Nat) (hf : f.length = m + 2) (hc : coef F.toCRing f (m + 1) = F.zero -> False)
    (g : List R) (gs : List (List R)) (hg : g.length = n + 1) (hgs : forall h, h ∈ gs -> h.length = n + 1) :
    (Exists fun a => evalU F.toCRing a f = F.zero /\ forall h, h ∈ g :: gs -> evalU F.toCRing a h = F.zero) <->
      forall t, res F.toCRing f (comb F t (g :: gs)) n (n + (m + 1)) = F.zero :=
  ⟨fun ⟨a, ha, hall⟩ t => res_root F a f _ n m hf (comb_len F t n g gs hg hgs) ha (comb_root F a t _ hall),
   fun H => multi_elim F closed f (m + 1) hf hc (g :: gs) (fun t =>
     common_root F closed f _ n m hf hc (comb_len F t n g gs hg hgs) (H t))⟩

end

end Found.Mot77

#print axioms Found.Mot77.len_add
#print axioms Found.Mot77.comb_len
#print axioms Found.Mot77.comb_root
#print axioms Found.Mot77.multi_iff
