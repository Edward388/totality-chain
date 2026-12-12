/-
  T330 piece 451. found/Pnp451 -- every assignment lies in a region of the switching algorithm, and
  on each region every DNF is a width-k DNF or a constant (route W, algorithmic side: Impagliazzo,
  Matthews and Paturi 2012, Lemma 3.3).

  An assignment a follows one root-to-leaf path fp a T of a decision tree (fp_full, fp_agrees); if a
  satisfies a long term of T (a path truncated after k queries, Pnp444.longT) then that path is
  longer than k (long_fp). InReg k Ds rho a (p, mask) says that a lies in the region (p, mask):
  for each DNF in turn, either it is untargeted and a satisfies no long term of its canonical tree,
  or it is targeted along a full path q longer than k that a agrees with. Every assignment
  consistent with rho lies in some region of regs k Ds rho (cover). On an untargeted DNF the
  assignment gives D the value of the width-k DNF of the short 1-paths (eval_un, from Pnp444 and
  the canonical tree Pnp339.ct_eval); on a targeted DNF it gives D the label of the leaf of q
  (eval_tg).
    * fp, fp_full, fp_agrees, cons_updL, long_fp, mem_filtB_of, mem_bindL_of, follows_eval, InReg;
    * cover, eval_un, eval_tg.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp450

namespace Found.Pnp451

open Found.Pnp329 (Cons cons_upd)
open Found.Pnp337 (DNF evalDNF)
open Found.Pnp339 (DT evalDT ct ct_eval)
open Found.Pnp341 (Follows Agrees)
open Found.Pnp344 (updL)
open Found.Pnp362 (mem_app_l mem_app_r)
open Found.Pnp368 (mem_map')
open Found.Pnp373 (filtB)
open Found.Pnp375 (evalDNF_app evalDNF_cons)
open Found.Pnp444 (longT shortT short_eval)
open Found.Pnp446 (fullP longF bindL regs)

/-- The root-to-leaf path that a follows. -/
def fp (a : Nat -> Bool) : DT -> List (Nat × Bool)
  | .leaf _ => []
  | .node v l r => match a v with
    | true => (v, true) :: fp a r
    | false => (v, false) :: fp a l

theorem fp_full (a : Nat -> Bool) : forall T : DT, fp a T ∈ fullP T
  | .leaf _ => List.Mem.head _
  | .node v l r => by
    show (match a v with
      | true => (v, true) :: fp a r
      | false => (v, false) :: fp a l) ∈ (fullP l).map (List.cons (v, false)) ++ (fullP r).map (List.cons (v, true))
    cases a v with
    | true => exact mem_app_r _ _ (mem_map' (List.cons (v, true)) _ _ (fp_full a r))
    | false => exact mem_app_l _ _ (mem_map' (List.cons (v, false)) _ _ (fp_full a l))

theorem fp_agrees (a : Nat -> Bool) : forall T : DT, Agrees a (fp a T)
  | .leaf _ => True.intro
  | .node v l r => by
    show Agrees a (match a v with
      | true => (v, true) :: fp a r
      | false => (v, false) :: fp a l)
    cases e : a v with
    | true => exact And.intro e (fp_agrees a r)
    | false => exact And.intro e (fp_agrees a l)

theorem cons_updL (a : Nat -> Bool) : forall (q : List (Nat × Bool)) (rho : Nat -> Option Bool),
    Cons a rho -> Agrees a q -> Cons a (updL rho q)
  | [], _, hc, _ => hc
  | (w, b) :: q, rho, hc, hq => cons_updL a q (Found.Pnp327.upd rho w b) (cons_upd a rho w b hc hq.1) hq.2

theorem long_fp (a : Nat -> Bool) : forall (k : Nat) (T : DT), evalDNF a (longT k T) = true -> k < (fp a T).length
  | _, .leaf _, h => by cases h
  | 0, .node v l r, _ => by
    show 0 < (match a v with
      | true => (v, true) :: fp a r
      | false => (v, false) :: fp a l).length
    cases a v with
    | true => exact Nat.succ_le_succ (Nat.zero_le _)
    | false => exact Nat.succ_le_succ (Nat.zero_le _)
  | k + 1, .node v l r, h => by
    have h' : evalDNF a ((longT k l).map (List.cons (false, v)) ++ (longT k r).map (List.cons (true, v))) = true := h
    rw [evalDNF_app, evalDNF_cons, evalDNF_cons] at h'
    have h2 : ((!(a v)) && evalDNF a (longT k l) || (a v && evalDNF a (longT k r))) = true := h'
    show k + 1 < (match a v with
      | true => (v, true) :: fp a r
      | false => (v, false) :: fp a l).length
    cases e : a v with
    | true =>
      rw [e] at h2
      have hr : evalDNF a (longT k r) = true := h2
      exact Nat.succ_lt_succ (long_fp a k r hr)
    | false =>
      rw [e] at h2
      have hl : evalDNF a (longT k l) = true := by
        cases e2 : evalDNF a (longT k l) with
        | true => rfl
        | false => rw [e2] at h2; cases h2
      exact Nat.succ_lt_succ (long_fp a k l hl)

theorem mem_filtB_of {α : Type} (g : α -> Bool) (x : α) : forall L : List α, x ∈ L -> g x = true -> x ∈ filtB g L
  | [], h, _ => nomatch h
  | y :: L, h, hg => by
    show x ∈ (match g y with
      | true => y :: filtB g L
      | false => filtB g L)
    cases Found.Pnp115.mem_cons_cases h with
    | inl e =>
      rw [← e, hg]
      exact List.Mem.head _
    | inr h' =>
      cases g y with
      | true => exact List.Mem.tail y (mem_filtB_of g x L h' hg)
      | false => exact mem_filtB_of g x L h' hg

theorem mem_bindL_of {α β : Type} (f : α -> List β) (x : α) (y : β) (hy : y ∈ f x) :
    forall l : List α, x ∈ l -> y ∈ bindL l f
  | [], h => nomatch h
  | z :: l, h => by
    show y ∈ f z ++ bindL l f
    cases Found.Pnp115.mem_cons_cases h with
    | inl e => rw [← e]; exact mem_app_l _ _ hy
    | inr h' => exact mem_app_r _ _ (mem_bindL_of f x y hy l h')

theorem follows_eval (a : Nat -> Bool) (c : Bool) : forall (q : List (Nat × Bool)) (T : DT),
    Follows q T (.leaf c) -> Agrees a q -> evalDT a T = c
  | [], T, h, _ => by
    have e : DT.leaf c = T := h
    rw [← e]; rfl
  | _ :: _, .leaf _, h, _ => False.elim h
  | (w, b) :: q, .node v l r, h, ha => by
    obtain ⟨ew, h'⟩ := h
    have hb : a w = b := ha.1
    rw [ew] at hb
    show (match a v with
      | true => evalDT a r
      | false => evalDT a l) = c
    rw [hb]
    cases b with
    | true => exact follows_eval a c q r h' ha.2
    | false => exact follows_eval a c q l h' ha.2

/-- The assignment a lies in the region pm. -/
def InReg (k : Nat) (a : Nat -> Bool) : List DNF -> (Nat -> Option Bool) -> List (Nat × Bool) × List Bool -> Prop
  | [], _, pm => pm = ([], [])
  | D :: Ds, rho, pm =>
    (Exists fun pm' : List (Nat × Bool) × List Bool => pm = (pm'.1, false :: pm'.2) /\
      evalDNF a (longT k (ct D rho)) = false /\ InReg k a Ds rho pm') \/
    (Exists fun q : List (Nat × Bool) => Exists fun pm' : List (Nat × Bool) × List Bool =>
      q ∈ longF k (ct D rho) /\ Agrees a q /\ pm = (q ++ pm'.1, true :: pm'.2) /\ InReg k a Ds (updL rho q) pm')

/-- Every assignment consistent with rho lies in a region. -/
theorem cover (k : Nat) (a : Nat -> Bool) : forall (Ds : List DNF) (rho : Nat -> Option Bool), Cons a rho ->
    Exists fun pm => pm ∈ regs k Ds rho /\ InReg k a Ds rho pm
  | [], _, _ => ⟨([], []), List.Mem.head _, rfl⟩
  | D :: Ds, rho, hc => by
    cases e : evalDNF a (longT k (ct D rho)) with
    | false =>
      obtain ⟨pm', hm', hin'⟩ := cover k a Ds rho hc
      refine ⟨(pm'.1, false :: pm'.2), ?_, Or.inl ⟨pm', rfl, e, hin'⟩⟩
      exact mem_app_l _ _ (mem_map' (fun pm => (pm.1, false :: pm.2)) _ pm' hm')
    | true =>
      have hq : fp a (ct D rho) ∈ longF k (ct D rho) :=
        mem_filtB_of _ _ _ (fp_full a (ct D rho)) (Nat.ble_eq_true_of_le (long_fp a k (ct D rho) e))
      obtain ⟨pm', hm', hin'⟩ := cover k a Ds (updL rho (fp a (ct D rho)))
        (cons_updL a (fp a (ct D rho)) rho hc (fp_agrees a (ct D rho)))
      refine ⟨(fp a (ct D rho) ++ pm'.1, true :: pm'.2), ?_,
        Or.inr ⟨fp a (ct D rho), pm', hq, fp_agrees a (ct D rho), rfl, hin'⟩⟩
      exact mem_app_r _ _ (mem_bindL_of _ (fp a (ct D rho)) _
        (mem_map' (fun pm => (fp a (ct D rho) ++ pm.1, true :: pm.2)) _ pm' hm') _ hq)

/-- An untargeted DNF is its width-k DNF of short 1-paths on the region. -/
theorem eval_un (k : Nat) (a : Nat -> Bool) (D : DNF) (rho : Nat -> Option Bool) (hc : Cons a rho)
    (h : evalDNF a (longT k (ct D rho)) = false) : evalDNF a D = evalDNF a (shortT true k (ct D rho)) := by
  rw [short_eval a k (ct D rho) h, ct_eval a D rho hc]

/-- A targeted DNF is constant on the region: the label of the leaf of its path. -/
theorem eval_tg (a : Nat -> Bool) (D : DNF) (rho : Nat -> Option Bool) (hc : Cons a rho) (q : List (Nat × Bool))
    (c : Bool) (hf : Follows q (ct D rho) (.leaf c)) (ha : Agrees a q) : evalDNF a D = c := by
  rw [← ct_eval a D rho hc]
  exact follows_eval a c q (ct D rho) hf ha

end Found.Pnp451

#print axioms Found.Pnp451.fp_full
#print axioms Found.Pnp451.fp_agrees
#print axioms Found.Pnp451.cons_updL
#print axioms Found.Pnp451.long_fp
#print axioms Found.Pnp451.mem_filtB_of
#print axioms Found.Pnp451.mem_bindL_of
#print axioms Found.Pnp451.follows_eval
#print axioms Found.Pnp451.cover
#print axioms Found.Pnp451.eval_un
#print axioms Found.Pnp451.eval_tg
