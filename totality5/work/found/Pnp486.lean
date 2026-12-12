/-
  T330 piece 486. found/Pnp486 -- the region test as a fixed formula (route W, algorithmic side:
  Impagliazzo, Matthews and Paturi 2012, Section 3: a region is given by the literals of its path
  and, for each untargeted DNF, the absence of a long path in its canonical tree).

  cut T p follows p down the tree T to a leaf and splits p into that full path and the rest; on a
  full path q of T, cut T (q ++ p) = (q, p) (cut_full). For a region (p, m) listed in regs k Ds rho,
  an assignment a lies in it exactly when a agrees with the literals of p and, for each DNF marked
  untargeted, a has no long path in its canonical tree under the restriction fixed by the earlier
  segments of p (reg_iff, with agB and regF). For a choice x of a star set and an assignment
  consistent with x, the region test regT of Pnp483 is this formula (regT_eq).
    * cut, agB, regF;
    * pext, cut_full, agB_app, agB_of, agrees_of, and3, and4, and5, reg_iff, regT_eq.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp485
import found.Pnp329
import found.Pnp337
import found.Pnp339
import found.Pnp341
import found.Pnp344
import found.Pnp362
import found.Pnp365
import found.Pnp369
import found.Pnp373
import found.Pnp444
import found.Pnp446
import found.Pnp451
import found.Pnp452
import found.Pnp469
import found.Pnp471
import found.Pnp472
import found.Pnp479
import found.Pnp480
import found.Pnp481
import found.Pnp483

namespace Found.Pnp486

open Found.Pnp329 (Cons)
open Found.Pnp337 (DNF evalDNF)
open Found.Pnp339 (DT ct)
open Found.Pnp341 (Agrees)
open Found.Pnp344 (updL)
open Found.Pnp362 (mem_app_inv)
open Found.Pnp365 (get)
open Found.Pnp369 (mem_map_inv)
open Found.Pnp373 (mem_filtB)
open Found.Pnp444 (longT)
open Found.Pnp446 (fullP longF regs mem_bindL)
open Found.Pnp451 (InReg)
open Found.Pnp452 (reg_unique)
open Found.Pnp469 (Choice)
open Found.Pnp471 (UM)
open Found.Pnp472 (grp mem_grp)
open Found.Pnp479 (pmOf pmOf_in eqTR_refl)
open Found.Pnp480 (beqB)
open Found.Pnp481 (and_true' beqB_eq beqB_refl)
open Found.Pnp483 (regT bool_ext)
open Found.Pnp485 (inReg_of_regT)

/-- Follow p down T to a leaf: the full path and the rest. -/
def cut : DT -> List (Nat × Bool) -> List (Nat × Bool) × List (Nat × Bool)
  | .leaf _, p => ([], p)
  | .node _ _ _, [] => ([], [])
  | .node _ l _, (w, false) :: p => ((w, false) :: (cut l p).1, (cut l p).2)
  | .node _ _ r, (w, true) :: p => ((w, true) :: (cut r p).1, (cut r p).2)

/-- The assignment agrees with the literals. -/
def agB (a : Nat -> Bool) : List (Nat × Bool) -> Bool
  | [] => true
  | (w, b) :: p => beqB (a w) b && agB a p

/-- No long path in the untargeted DNFs, the restrictions fixed by the segments of p. -/
def regF (k : Nat) (a : Nat -> Bool) : List DNF -> (Nat -> Option Bool) -> List (Nat × Bool) -> List Bool -> Bool
  | [], _, _, [] => true
  | [], _, _, _ :: _ => false
  | _ :: _, _, _, [] => false
  | D :: Ds, rho, p, false :: m => !evalDNF a (longT k (ct D rho)) && regF k a Ds rho p m
  | D :: Ds, rho, p, true :: m => regF k a Ds (updL rho (cut (ct D rho) p).1) (cut (ct D rho) p).2 m

theorem pext {α β : Type} : forall (x y : α × β), x.1 = y.1 -> x.2 = y.2 -> x = y
  | (a, b), (c, d), h1, h2 => by
    have h1' : a = c := h1
    have h2' : b = d := h2
    rw [h1', h2']

theorem cut_full : forall (T : DT) (q p : List (Nat × Bool)), q ∈ fullP T -> cut T (q ++ p) = (q, p)
  | .leaf _, q, p, h => by
    cases Found.Pnp115.mem_cons_cases h with
    | inl e => rw [e]; rfl
    | inr h' => exact nomatch h'
  | .node v l r, q, p, h => by
    cases mem_app_inv _ _ h with
    | inl h1 =>
      obtain ⟨q1, hq1, e⟩ := mem_map_inv _ _ q h1
      rw [e]
      show ((v, false) :: (cut l (q1 ++ p)).1, (cut l (q1 ++ p)).2) = ((v, false) :: q1, p)
      rw [cut_full l q1 p hq1]
    | inr h1 =>
      obtain ⟨q1, hq1, e⟩ := mem_map_inv _ _ q h1
      rw [e]
      show ((v, true) :: (cut r (q1 ++ p)).1, (cut r (q1 ++ p)).2) = ((v, true) :: q1, p)
      rw [cut_full r q1 p hq1]

theorem agB_app (a : Nat -> Bool) : forall (q p : List (Nat × Bool)), agB a (q ++ p) = (agB a q && agB a p)
  | [], _ => rfl
  | (w, b) :: q, p => by
    show (beqB (a w) b && agB a (q ++ p)) = ((beqB (a w) b && agB a q) && agB a p)
    rw [agB_app a q p]
    cases beqB (a w) b <;> rfl

theorem agB_of (a : Nat -> Bool) : forall q : List (Nat × Bool), Agrees a q -> agB a q = true
  | [], _ => rfl
  | (w, b) :: q, h => by
    show (beqB (a w) b && agB a q) = true
    rw [h.1, beqB_refl b, agB_of a q h.2]
    try rfl

theorem agrees_of (a : Nat -> Bool) : forall q : List (Nat × Bool), agB a q = true -> Agrees a q
  | [], _ => True.intro
  | (w, b) :: q, h => by
    have h2 := and_true' _ _ h
    exact ⟨beqB_eq _ _ h2.1, agrees_of a q h2.2⟩

theorem and3 : forall (p c r : Bool), (p && (!c && r)) = true -> c = false /\ (p && r) = true
  | true, false, true, _ => ⟨rfl, rfl⟩
  | true, false, false, h => nomatch h
  | true, true, _, h => nomatch h
  | false, _, _, h => nomatch h

theorem and4 : forall (p r s : Bool), ((p && r) && s) = true -> p = true /\ (r && s) = true
  | true, true, true, _ => ⟨rfl, rfl⟩
  | true, true, false, h => nomatch h
  | true, false, _, h => nomatch h
  | false, _, _, h => nomatch h

theorem and5 : forall (p r s : Bool), p = true -> (r && s) = true -> ((p && r) && s) = true
  | true, true, true, _, _ => rfl
  | true, true, false, _, h => nomatch h
  | true, false, _, _, h => nomatch h
  | false, _, _, h, _ => nomatch h

/-- A listed region: membership is the literal test and the untargeted test. -/
theorem reg_iff (k : Nat) (a : Nat -> Bool) : forall (Ds : List DNF) (rho : Nat -> Option Bool)
    (pm : List (Nat × Bool) × List Bool), pm ∈ regs k Ds rho ->
    (InReg k a Ds rho pm <-> (agB a pm.1 && regF k a Ds rho pm.1 pm.2) = true)
  | [], rho, pm, h => by
    cases Found.Pnp115.mem_cons_cases h with
    | inl e =>
      rw [e]
      exact ⟨fun _ => rfl, fun _ => rfl⟩
    | inr h' => exact nomatch h'
  | D :: Ds, rho, pm, h => by
    cases mem_app_inv _ _ h with
    | inl h1 =>
      obtain ⟨pm', hm', e⟩ := mem_map_inv _ _ pm h1
      rw [e]
      have ih := reg_iff k a Ds rho pm' hm'
      constructor
      · intro hr
        cases hr with
        | inl h2 =>
          obtain ⟨pm2, e2, el, hin⟩ := h2
          have e3 : pm'.1 = pm2.1 := by have hh := congrArg Prod.fst e2; exact hh
          have e4 : pm'.2 = pm2.2 := (List.cons.inj (congrArg Prod.snd e2)).2
          have hin' : InReg k a Ds rho pm' := by rw [pext pm' pm2 e3 e4]; exact hin
          have r := ih.1 hin'
          show (agB a pm'.1 && (!evalDNF a (longT k (ct D rho)) && regF k a Ds rho pm'.1 pm'.2)) = true
          rw [el]
          exact r
        | inr h2 =>
          obtain ⟨q, pm2, _, _, e2, _⟩ := h2
          have e5 := by have hh := congrArg Prod.snd e2; exact hh
          cases e5
      · intro hr
        have hr' : (agB a pm'.1 && (!evalDNF a (longT k (ct D rho)) && regF k a Ds rho pm'.1 pm'.2)) = true := hr
        obtain ⟨el, hpr⟩ := and3 _ _ _ hr'
        exact Or.inl ⟨pm', rfl, el, ih.2 hpr⟩
    | inr h1 =>
      obtain ⟨q, hq, hx⟩ := mem_bindL _ pm _ h1
      obtain ⟨pm', hm', e⟩ := mem_map_inv _ _ pm hx
      rw [e]
      have ih := reg_iff k a Ds (updL rho q) pm' hm'
      have hqf : q ∈ fullP (ct D rho) := (mem_filtB _ _ q hq).1
      have hc : cut (ct D rho) (q ++ pm'.1) = (q, pm'.1) := cut_full _ q pm'.1 hqf
      have eR : regF k a (D :: Ds) rho (q ++ pm'.1) (true :: pm'.2) = regF k a Ds (updL rho q) pm'.1 pm'.2 := by
        show regF k a Ds (updL rho (cut (ct D rho) (q ++ pm'.1)).1) (cut (ct D rho) (q ++ pm'.1)).2 pm'.2 = _
        rw [hc]
      show InReg k a (D :: Ds) rho (q ++ pm'.1, true :: pm'.2) <->
        (agB a (q ++ pm'.1) && regF k a (D :: Ds) rho (q ++ pm'.1) (true :: pm'.2)) = true
      rw [eR, agB_app]
      constructor
      · intro hr
        cases hr with
        | inl h2 =>
          obtain ⟨pm2, e2, _, _⟩ := h2
          have e5 := by have hh := congrArg Prod.snd e2; exact hh
          cases e5
        | inr h2 =>
          obtain ⟨q2, pm2, hq2, ha2, e2, hin⟩ := h2
          have e1 : q ++ pm'.1 = q2 ++ pm2.1 := by have hh := congrArg Prod.fst e2; exact hh
          have hq2f : q2 ∈ fullP (ct D rho) := (mem_filtB _ _ q2 hq2).1
          have hc2 : cut (ct D rho) (q ++ pm'.1) = (q2, pm2.1) := by rw [e1]; exact cut_full _ q2 pm2.1 hq2f
          have eqq : (q, pm'.1) = (q2, pm2.1) := hc.symm.trans hc2
          have e6 : q = q2 := by have hh := congrArg Prod.fst eqq; exact hh
          have e7 : pm'.1 = pm2.1 := by have hh := congrArg Prod.snd eqq; exact hh
          have e8 : pm'.2 = pm2.2 := (List.cons.inj (congrArg Prod.snd e2)).2
          have hin' : InReg k a Ds (updL rho q) pm' := by rw [pext pm' pm2 e7 e8, e6]; exact hin
          have ha : Agrees a q := by rw [e6]; exact ha2
          exact and5 _ _ _ (agB_of a q ha) (ih.1 hin')
      · intro hr
        obtain ⟨hp, hrs⟩ := and4 _ _ _ hr
        exact Or.inr ⟨q, pm', hq, agrees_of a q hp, rfl, ih.2 hrs⟩

/-- The region test of a choice is the fixed formula. -/
theorem regT_eq (k : Nat) (Ds : List DNF) (d : Nat) (u : List Bool) (x : Choice) (hx : x ∈ grp k Ds d u)
    (a : Nat -> Bool) (hc : Cons a (get x.1.1)) :
    regT k Ds x a = (agB a x.1.2 && regF k a Ds (get x.1.1) x.1.2 x.2) := by
  obtain ⟨bs, _, ex, hreg⟩ := mem_grp k Ds d u x hx
  have hreg' : (x.1.2, x.2) ∈ regs k Ds (get x.1.1) := by rw [ex]; exact hreg
  have hi := reg_iff k a Ds (get x.1.1) (x.1.2, x.2) hreg'
  refine bool_ext _ _ (fun h => hi.1 (inReg_of_regT k Ds x a hc h)) (fun h => ?_)
  have hin := hi.2 h
  have hp := pmOf_in k a Ds (get x.1.1) hc
  have e := reg_unique k a Ds (get x.1.1) _ _ hin hp.2
  show Found.Pnp449.eqTR x ((x.1.1, (pmOf k a Ds (get x.1.1)).1), (pmOf k a Ds (get x.1.1)).2) = true
  rw [← e]
  exact eqTR_refl x

end Found.Pnp486

#print axioms Found.Pnp486.pext
#print axioms Found.Pnp486.cut_full
#print axioms Found.Pnp486.agB_app
#print axioms Found.Pnp486.agB_of
#print axioms Found.Pnp486.agrees_of
#print axioms Found.Pnp486.and3
#print axioms Found.Pnp486.and4
#print axioms Found.Pnp486.and5
#print axioms Found.Pnp486.reg_iff
#print axioms Found.Pnp486.regT_eq
