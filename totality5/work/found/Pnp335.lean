/-
  T330 piece 335. found/Pnp335 -- the branching search counts the satisfying assignments
  (route W, algorithmic side: #SAT by the same branching as Pnp327-Pnp334).

  The branches of the search are disjoint: for the open literals l_1, l_2, ... of the first open
  clause, they set l_1 true; l_1 false and l_2 true; ...; and the branch with every open literal
  false falsifies the clause. So the number of satisfying completions of a partial assignment is
  the sum over the branches, with 2^(free variables) at a branch where every clause is satisfied
  and 0 at a falsified clause (count). The completions are counted by cmp: cmp P n rho is the
  number of ways to fill the unassigned variables below n so that P holds (unassigned variables at
  or beyond n read as false).
    * the count of completions: cmp, cmp_some, cmp_none, cmp_congr, cmp_split, cmp_splitB,
      cmp_all (every completion satisfies P: 2^free), cmp_zero (none does: 0);
    * the search: cntW, count, count_eq (with fuel above the number of free variables the count
      of the search equals cmp), count_correct (from the empty assignment with fuel n + 1);
    * tools: beq_symm, upd_t, upd_congr, upd_comm, Ext, ext_refl, ext_of_upd, ext_congr, ext_some,
      dbl, add4, lit_congr, cl_congr, cnf_congr, lit_mono, cl_mono, lit_false_of, beqB_false,
      cl_false, cnf_false, Inv, walkC.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp334

namespace Found.Pnp335

open Found.RootComp (Lit Clause CNF evalLit evalClause evalCNF)
open Found.Pnp62 (beqB)
open Found.Pnp327 (upd isNone free litTrue clSat uns firstOpen upd_same upd_other free_congr free_upd
  beq_ne beq_gt)
open Found.Pnp328 (Dist VB OpenOK free_none uns_dist firstOpen_mem)
open Found.Pnp329 (ext beq_eq fo_some fo_none cnf_ext free_lt uns_none uns_some)

/-! ## Tools on assignments -/

theorem beq_symm : forall a b : Nat, Nat.beq a b = Nat.beq b a
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => beq_symm a b

theorem upd_t (r : Nat -> Option Bool) (v x : Nat) (b : Bool) (h : Nat.beq x v = true) : upd r v b x = some b := by
  show (match Nat.beq x v with | true => some b | false => r x) = some b
  rw [h]

theorem upd_congr (r r' : Nat -> Option Bool) (h : forall w, r w = r' w) (v : Nat) (b : Bool) :
    forall w, upd r v b w = upd r' v b w := fun w => by
  cases e : Nat.beq w v with
  | true => rw [upd_t r v w b e, upd_t r' v w b e]
  | false => rw [upd_other r v w b e, upd_other r' v w b e]; exact h w

theorem upd_comm (r : Nat -> Option Bool) (v w : Nat) (a b : Bool) (hvw : Nat.beq v w = false) :
    forall x, upd (upd r v a) w b x = upd (upd r w b) v a x := fun x => by
  cases hx : Nat.beq x w with
  | true =>
    cases hy : Nat.beq x v with
    | true =>
      have e1 := beq_eq x w hx
      have e2 := beq_eq x v hy
      rw [<- e1, <- e2, Found.Pnp10.beq_refl] at hvw
      nomatch hvw
    | false =>
      rw [upd_t _ w x b hx, upd_other _ v x a hy, upd_t _ w x b hx]
  | false =>
    cases hy : Nat.beq x v with
    | true =>
      rw [upd_other _ w x b hx, upd_t _ v x a hy, upd_t _ v x a hy]
    | false =>
      rw [upd_other _ w x b hx, upd_other _ v x a hy, upd_other _ v x a hy, upd_other _ w x b hx]

/-- r extends rho. -/
def Ext (rho r : Nat -> Option Bool) : Prop := forall w b, rho w = some b -> r w = some b

theorem ext_refl (rho : Nat -> Option Bool) : Ext rho rho := fun _ _ h => h

theorem ext_of_upd (rho r : Nat -> Option Bool) (n : Nat) (b : Bool) (hn : rho n = none)
    (h : Ext (upd rho n b) r) : Ext rho r := fun w c hw => by
  cases e : Nat.beq w n with
  | true =>
    rw [beq_eq w n e, hn] at hw
    nomatch hw
  | false =>
    apply h w c
    rw [upd_other rho n w b e]
    exact hw

theorem ext_congr (r r' : Nat -> Option Bool) (h : forall w, r w = r' w) : forall w, ext r w = ext r' w := fun w => by
  show (match r w with | some b => b | none => false) = (match r' w with | some b => b | none => false)
  rw [h w]

theorem ext_some (r : Nat -> Option Bool) (w : Nat) (b : Bool) (h : r w = some b) : ext r w = b := by
  show (match r w with | some b => b | none => false) = b
  rw [h]

theorem dbl (x : Nat) : x * 2 = x + x := by
  have t : x * 2 = x * 1 + x := Nat.mul_succ x 1
  rw [t, Nat.mul_one]

theorem add4 (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [Nat.add_assoc, Nat.add_assoc, <- Nat.add_assoc b c d, Nat.add_comm b c, Nat.add_assoc c b d]

/-! ## Counting completions -/

def b2n : Bool -> Nat
  | true => 1
  | false => 0

/-- The number of ways to fill the unassigned variables below n so that P holds. -/
def cmp (P : (Nat -> Bool) -> Bool) : Nat -> (Nat -> Option Bool) -> Nat
  | 0, rho => b2n (P (ext rho))
  | n + 1, rho => match rho n with
    | some _ => cmp P n rho
    | none => cmp P n (upd rho n true) + cmp P n (upd rho n false)

/-- P depends only on the values of the variables. -/
def Resp (P : (Nat -> Bool) -> Bool) : Prop := forall a a', (forall w, a w = a' w) -> P a = P a'

section
variable (P : (Nat -> Bool) -> Bool)

theorem cmp_some (n : Nat) (rho : Nat -> Option Bool) (b : Bool) (h : rho n = some b) :
    cmp P (n + 1) rho = cmp P n rho := by
  show (match rho n with
    | some _ => cmp P n rho
    | none => cmp P n (upd rho n true) + cmp P n (upd rho n false)) = cmp P n rho
  rw [h]

theorem cmp_none (n : Nat) (rho : Nat -> Option Bool) (h : rho n = none) :
    cmp P (n + 1) rho = cmp P n (upd rho n true) + cmp P n (upd rho n false) := by
  show (match rho n with
    | some _ => cmp P n rho
    | none => cmp P n (upd rho n true) + cmp P n (upd rho n false)) = _
  rw [h]

theorem cmp_congr (hP : Resp P) : forall (n : Nat) (rho rho' : Nat -> Option Bool), (forall w, rho w = rho' w) ->
    cmp P n rho = cmp P n rho'
  | 0, rho, rho', h => by
    show b2n (P (ext rho)) = b2n (P (ext rho'))
    rw [hP _ _ (ext_congr rho rho' h)]
  | n + 1, rho, rho', h => by
    cases e : rho n with
    | some b =>
      have e' : rho' n = some b := (h n).symm.trans e
      rw [cmp_some P n rho b e, cmp_some P n rho' b e']
      exact cmp_congr hP n rho rho' h
    | none =>
      have e' : rho' n = none := (h n).symm.trans e
      rw [cmp_none P n rho e, cmp_none P n rho' e',
        cmp_congr hP n _ _ (upd_congr rho rho' h n true), cmp_congr hP n _ _ (upd_congr rho rho' h n false)]

theorem cmp_split (hP : Resp P) : forall (n : Nat) (rho : Nat -> Option Bool) (v : Nat), rho v = none -> v < n ->
    cmp P n rho = cmp P n (upd rho v true) + cmp P n (upd rho v false)
  | 0, _, _, _, hl => absurd hl (Nat.not_lt_zero _)
  | n + 1, rho, v, hv, hl => by
    cases hb : Nat.beq v n with
    | true =>
      have e := beq_eq v n hb
      rw [<- e, cmp_none P v rho hv, cmp_some P v (upd rho v true) true (upd_same rho v true),
        cmp_some P v (upd rho v false) false (upd_same rho v false)]
    | false =>
      have hnv : Nat.beq n v = false := (beq_symm n v).trans hb
      have hlt : v < n := by
        cases Nat.lt_or_ge v n with
        | inl h => exact h
        | inr h =>
          have e : v = n := Nat.le_antisymm (Nat.le_of_lt_succ hl) h
          rw [e, Found.Pnp10.beq_refl] at hb
          nomatch hb
      cases e : rho n with
      | some b =>
        have e1 : upd rho v true n = some b := (upd_other rho v n true hnv).trans e
        have e2 : upd rho v false n = some b := (upd_other rho v n false hnv).trans e
        rw [cmp_some P n rho b e, cmp_some P n _ b e1, cmp_some P n _ b e2]
        exact cmp_split hP n rho v hv hlt
      | none =>
        have e1 : upd rho v true n = none := (upd_other rho v n true hnv).trans e
        have e2 : upd rho v false n = none := (upd_other rho v n false hnv).trans e
        have hv1 : upd rho n true v = none := (upd_other rho n v true hb).trans hv
        have hv2 : upd rho n false v = none := (upd_other rho n v false hb).trans hv
        rw [cmp_none P n rho e, cmp_none P n _ e1, cmp_none P n _ e2,
          cmp_split hP n (upd rho n true) v hv1 hlt, cmp_split hP n (upd rho n false) v hv2 hlt,
          cmp_congr P hP n (upd (upd rho v true) n true) (upd (upd rho n true) v true) (upd_comm rho v n true true hb),
          cmp_congr P hP n (upd (upd rho v true) n false) (upd (upd rho n false) v true) (upd_comm rho v n true false hb),
          cmp_congr P hP n (upd (upd rho v false) n true) (upd (upd rho n true) v false) (upd_comm rho v n false true hb),
          cmp_congr P hP n (upd (upd rho v false) n false) (upd (upd rho n false) v false) (upd_comm rho v n false false hb)]
        exact add4 _ _ _ _

theorem cmp_splitB (hP : Resp P) (n : Nat) (rho : Nat -> Option Bool) (v : Nat) (hv : rho v = none) (hl : v < n) :
    forall b : Bool, cmp P n rho = cmp P n (upd rho v b) + cmp P n (upd rho v (!b))
  | true => cmp_split P hP n rho v hv hl
  | false => (cmp_split P hP n rho v hv hl).trans (Nat.add_comm _ _)

theorem free_upd_ge (rho : Nat -> Option Bool) (n : Nat) (b : Bool) : free (upd rho n b) n = free rho n :=
  free_congr (upd rho n b) rho n (fun w hw => upd_other rho n w b (beq_ne w n hw))

theorem cmp_all : forall (n : Nat) (rho : Nat -> Option Bool), (forall r, Ext rho r -> P (ext r) = true) ->
    cmp P n rho = 2 ^ free rho n
  | 0, rho, h => by
    show b2n (P (ext rho)) = 1
    rw [h rho (ext_refl rho)]
    rfl
  | n + 1, rho, h => by
    show _ = 2 ^ (free rho n + isNone (rho n))
    cases e : rho n with
    | some b =>
      rw [cmp_some P n rho b e]
      exact cmp_all n rho h
    | none =>
      rw [cmp_none P n rho e,
        cmp_all n _ (fun r hr => h r (ext_of_upd rho r n true e hr)),
        cmp_all n _ (fun r hr => h r (ext_of_upd rho r n false e hr)),
        free_upd_ge rho n true, free_upd_ge rho n false]
      show _ = 2 ^ free rho n * 2
      rw [dbl]

theorem cmp_zero : forall (n : Nat) (rho : Nat -> Option Bool), (forall r, Ext rho r -> P (ext r) = false) ->
    cmp P n rho = 0
  | 0, rho, h => by
    show b2n (P (ext rho)) = 0
    rw [h rho (ext_refl rho)]
    rfl
  | n + 1, rho, h => by
    cases e : rho n with
    | some b =>
      rw [cmp_some P n rho b e]
      exact cmp_zero n rho h
    | none =>
      rw [cmp_none P n rho e,
        cmp_zero n _ (fun r hr => h r (ext_of_upd rho r n true e hr)),
        cmp_zero n _ (fun r hr => h r (ext_of_upd rho r n false e hr))]

end

/-! ## Evaluation tools -/

theorem lit_congr (a a' : Nat -> Bool) (h : forall w, a w = a' w) (l : Lit) : evalLit a l = evalLit a' l := by
  show (match l.1 with | true => a l.2 | false => !(a l.2)) = (match l.1 with | true => a' l.2 | false => !(a' l.2))
  rw [h l.2]

theorem cl_congr (a a' : Nat -> Bool) (h : forall w, a w = a' w) : forall C : Clause, evalClause a C = evalClause a' C
  | [] => rfl
  | l :: c => by
    show (evalLit a l || evalClause a c) = (evalLit a' l || evalClause a' c)
    rw [lit_congr a a' h l, cl_congr a a' h c]

theorem cnf_congr (a a' : Nat -> Bool) (h : forall w, a w = a' w) : forall F : CNF, evalCNF a F = evalCNF a' F
  | [] => rfl
  | C :: F => by
    show (evalClause a C && evalCNF a F) = (evalClause a' C && evalCNF a' F)
    rw [cl_congr a a' h C, cnf_congr a a' h F]

/-- Satisfying F, as a test on total assignments. -/
def PF (F : CNF) : (Nat -> Bool) -> Bool := fun a => evalCNF a F

theorem pf_resp (F : CNF) : Resp (PF F) := fun a a' h => cnf_congr a a' h F

theorem lit_mono (rho r : Nat -> Option Bool) (hE : Ext rho r) (l : Lit) (h : litTrue rho l = true) :
    litTrue r l = true := by
  cases e : rho l.2 with
  | none =>
    have t : litTrue rho l = false := by
      show (match rho l.2 with | some b => beqB b l.1 | none => false) = false
      rw [e]
    rw [t] at h
    nomatch h
  | some b =>
    have t : litTrue rho l = beqB b l.1 := by
      show (match rho l.2 with | some b => beqB b l.1 | none => false) = beqB b l.1
      rw [e]
    show (match r l.2 with | some b => beqB b l.1 | none => false) = true
    rw [hE l.2 b e]
    exact t.symm.trans h

theorem cl_mono (rho r : Nat -> Option Bool) (hE : Ext rho r) : forall C : Clause, clSat rho C = true -> clSat r C = true
  | [], h => nomatch h
  | l :: c, h => by
    have h' : (litTrue rho l || clSat rho c) = true := h
    show (litTrue r l || clSat r c) = true
    cases Found.Pnp329.or_cases _ _ h' with
    | inl hl => exact Found.Pnp329.or_inl _ _ (lit_mono rho r hE l hl)
    | inr hr => exact Found.Pnp329.or_inr _ _ (cl_mono rho r hE c hr)

theorem lit_false_of : forall (a : Nat -> Bool) (l : Lit), a l.2 = !l.1 -> evalLit a l = false
  | _, (true, _), h => h
  | a, (false, v), h => by
    have h' : a v = true := h
    show (!(a v)) = false
    rw [h']
    rfl

theorem beqB_false : forall a b : Bool, beqB a b = false -> a = !b
  | true, true, h => nomatch h
  | true, false, _ => rfl
  | false, true, _ => rfl
  | false, false, h => nomatch h

/-- A clause not satisfied under rho is false under every extension that sets its open literals false. -/
theorem cl_false (rho r : Nat -> Option Bool) (hE : Ext rho r) : forall C : Clause, clSat rho C = false ->
    (forall l, l ∈ uns rho C -> r l.2 = some (!l.1)) -> evalClause (ext r) C = false
  | [], _, _ => rfl
  | l :: c, hs, hu => by
    have hs' : (litTrue rho l || clSat rho c) = false := hs
    have hs1 := Found.Pnp329.or_l _ _ hs'
    have hs2 := Found.Pnp329.or_r _ _ hs'
    show (evalLit (ext r) l || evalClause (ext r) c) = false
    cases e : rho l.2 with
    | none =>
      have hu' : forall m, m ∈ uns rho c -> r m.2 = some (!m.1) := fun m hm => by
        apply hu m
        rw [uns_none rho l c e]
        exact List.Mem.tail _ hm
      have hl : r l.2 = some (!l.1) := by
        apply hu l
        rw [uns_none rho l c e]
        exact List.Mem.head _
      rw [lit_false_of (ext r) l (ext_some r l.2 _ hl), cl_false rho r hE c hs2 hu']
      rfl
    | some b =>
      have hu' : forall m, m ∈ uns rho c -> r m.2 = some (!m.1) := fun m hm => by
        apply hu m
        rw [uns_some rho l c b e]
        exact hm
      have t : litTrue rho l = beqB b l.1 := by
        show (match rho l.2 with | some b => beqB b l.1 | none => false) = beqB b l.1
        rw [e]
      have hb : b = !l.1 := beqB_false b l.1 (t.symm.trans hs1)
      have hx : ext r l.2 = !l.1 := by
        rw [ext_some r l.2 b (hE l.2 b e), hb]
      rw [lit_false_of (ext r) l hx, cl_false rho r hE c hs2 hu']
      rfl

theorem cnf_false (a : Nat -> Bool) (C : Clause) (hC : evalClause a C = false) : forall F : CNF, C ∈ F -> evalCNF a F = false
  | [], h => nomatch h
  | D :: F, h => by
    show (evalClause a D && evalCNF a F) = false
    cases h with
    | head => rw [hC]; rfl
    | tail _ h' =>
      rw [cnf_false a C hC F h']
      cases evalClause a D <;> rfl

/-! ## The counting search -/

def cntW (c : (Nat -> Option Bool) -> Nat) (rho : Nat -> Option Bool) : Clause -> Nat
  | [] => 0
  | l :: ls => c (upd rho l.2 l.1) + cntW c (upd rho l.2 (!l.1)) ls

/-- The count of the search over variables below n, with fuel t. -/
def count (F : CNF) (n : Nat) : Nat -> (Nat -> Option Bool) -> Nat
  | 0, _ => 0
  | t + 1, rho => match firstOpen rho F with
    | none => 2 ^ free rho n
    | some C => cntW (count F n t) rho (uns rho C)

/-- Every extension of rho that sets the literals of ls false falsifies F. -/
def Inv (F : CNF) (rho : Nat -> Option Bool) (ls : Clause) : Prop :=
  forall r, Ext rho r -> (forall l, l ∈ ls -> r l.2 = some (!l.1)) -> PF F (ext r) = false

theorem walkC (F : CNF) (n F0 : Nat) (s : (Nat -> Option Bool) -> Nat)
    (hs : forall r, free r n < F0 -> s r = cmp (PF F) n r) :
    forall (ls : Clause) (rho : Nat -> Option Bool), OpenOK rho n ls -> Dist ls -> free rho n <= F0 ->
      Inv F rho ls -> cntW s rho ls = cmp (PF F) n rho
  | [], rho, _, _, _, hI => by
    show 0 = _
    exact (cmp_zero (PF F) n rho (fun r hr => hI r hr (fun _ hm => nomatch hm))).symm
  | l :: ls, rho, ho, hd, hf, hI => by
    have ⟨h1, h2⟩ := ho l (List.Mem.head _)
    show s (upd rho l.2 l.1) + cntW s (upd rho l.2 (!l.1)) ls = _
    have ho' : OpenOK (upd rho l.2 (!l.1)) n ls := fun m hm => by
      rw [upd_other rho l.2 m.2 (!l.1) (hd.1 m hm)]
      exact ho m (List.Mem.tail _ hm)
    have hI' : Inv F (upd rho l.2 (!l.1)) ls := fun r hr hls =>
      hI r (ext_of_upd rho r l.2 (!l.1) h1 hr) (fun m hm => by
        cases hm with
        | head => exact hr l.2 (!l.1) (upd_same rho l.2 (!l.1))
        | tail _ h => exact hls m h)
    rw [hs _ (Nat.lt_of_lt_of_le (free_lt rho n l.2 l.1 h1 h2) hf),
      walkC F n F0 s hs ls (upd rho l.2 (!l.1)) ho' hd.2
        (Nat.le_trans (Nat.le_of_lt (free_lt rho n l.2 (!l.1) h1 h2)) hf) hI']
    exact (cmp_splitB (PF F) (pf_resp F) n rho l.2 h1 h2 l.1).symm

/-- With fuel above the number of free variables, the count of the search is the number of
    satisfying completions. -/
theorem count_eq (F : CNF) (n : Nat) (hF : forall C, C ∈ F -> Dist C /\ VB n C) :
    forall (t : Nat) (rho : Nat -> Option Bool), free rho n < t -> count F n t rho = cmp (PF F) n rho
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | t + 1, rho, hf => by
    cases e : firstOpen rho F with
    | none =>
      have t1 : count F n (t + 1) rho = 2 ^ free rho n := by
        show (match firstOpen rho F with
          | none => 2 ^ free rho n
          | some C => cntW (count F n t) rho (uns rho C)) = _
        rw [e]
      rw [t1]
      exact (cmp_all (PF F) n rho (fun r hr =>
        cnf_ext r F (fun C hC => cl_mono rho r hr C (fo_none rho F e C hC)))).symm
    | some C =>
      have t1 : count F n (t + 1) rho = cntW (count F n t) rho (uns rho C) := by
        show (match firstOpen rho F with
          | none => 2 ^ free rho n
          | some C => cntW (count F n t) rho (uns rho C)) = _
        rw [e]
      rw [t1]
      have hC := firstOpen_mem rho C F e
      have ⟨hd, hvb⟩ := hF C hC
      have ho : OpenOK rho n (uns rho C) := fun m hm =>
        have u := Found.Pnp328.uns_mem rho m C hm
        And.intro u.2 (hvb m u.1)
      have hI : Inv F rho (uns rho C) := fun r hr hu =>
        cnf_false (ext r) C (cl_false rho r hr C (fo_some rho C F e) hu) F hC
      exact walkC F n (free rho n) (count F n t)
        (fun r hlt => count_eq F n hF t r (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hf)))
        (uns rho C) rho ho (uns_dist rho C hd) (Nat.le_refl _) hI

/-- From the empty assignment with fuel n + 1: the number of assignments to the n variables
    that satisfy F. -/
theorem count_correct (F : CNF) (n : Nat) (hF : forall C, C ∈ F -> Dist C /\ VB n C) :
    count F n (n + 1) (fun _ => none) = cmp (PF F) n (fun _ => none) :=
  count_eq F n hF (n + 1) (fun _ => none) (by rw [free_none]; exact Nat.lt_succ_self n)

end Found.Pnp335

#print axioms Found.Pnp335.beq_symm
#print axioms Found.Pnp335.upd_t
#print axioms Found.Pnp335.upd_congr
#print axioms Found.Pnp335.upd_comm
#print axioms Found.Pnp335.ext_refl
#print axioms Found.Pnp335.ext_of_upd
#print axioms Found.Pnp335.ext_congr
#print axioms Found.Pnp335.ext_some
#print axioms Found.Pnp335.dbl
#print axioms Found.Pnp335.add4
#print axioms Found.Pnp335.cmp_some
#print axioms Found.Pnp335.cmp_none
#print axioms Found.Pnp335.cmp_congr
#print axioms Found.Pnp335.cmp_split
#print axioms Found.Pnp335.cmp_splitB
#print axioms Found.Pnp335.free_upd_ge
#print axioms Found.Pnp335.cmp_all
#print axioms Found.Pnp335.cmp_zero
#print axioms Found.Pnp335.lit_congr
#print axioms Found.Pnp335.cl_congr
#print axioms Found.Pnp335.cnf_congr
#print axioms Found.Pnp335.pf_resp
#print axioms Found.Pnp335.lit_mono
#print axioms Found.Pnp335.cl_mono
#print axioms Found.Pnp335.lit_false_of
#print axioms Found.Pnp335.beqB_false
#print axioms Found.Pnp335.cl_false
#print axioms Found.Pnp335.cnf_false
#print axioms Found.Pnp335.walkC
#print axioms Found.Pnp335.count_eq
#print axioms Found.Pnp335.count_correct
