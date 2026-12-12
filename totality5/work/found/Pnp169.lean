/-
  T330 piece 169. found/Pnp169 -- tools for building the restriction sequence of the layer
  induction (proof complexity ladder, step 3: bounded-depth Frege).

  br_pw: along every branch of a well formed tree the pigeons are pairwise distinct and avoid
  the pigeons of the starting path (the switching lemma asks this of DNF terms).
  start_exists: the empty restriction (every pigeon unmatched) is in allSeq and has 0 pairs.
  tree_congr: the level-i trees only read rs 0, ..., rs i, so two sequences that agree there
  give the same trees (newP_congr, dnf_congr, cmpT_congr, litT_congr).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp168

namespace Found.Pnp169

open Found.Pnp65 (cntI anyI bv)
open Found.Pnp90 (allI)
open Found.Pnp111 (blt_false_of_le)
open Found.Pnp115 (Pw mem_cons_cases)
open Found.Pnp124 (allSeq)
open Found.Pnp132 (Fm depth)
open Found.Pnp136 (MT brs mem_brsP mem_brsH)
open Found.Pnp137 (WF wf_ind wfh_child)
open Found.Pnp139 (bsel restr)
open Found.Pnp141 (mkCh ct)
open Found.Pnp143 (tp)
open Found.Pnp144 (mB msz injB inR inR_ext exists_agree)
open Found.Pnp146 (rmap)
open Found.Pnp153 (PgU HlU)
open Found.Pnp161 (pol dnf litT newP ctAt cmpT base tree)
open Found.Pnp162 (pgU_of)

theorem br_pw (Pg Hl : List Nat) : forall (t : MT) (p : List (Nat × Nat)), WF Pg Hl p t ->
    forall x, x ∈ brs t -> Pw (fun a c : Nat × Nat => Not (a.1 = c.1)) x.1 /\
      forall a, a ∈ x.1 -> forall q, q ∈ p -> Not (q.1 = a.1) := by
  refine wf_ind Pg Hl (fun p t => forall x, x ∈ brs t -> Pw (fun a c : Nat × Nat => Not (a.1 = c.1)) x.1 /\
      forall a, a ∈ x.1 -> forall q, q ∈ p -> Not (q.1 = a.1)) ?_ ?_ ?_
  · intro p b x hx
    cases mem_cons_cases hx with
    | inl e => rw [e]; exact And.intro True.intro (fun a ha => nomatch ha)
    | inr h2 => exact nomatch h2
  · intro p i ch h ih x hx
    have ⟨j, t, hin, y, hy, hxe⟩ := mem_brsP i x ch hx
    have r := ih j t hin y hy
    rw [hxe]
    refine And.intro (And.intro (fun b hb => r.2 b hb (i, j) (List.Mem.head _)) r.1) (fun a ha q hq => ?_)
    cases mem_cons_cases ha with
    | inl e => rw [e]; exact h.2.1 q hq
    | inr h2 => exact r.2 a h2 q (List.Mem.tail _ hq)
  · intro p j ch h ih x hx
    have ⟨i, t, hin, y, hy, hxe⟩ := mem_brsH j x ch hx
    have r := ih i t hin y hy
    have c := wfh_child Pg Hl p i j t ch h.2.2.1 hin
    rw [hxe]
    refine And.intro (And.intro (fun b hb => r.2 b hb (i, j) (List.Mem.head _)) r.1) (fun a ha q hq => ?_)
    cases mem_cons_cases ha with
    | inl e => rw [e]; exact c.2 q hq
    | inr h2 => exact r.2 a h2 q (List.Mem.tail _ hq)

theorem allI_true (g : Nat -> Bool) : forall k, (forall x, x < k -> g x = true) -> allI g k = true
  | 0, _ => rfl
  | k + 1, h => by
    show (allI g k && g k) = true
    rw [allI_true g k (fun x hx => h x (Nat.lt_succ_of_lt hx)), h k (Nat.lt_succ_self k)]
    rfl

theorem cntI_false (g : Nat -> Bool) : forall k, (forall x, x < k -> g x = false) -> cntI g k = 0
  | 0, _ => rfl
  | k + 1, h => by
    show cntI g k + bv (g k) = 0
    rw [cntI_false g k (fun x hx => h x (Nat.lt_succ_of_lt hx)), h k (Nat.lt_succ_self k)]
    rfl

theorem start_exists (N : Nat) : Exists fun b => b ∈ allSeq (N + 1) (N + 1) /\ inR N 0 b = true /\
    forall i, i < N + 1 -> mB N b i = false := by
  have bf : Nat.blt N N = false := blt_false_of_le (Nat.le_refl N)
  have ⟨f, hf, hfe⟩ := exists_agree (N + 1) (fun _ => N) (N + 1) (fun _ _ => Nat.lt_succ_self N)
  have m0 : forall i, i < N + 1 -> mB N f i = false := fun i hi => by
    show Nat.blt (f i) N = false
    rw [hfe i hi]
    exact bf
  refine Exists.intro f (And.intro hf (And.intro ?_ m0))
  rw [inR_ext N 0 f (fun _ => N) hfe]
  have e1 : injB N (fun _ => N) = true := allI_true _ (N + 1) (fun i _ => allI_true _ (N + 1) (fun i' _ => by
    show (!(Nat.blt N N && Nat.beq N N && !(Nat.beq i i'))) = true
    rw [bf]
    rfl))
  have e2 : msz N (fun _ => N) = 0 := cntI_false _ (N + 1) (fun _ _ => bf)
  show (injB N (fun _ => N) && Nat.beq (msz N (fun _ => N)) 0) = true
  rw [e1, e2]
  rfl

section
variable (N : Nat) (rs rs' : Nat -> Nat -> Nat) (dc : Nat -> Option (Nat × Nat))

theorem litT_congr (e : rs' 0 = rs 0) (v : Nat) : litT N rs' dc v = litT N rs dc v := by
  show (match dc v with
    | none => MT.leaf false
    | some (i, j) => MT.qp i (mkCh (fun j' => MT.leaf (Nat.beq j' j)) (HlU N (rs' 0)))) =
    (match dc v with
    | none => MT.leaf false
    | some (i, j) => MT.qp i (mkCh (fun j' => MT.leaf (Nat.beq j' j)) (HlU N (rs 0))))
  rw [e]

theorem newP_congr (i : Nat) (e1 : rs' i = rs i) (e2 : rs' (i + 1) = rs (i + 1)) : newP N rs' i = newP N rs i := by
  show tp N (fun x => Found.Pnp65.selN (mB N (rs' i) x) N (rs' (i + 1) x)) (N + 1) =
    tp N (fun x => Found.Pnp65.selN (mB N (rs i) x) N (rs (i + 1) x)) (N + 1)
  rw [e1, e2]

theorem dnf_congr (tr tr' : Fm -> MT) (h : forall B, tr' B = tr B) : forall l : List Fm, dnf tr' l = dnf tr l
  | [] => rfl
  | B :: l => by
    show Found.Pnp161.lab (pol B) (brs (tr' B)) ++ dnf tr' l = Found.Pnp161.lab (pol B) (brs (tr B)) ++ dnf tr l
    rw [h B, dnf_congr tr tr' h l]

theorem ctAt_congr (i : Nat) (e : rs' i = rs i) (F : List (List (Nat × Nat))) : ctAt N rs' i F = ctAt N rs i F := by
  show ct (PgU N (rs' i)) (HlU N (rs' i)) (rmap (tp N (rs' i) (N + 1)) F) [] =
    ct (PgU N (rs i)) (HlU N (rs i)) (rmap (tp N (rs i) (N + 1)) F) []
  rw [e]

theorem cmpT_congr (i : Nat) (e : rs' (i + 1) = rs (i + 1)) (tr tr' : Fm -> MT) (h : forall B, tr' B = tr B) :
    forall A : Fm, cmpT N rs' i tr' A = cmpT N rs i tr A
  | .lit _ _ => rfl
  | .orL l => by
    show ctAt N rs' (i + 1) (dnf tr' l) = ctAt N rs (i + 1) (dnf tr l)
    rw [dnf_congr tr tr' h l, ctAt_congr N rs rs' (i + 1) e]
  | .andL l => by
    show ctAt N rs' (i + 1) (dnf tr' (Found.Pnp132.dualL l)) = ctAt N rs (i + 1) (dnf tr (Found.Pnp132.dualL l))
    rw [dnf_congr tr tr' h _, ctAt_congr N rs rs' (i + 1) e]

theorem tree_congr : forall i : Nat, (forall j, j <= i -> rs' j = rs j) -> forall A : Fm,
    tree N rs' dc i A = tree N rs dc i A
  | 0, h, .lit v _ => litT_congr N rs rs' dc (h 0 (Nat.le_refl 0)) v
  | 0, _, .orL _ => rfl
  | 0, _, .andL _ => rfl
  | i + 1, h, A => by
    have ih := tree_congr i (fun j hj => h j (Nat.le_succ_of_le hj))
    show bsel (Nat.ble (depth A) i) (restr (newP N rs' i) (tree N rs' dc i A)) (cmpT N rs' i (tree N rs' dc i) A) =
      bsel (Nat.ble (depth A) i) (restr (newP N rs i) (tree N rs dc i A)) (cmpT N rs i (tree N rs dc i) A)
    rw [newP_congr N rs rs' i (h i (Nat.le_succ i)) (h (i + 1) (Nat.le_refl _)), ih A,
      cmpT_congr N rs rs' i (h (i + 1) (Nat.le_refl _)) (tree N rs dc i) (tree N rs' dc i) ih A]

end

end Found.Pnp169

#print axioms Found.Pnp169.br_pw
#print axioms Found.Pnp169.allI_true
#print axioms Found.Pnp169.cntI_false
#print axioms Found.Pnp169.start_exists
#print axioms Found.Pnp169.litT_congr
#print axioms Found.Pnp169.newP_congr
#print axioms Found.Pnp169.dnf_congr
#print axioms Found.Pnp169.ctAt_congr
#print axioms Found.Pnp169.cmpT_congr
#print axioms Found.Pnp169.tree_congr
