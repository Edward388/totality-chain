/-
  T330 piece 404. found/Pnp404 -- the action of one tape as a program tree (direction TM -> RM of
  P_RM = P_TM).

  The stacks of cells of a tape are kept in two registers rL, rR as flat bit lists (flat: cells
  one after another, top cell first). After the head cell has been read off rR (rR holds
  flat (tail R)), the action tree actT writes the cell v (of k + 1 bits) and moves:
    * st: push v on rR; rt: push v on rL;
    * lt: pop a cell c off rL and push v, then c, on rR; if rL is empty push v on rR.
  Proved (act_sem): the tree ends in its continuation t with rL, rR holding the flat stacks of
  mvS v mv L R (Pnp400) and every other register unchanged, in at most 3 (k + 1) more steps.
    * flat, AllLen, actT, beq_symm, upd_char, add3, k3, act_sem.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp403
import found.Pnp400

namespace Found.Pnp404

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp386 (Mv)
open Found.Pnp388 (beq_self')
open Found.Pnp400 (tailC mvS)
open Found.Pnp402 (PT tgT rgT stT)
open Found.Pnp403 (tree_congr pushL push_sem rd rd_sem rd_empty)
open Found.Pnp329 (beq_eq)

/-- Cells one after another, top cell first. -/
def flat : List (List Bool) -> List Bool
  | [] => []
  | c :: L => c ++ flat L

/-- Every cell has n bits. -/
def AllLen (n : Nat) : List (List Bool) -> Prop
  | [] => True
  | c :: L => c.length = n /\ AllLen n L

/-- Write v and move, on the registers rL, rR, then t. -/
def actT (n rL rR : Nat) (v : List Bool) (t : PT) : Mv -> PT
  | .st => pushL rR v t
  | .rt => pushL rL v t
  | .lt => rd rL (pushL rR v t) n (fun c => pushL rR v (pushL rR c t))

theorem beq_symm (a b : Nat) (h : Nat.beq a b = false) : Nat.beq b a = false := by
  cases e : Nat.beq b a with
  | false => rfl
  | true =>
    have eb : b = a := beq_eq b a e
    rw [eb, beq_self'] at h
    exact h

/-- Registers that agree with x off a, b and hold A, B at a, b. -/
theorem upd_char (z x : Nat -> List Bool) (a b : Nat) (A B : List Bool) (ha : z a = A) (hb : z b = B)
    (ho : forall i, Nat.beq i a = false -> Nat.beq i b = false -> z i = x i) :
    forall i, z i = upd (upd x a A) b B i := by
  intro i
  cases e1 : Nat.beq i b with
  | true =>
    have ei : i = b := beq_eq i b e1
    subst ei
    exact hb.trans (upd_same _ i B).symm
  | false =>
    rw [upd_other _ b i B e1]
    cases e2 : Nat.beq i a with
    | true =>
      have ei : i = a := beq_eq i a e2
      subst ei
      exact ha.trans (upd_same x i A).symm
    | false =>
      rw [upd_other x a i A e2]
      exact ho i e2 e1

theorem add3 (a b : Nat) : a + b + b + b = a + (b + b + b) := by
  rw [Nat.add_assoc a b b, Nat.add_assoc a (b + b) b]

theorem k3 (k : Nat) : k + 1 <= k + 1 + (k + 1) + (k + 1) :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

/-- The action of one tape. -/
theorem act_sem (k rL rR : Nat) (hne : Nat.beq rL rR = false) (v : List Bool) (hv : v.length = k + 1)
    (mv : Mv) (L R : List (List Bool)) (hwf : AllLen (k + 1) L) (t : PT) (x : Nat -> List Bool)
    (hL : x rL = flat L) (hR : x rR = flat (tailC R)) :
    tgT (actT (k + 1) rL rR v t mv) x =
      tgT t (upd (upd x rL (flat (mvS v mv L R).1)) rR (flat (mvS v mv L R).2)) /\
    (forall i, rgT (actT (k + 1) rL rR v t mv) x i =
      rgT t (upd (upd x rL (flat (mvS v mv L R).1)) rR (flat (mvS v mv L R).2)) i) /\
    stT (actT (k + 1) rL rR v t mv) x <=
      stT t (upd (upd x rL (flat (mvS v mv L R).1)) rR (flat (mvS v mv L R).2)) + (k + 1 + (k + 1) + (k + 1)) := by
  have hne' := beq_symm rL rR hne
  cases mv with
  | st =>
    have ⟨e1, e2, e3⟩ := push_sem rR v t x
    have hc := upd_char (upd x rR (v ++ x rR)) x rL rR (flat L) (flat (v :: tailC R))
      ((upd_other x rR rL _ hne).trans hL)
      ((upd_same x rR _).trans (congrArg (fun z => v ++ z) hR))
      (fun i _ hb => upd_other x rR i _ hb)
    have ⟨f1, f2, f3⟩ := tree_congr t _ _ hc
    refine ⟨e1.trans f1, fun i => (e2 i).trans (f2 i), ?_⟩
    show stT (pushL rR v t) x <= _
    rw [e3, f3, hv]
    exact Nat.add_le_add_left (k3 k) _
  | rt =>
    have ⟨e1, e2, e3⟩ := push_sem rL v t x
    have hc := upd_char (upd x rL (v ++ x rL)) x rL rR (flat (v :: L)) (flat (tailC R))
      ((upd_same x rL _).trans (congrArg (fun z => v ++ z) hL))
      ((upd_other x rL rR _ hne').trans hR)
      (fun i ha _ => upd_other x rL i _ ha)
    have ⟨f1, f2, f3⟩ := tree_congr t _ _ hc
    refine ⟨e1.trans f1, fun i => (e2 i).trans (f2 i), ?_⟩
    show stT (pushL rL v t) x <= _
    rw [e3, f3, hv]
    exact Nat.add_le_add_left (k3 k) _
  | lt =>
    cases L with
    | nil =>
      have ⟨d1, d2, d3⟩ := rd_empty rL (pushL rR v t) k (fun c => pushL rR v (pushL rR c t)) x hL
      have ⟨e1, e2, e3⟩ := push_sem rR v t x
      have hc := upd_char (upd x rR (v ++ x rR)) x rL rR (flat []) (flat (v :: tailC R))
        ((upd_other x rR rL _ hne).trans hL)
        ((upd_same x rR _).trans (congrArg (fun z => v ++ z) hR))
        (fun i _ hb => upd_other x rR i _ hb)
      have ⟨f1, f2, f3⟩ := tree_congr t _ _ hc
      refine ⟨d1.trans (e1.trans f1), fun i => (d2 i).trans ((e2 i).trans (f2 i)), ?_⟩
      show stT (rd rL (pushL rR v t) (k + 1) (fun c => pushL rR v (pushL rR c t))) x <= _
      rw [d3, e3, f3, hv]
      exact Nat.le_trans (Nat.le_of_eq (Nat.add_assoc _ (k + 1) 1))
        (Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le k)) (k + 1))
          (Nat.le_add_right _ _)) _)
    | cons c L0 =>
      have ⟨hcl, _⟩ := hwf
      have hx1 : x rL = c ++ flat L0 := hL
      have ⟨d1, d2, d3⟩ := rd_sem rL (pushL rR v t) (k + 1) (fun c => pushL rR v (pushL rR c t)) x c (flat L0) hcl hx1
      have ⟨e1, e2, e3⟩ := push_sem rR v (pushL rR c t) (upd x rL (flat L0))
      have ⟨g1, g2, g3⟩ := push_sem rR c t
        (upd (upd x rL (flat L0)) rR (v ++ upd x rL (flat L0) rR))
      have hx1R : upd x rL (flat L0) rR = flat (tailC R) := (upd_other x rL rR _ hne').trans hR
      have hc := upd_char
        (upd (upd (upd x rL (flat L0)) rR (v ++ upd x rL (flat L0) rR)) rR
          (c ++ upd (upd x rL (flat L0)) rR (v ++ upd x rL (flat L0) rR) rR))
        x rL rR (flat L0) (c ++ (v ++ flat (tailC R)))
        (by
          rw [upd_other _ rR rL _ hne, upd_other _ rR rL _ hne, upd_same])
        (by
          rw [upd_same, upd_same, hx1R])
        (fun i ha hb => by
          rw [upd_other _ rR i _ hb, upd_other _ rR i _ hb, upd_other _ rL i _ ha])
      have ⟨f1, f2, f3⟩ := tree_congr t _ _ hc
      refine ⟨d1.trans (e1.trans (g1.trans f1)), fun i => (d2 i).trans ((e2 i).trans ((g2 i).trans (f2 i))), ?_⟩
      show stT (rd rL (pushL rR v t) (k + 1) (fun c => pushL rR v (pushL rR c t))) x <= _
      rw [d3, e3, g3, f3, hv, hcl]
      exact Nat.le_of_eq (add3 _ (k + 1))

end Found.Pnp404

#print axioms Found.Pnp404.beq_symm
#print axioms Found.Pnp404.upd_char
#print axioms Found.Pnp404.add3
#print axioms Found.Pnp404.k3
#print axioms Found.Pnp404.act_sem
