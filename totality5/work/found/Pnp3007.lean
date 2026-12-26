/-
  T330 piece 3007. found/Pnp3007 -- cell 3, step C3-7 (s3, TL6j): bounded block lists and the stage fold invariant.
  allBB M B L says every block of L has entries at most M and length at most B; then the code of L is at most
  cLL M B K when L has at most K blocks (codeLL). zipS X P has length at most |X| and entries at most Ma + Mb (zipS_len,
  zipS_allB). In the fold of stageT every state (pd, o) has at most one bounded waiting block pd and a list o of merged
  blocks X ++ zipS X P, with entries at most 2 M0 and length at most 2 B0, no longer than the steps taken (sinv).
    * len_app', zipS_len, zipS_allB, allBB, cLL, allLe_of_allBB, codeLL, sinv.
  CIC dependence: none.
-/
import found.Pnp3006
import found.Pnp2993
namespace Found.Pnp3007
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2989 (zipS)
open Found.Pnp2993 (sstep)
open Found.Pnp2999 (AllLe vcL_le)
open Found.Pnp3005 (allB cL codeL allB_app allB_mono)

theorem len_app' {A : Type} : forall a b : List A, (a ++ b).length = a.length + b.length
  | [], b => (Nat.zero_add _).symm
  | _ :: a, b => by
    show (a ++ b).length + 1 = (a.length + 1) + b.length
    rw [len_app' a b, Nat.add_right_comm]

theorem zipS_len : forall X P : List Nat, (zipS X P).length <= X.length
  | _ :: X, _ :: P => Nat.succ_le_succ (zipS_len X P)
  | [], _ => Nat.le_refl _
  | _ :: _, [] => Nat.zero_le _

theorem zipS_allB (Ma Mb : Nat) : forall X P : List Nat, allB Ma X -> allB Mb P -> allB (Ma + Mb) (zipS X P)
  | _ :: X, _ :: P, hX, hP => ⟨Nat.add_le_add hX.1 hP.1, zipS_allB Ma Mb X P hX.2 hP.2⟩
  | [], _, _, _ => True.intro
  | _ :: _, [], _, _ => True.intro

/-- every block has entries at most M and length at most B. -/
def allBB (M B : Nat) : List (List Nat) -> Prop
  | [] => True
  | X :: L => (allB M X /\ X.length <= B) /\ allBB M B L

/-- the code bound of at most K blocks. -/
def cLL (M B K : Nat) : Nat := K * (cL M B + cL M B + 2) + 2

theorem allLe_of_allBB (M B : Nat) : forall L : List (List Nat), allBB M B L -> AllLe (vc (.list .nat)) (cL M B) L
  | [], _ => True.intro
  | X :: L, h => ⟨codeL M B X h.1.1 h.1.2, allLe_of_allBB M B L h.2⟩

theorem codeLL (M B K : Nat) (L : List (List Nat)) (h : allBB M B L) (hn : L.length <= K) :
    (cV (vcL (vc (.list .nat)) L)).length <= cLL M B K :=
  Nat.le_trans (vcL_le (vc (.list .nat)) (cL M B) L (allLe_of_allBB M B L h)) (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) 2)

/-- **the stage fold invariant.** -/
theorem sinv (M0 B0 : Nat) : forall u : List (List Nat), allBB M0 B0 u ->
    allBB M0 B0 (lrec ([], []) (fun X _ acc => sstep X acc) u).1 /\ (lrec ([], []) (fun X _ acc => sstep X acc) u).1.length <= 1 /\
    allBB (M0 + M0) (B0 + B0) (lrec ([], []) (fun X _ acc => sstep X acc) u).2 /\
    (lrec ([], []) (fun X _ acc => sstep X acc) u).2.length <= u.length
  | [], _ => ⟨True.intro, Nat.zero_le _, True.intro, Nat.le_refl _⟩
  | X :: u, hu => by
    have ih := sinv M0 B0 u hu.2
    show allBB M0 B0 (sstep X (lrec ([], []) (fun X _ acc => sstep X acc) u)).1 /\
      (sstep X (lrec ([], []) (fun X _ acc => sstep X acc) u)).1.length <= 1 /\
      allBB (M0 + M0) (B0 + B0) (sstep X (lrec ([], []) (fun X _ acc => sstep X acc) u)).2 /\
      (sstep X (lrec ([], []) (fun X _ acc => sstep X acc) u)).2.length <= u.length + 1
    generalize lrec ([], []) (fun X _ acc => sstep X acc) u = q at ih
    cases q with
    | mk pd o =>
      cases pd with
      | nil => exact ⟨⟨hu.1, True.intro⟩, Nat.le_refl _, ih.2.2.1, Nat.le_trans ih.2.2.2 (Nat.le_succ _)⟩
      | cons P ps =>
        have hY : allB (M0 + M0) (X ++ zipS X P) :=
          allB_app _ X _ (allB_mono M0 (M0 + M0) (Nat.le_add_right _ _) X hu.1.1) (zipS_allB M0 M0 X P hu.1.1 ih.1.1.1)
        have hYn : (X ++ zipS X P).length <= B0 + B0 := by
          rw [len_app']; exact Nat.add_le_add hu.1.2 (Nat.le_trans (zipS_len X P) hu.1.2)
        exact ⟨True.intro, Nat.zero_le _, ⟨⟨hY, hYn⟩, ih.2.2.1⟩, Nat.succ_le_succ ih.2.2.2⟩

end Found.Pnp3007

#print axioms Found.Pnp3007.len_app'
#print axioms Found.Pnp3007.zipS_len
#print axioms Found.Pnp3007.zipS_allB
#print axioms Found.Pnp3007.allLe_of_allBB
#print axioms Found.Pnp3007.codeLL
#print axioms Found.Pnp3007.sinv
