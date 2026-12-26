/-
  T330 piece 3005. found/Pnp3005 -- cell 3, step C3-7 (s3, TL6h): bounded number lists and the zip fold invariant.
  allB M l says every entry of l is at most M; then the code of l is at most cL M N when |l| <= N (codeL). Reversal keeps
  length and allB (len_revS, allB_revS). In the zip fold, every state (bs, o) met has bs a bounded suffix of b and o a
  list of sums of length at most the number of steps (zinv): this is what the value bounds of zipT need.
    * allB, allLe_of_allB, cL, codeL, len_app1, len_revS, allB_app, allB_revS, allB_mono, zinv.
  CIC dependence: none.
-/
import found.Pnp3004
import found.Pnp2992
namespace Found.Pnp3005
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2989 (revS)
open Found.Pnp2992 (zstep)
open Found.Pnp2999 (AllLe cvN_le vcL_le)

/-- every entry is at most M. -/
def allB (M : Nat) : List Nat -> Prop
  | [] => True
  | x :: l => x <= M /\ allB M l

theorem allLe_of_allB (M : Nat) : forall l : List Nat, allB M l -> AllLe (vc .nat) (6 * M + 2) l
  | [], _ => True.intro
  | x :: l, h => ⟨cvN_le x M h.1, allLe_of_allB M l h.2⟩

/-- the code bound of a list of at most N entries, each at most M. -/
def cL (M N : Nat) : Nat := N * ((6 * M + 2) + (6 * M + 2) + 2) + 2

theorem codeL (M N : Nat) (l : List Nat) (h : allB M l) (hn : l.length <= N) : (cV (vcL (vc .nat) l)).length <= cL M N :=
  Nat.le_trans (vcL_le (vc .nat) (6 * M + 2) l (allLe_of_allB M l h)) (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) 2)

theorem len_app1 {A : Type} (x : A) : forall l : List A, (l ++ [x]).length = l.length + 1
  | [] => rfl
  | y :: l => by
    show (l ++ [x]).length + 1 = (l.length + 1) + 1
    rw [len_app1 x l]

theorem len_revS {A : Type} : forall l : List A, (revS l).length = l.length
  | [] => rfl
  | x :: l => by
    show (revS l ++ [x]).length = l.length + 1
    rw [len_app1, len_revS l]

theorem allB_app (M : Nat) : forall a b : List Nat, allB M a -> allB M b -> allB M (a ++ b)
  | [], _, _, hb => hb
  | _ :: a, b, ha, hb => ⟨ha.1, allB_app M a b ha.2 hb⟩

theorem allB_revS (M : Nat) : forall l : List Nat, allB M l -> allB M (revS l)
  | [], _ => True.intro
  | x :: l, h => allB_app M (revS l) [x] (allB_revS M l h.2) ⟨h.1, True.intro⟩

theorem allB_mono (M M' : Nat) (hM : M <= M') : forall l : List Nat, allB M l -> allB M' l
  | [], _ => True.intro
  | _ :: l, h => ⟨Nat.le_trans h.1 hM, allB_mono M M' hM l h.2⟩

/-- **the zip fold invariant.** -/
theorem zinv (Ma Mb M : Nat) (hM : Ma + Mb <= M) (b : List Nat) (hb : allB Mb b) : forall u : List Nat, allB Ma u ->
    allB Mb (lrec (b, []) (fun x _ acc => zstep x acc) u).1 /\ (lrec (b, []) (fun x _ acc => zstep x acc) u).1.length <= b.length /\
    allB M (lrec (b, []) (fun x _ acc => zstep x acc) u).2 /\ (lrec (b, []) (fun x _ acc => zstep x acc) u).2.length <= u.length
  | [], _ => ⟨hb, Nat.le_refl _, True.intro, Nat.le_refl _⟩
  | x :: u, hu => by
    have ih := zinv Ma Mb M hM b hb u hu.2
    show allB Mb (zstep x (lrec (b, []) (fun x _ acc => zstep x acc) u)).1 /\
      (zstep x (lrec (b, []) (fun x _ acc => zstep x acc) u)).1.length <= b.length /\
      allB M (zstep x (lrec (b, []) (fun x _ acc => zstep x acc) u)).2 /\
      (zstep x (lrec (b, []) (fun x _ acc => zstep x acc) u)).2.length <= u.length + 1
    generalize lrec (b, []) (fun x _ acc => zstep x acc) u = q at ih
    cases q with
    | mk bs o =>
      cases bs with
      | nil => exact ⟨True.intro, Nat.zero_le _, ih.2.2.1, Nat.le_trans ih.2.2.2 (Nat.le_succ _)⟩
      | cons y ys =>
        exact ⟨ih.1.2, Nat.le_trans (Nat.le_succ _) ih.2.1, ⟨Nat.le_trans (Nat.add_le_add hu.1 ih.1.1) hM, ih.2.2.1⟩,
          Nat.succ_le_succ ih.2.2.2⟩

end Found.Pnp3005

#print axioms Found.Pnp3005.allLe_of_allB
#print axioms Found.Pnp3005.codeL
#print axioms Found.Pnp3005.len_app1
#print axioms Found.Pnp3005.len_revS
#print axioms Found.Pnp3005.allB_app
#print axioms Found.Pnp3005.allB_revS
#print axioms Found.Pnp3005.allB_mono
#print axioms Found.Pnp3005.zinv
