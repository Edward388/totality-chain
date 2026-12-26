/-
  T330 piece 3004. found/Pnp3004 -- cell 3, step C3-7 (s3, TL6g): code lengths of lists and value bounds for reverse.
  The code length of a list is additive: |code (l1 ++ l2)| + 2 = |code l1| + |code l2| (code_app), so reversing keeps
  it (code_rev). Every accumulator met in revT a is a reversed suffix of a, so revT a satisfies VB W when a does
  (vb_rev). rec_inv is the generic invariant for the step condition of a list recursion.
    * rec_inv, code_ge2, e5, code_app, code_one, add2_inj, e4, code_rev, rev_lrec, step_vb, vb_rev.
  CIC dependence: none.
-/
import found.Pnp3003
namespace Found.Pnp3004
set_option autoImplicit false
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp2963 (V)
open Found.Pnp2989
open Found.Pnp2987 (lrec_congr)
open Found.Pnp2999 (nil_len)
open Found.Owf140 (enc_len)
open Found.Pnp3001 (VB vb_res enc_l' enc_r')

theorem rec_inv {A : Type} (P : A -> List A -> Prop) (Q : List A -> Prop) (hP : forall x tl, Q (x :: tl) -> P x tl)
    (hQ : forall x tl, Q (x :: tl) -> Q tl) : forall u : List A, Q u -> lrec True (fun x tl q => q /\ P x tl) u
  | [], _ => True.intro
  | x :: tl, h => ⟨rec_inv P Q hP hQ tl (hQ x tl h), hP x tl h⟩

section
variable {A : Type} (f : A -> V)

theorem code_ge2 : forall l : List A, 2 <= (cV (vcL f l)).length
  | [] => Nat.le_of_eq nil_len.symm
  | x :: l => by
    show 2 <= (Found.Pnp4.enc (cV (f x)) (cV (vcL f l))).length
    rw [enc_len]
    exact Nat.le_trans (code_ge2 l) (Nat.le_add_left _ _)

theorem e5 (X P Q : Nat) : X + X + 2 + (P + Q) = X + X + 2 + P + Q := by lib_nat

theorem code_app : forall l1 l2 : List A, (cV (vcL f (l1 ++ l2))).length + 2 = (cV (vcL f l1)).length + (cV (vcL f l2)).length
  | [], l2 => by
    show (cV (vcL f l2)).length + 2 = (cV .nil).length + (cV (vcL f l2)).length
    rw [nil_len]; exact Nat.add_comm _ _
  | x :: l1, l2 => by
    show (Found.Pnp4.enc (cV (f x)) (cV (vcL f (l1 ++ l2)))).length + 2 =
      (Found.Pnp4.enc (cV (f x)) (cV (vcL f l1))).length + (cV (vcL f l2)).length
    rw [enc_len, enc_len, Nat.add_assoc _ (cV (vcL f (l1 ++ l2))).length 2, code_app l1 l2]
    exact e5 _ _ _

theorem add2_inj (a b : Nat) (h : a + 2 = b + 2) : a = b := Nat.succ.inj (Nat.succ.inj h)

theorem e4 (L X : Nat) : L + (X + X + 2 + 2) = (X + X + 2 + L) + 2 := by lib_nat

theorem code_one (x : A) : (cV (vcL f [x])).length = (cV (f x)).length + (cV (f x)).length + 2 + 2 := by
  show (Found.Pnp4.enc (cV (f x)) (cV .nil)).length = _
  rw [enc_len, nil_len]

theorem code_rev : forall l : List A, (cV (vcL f (revS l))).length = (cV (vcL f l)).length
  | [] => rfl
  | x :: l => by
    have e := code_app f (revS l) [x]
    rw [code_rev l, code_one, e4] at e
    show (cV (vcL f (revS l ++ [x]))).length = (Found.Pnp4.enc (cV (f x)) (cV (vcL f l))).length
    rw [enc_len]
    exact add2_inj _ _ e

end

theorem rev_lrec {A : Type} : forall l : List A, lrec [] (fun x _ acc => acc ++ [x]) l = revS l
  | [] => rfl
  | x :: l => by
    show lrec [] (fun x _ acc => acc ++ [x]) l ++ [x] = revS l ++ [x]
    rw [rev_lrec l]

section
variable {G : List Ty} {t : Ty} (W : Nat)

theorem step_vb (x : Ty.D t) (tl acc : List (Ty.D t)) (r : Env G)
    (hacc : (cV (vcL (vc t) acc)).length = (cV (vcL (vc t) tl)).length) (hq : (cV (vcL (vc t) (x :: tl))).length <= W) :
    VB W (appT (G := Ty.list t :: t :: Ty.list t :: G) (.var .z) (.cons (.var (.s .z)) .nil))
      (Env.cons (t := Ty.list t) acc (Env.cons (t := t) x (Env.cons (t := Ty.list t) tl r))) := by
  have hq' : (cV (vc t x)).length + (cV (vc t x)).length + 2 + (cV (vcL (vc t) tl)).length <= W := by
    have e : (cV (vcL (vc t) (x :: tl))).length = (cV (vc t x)).length + (cV (vc t x)).length + 2 + (cV (vcL (vc t) tl)).length :=
      enc_len _ _
    rw [← e]; exact hq
  have h1 : (cV (vcL (vc t) [x])).length <= W := by
    rw [code_one]; exact Nat.le_trans (Nat.add_le_add_left (code_ge2 (vc t) tl) _) hq'
  have hs : (cV (vcL (vc t) (acc ++ [x]))).length <= W := by
    have e := code_app (vc t) acc [x]
    rw [hacc, code_one, e4] at e
    rw [add2_inj _ _ e]; exact hq'
  exact Found.Pnp3003.vb_app W _ _ _ (Nat.le_trans (Nat.le_of_eq hacc) (Nat.le_trans (enc_r' _ _) hq))
    ⟨h1, Nat.le_trans (enc_l' _ _) hq, Nat.le_trans (Nat.le_of_eq nil_len) (Nat.le_trans (code_ge2 (vc t) tl) (Nat.le_trans (enc_r' _ _) hq))⟩ hs

theorem vb_rev (a : Tm G (.list t)) (r : Env G) (ha : VB W a r) : VB W (revT a) r := by
  have hres : (cV (vcL (vc t) (den a r))).length <= W := vb_res W a r ha
  refine ⟨?_, ha, Nat.le_trans (Nat.le_of_eq nil_len) (Nat.le_trans (code_ge2 (vc t) _) hres), ?_⟩
  · show (cV (vcL (vc t) (den (revT a) r))).length <= W
    rw [den_rev]; exact Nat.le_trans (Nat.le_of_eq (code_rev (vc t) (den a r))) hres
  · refine rec_inv _ (fun u => (cV (vcL (vc t) u)).length <= W) (fun x tl hq => step_vb W x tl _ r ?_ hq)
      (fun x tl hq => Nat.le_trans (enc_r' _ _) hq) (den a r) hres
    exact (congrArg (fun l => (cV (vcL (vc t) l)).length)
      ((lrec_congr [] _ (fun x _ acc => acc ++ [x]) (fun x tl acc => den_app _ _ _) tl).trans (rev_lrec tl))).trans (code_rev (vc t) tl)

end
end Found.Pnp3004

#print axioms Found.Pnp3004.rec_inv
#print axioms Found.Pnp3004.code_ge2
#print axioms Found.Pnp3004.e5
#print axioms Found.Pnp3004.code_app
#print axioms Found.Pnp3004.add2_inj
#print axioms Found.Pnp3004.e4
#print axioms Found.Pnp3004.code_one
#print axioms Found.Pnp3004.code_rev
#print axioms Found.Pnp3004.rev_lrec
#print axioms Found.Pnp3004.step_vb
#print axioms Found.Pnp3004.vb_rev
