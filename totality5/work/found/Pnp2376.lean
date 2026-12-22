/-
  T330 piece 2376. found/Pnp2376 -- splitting any string as a pair (cell 3, step (S0')).

  The certificate of the universal verifier is read as a pair (w, r) by splitE: pairs (0, b) give the bits of w,
  the first pair starting with 1 ends w and the rest is r; a string that ends early gives r empty. On a code
  enc w r (Pnp4) it gives (w, r) (splitE_enc). unenc_gen: the UNENC fragment (Pnp71) on any string s reaches its end
  within 2|s| + 3 steps with S = (splitE s).2, X = revApp (splitE s).1 X and every other register unchanged.
    * splitE, splitE_enc, cnt_u, unenc_gen.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2375
import found.Pnp71
import lib.Semi

namespace Found.Pnp2376

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Pnp70 (run1_pop_nil)
open Found.Pnp4 (dbl enc)
open Found.Pnp71 (unencP)
open Found.Pnp2345 (pop_after push_after jmp_after)

def splitE : List Bool -> Prod (List Bool) (List Bool)
  | [] => ([], [])
  | [false] => ([], [])
  | false :: b :: l => (b :: (splitE l).1, (splitE l).2)
  | [true] => ([], [])
  | true :: _ :: l => ([], l)

theorem splitE_enc (w : List Bool) : forall x : List Bool, splitE (enc x w) = (x, w) := by
  intro x
  induction x with
  | nil => rfl
  | cons b x ih =>
    show (b :: (splitE (enc x w)).1, (splitE (enc x w)).2) = (b :: x, w)
    rw [ih]

theorem cnt_u (N L M : Nat) (h : M <= N + 1 + 1 + 1 + 1 + (2 * L + 3)) : M <= N + (2 * (L + 1 + 1) + 3) := by
  have e : N + (2 * (L + 1 + 1) + 3) = N + 1 + 1 + 1 + 1 + (2 * L + 3) := by lib_nat
  rw [e]
  exact h

theorem unenc_gen (prog : List Ins) (o S X : Nat) (hf : Frag prog o (unencP S X)) (hSX : Nat.beq S X = false)
    (hXS : Nat.beq X S = false) : forall (s : List Bool) (N o0 : Nat) (x0 x : Nat -> List Bool),
    Runs prog N o0 x0 o x -> x S = s ->
    Exists fun M => Exists fun y => M <= N + (2 * s.length + 3) /\ Runs prog M o0 x0 (o + 7) y /\
      y S = (splitE s).2 /\ y X = revApp (splitE s).1 (x X) /\
      (forall i, Nat.beq i S = false -> Nat.beq i X = false -> y i = x i)
  | [], N, o0, x0, x, h, hx =>
    Exists.intro (N + 1) (Exists.intro x (And.intro (Nat.add_le_add_left (Nat.le_add_left 1 2) N)
      (And.intro (runs_seq _ _ _ _ _ _ _ _ _ h (run1_pop_nil prog o S (o + 7) (o + 1) (o + 6) (hf 0 _ rfl) x hx))
      (And.intro hx (And.intro rfl (fun _ _ _ => rfl))))))
  | [false], N, o0, x0, x, h, hx => by
    have s1 := pop_after prog _ o0 x0 _ _ h S (o + 7) (o + 1) (o + 6) (hf 0 _ rfl) false [] hx
    have s2 := runs_seq _ _ _ _ _ _ _ _ _ s1
      (run1_pop_nil prog (o + 1) S (o + 7) (o + 2) (o + 4) (hf 1 _ rfl) (upd x S []) (upd_same _ _ _))
    refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro s2 (And.intro (upd_same _ _ _)
      (And.intro ?_ ?_)))))
    · exact Nat.add_le_add_left (Nat.le_add_left 2 (2 * 1 + 1)) N
    · rw [upd_other _ S X _ hXS]
      rfl
    · intro i a _
      rw [upd_other _ S i _ a]
  | false :: b :: l, N, o0, x0, x, h, hx => by
    have s1 := pop_after prog _ o0 x0 _ _ h S (o + 7) (o + 1) (o + 6) (hf 0 _ rfl) false (b :: l) hx
    have s2 := pop_after prog _ o0 x0 _ _ s1 S (o + 7) (o + 2) (o + 4) (hf 1 _ rfl) b l (upd_same _ _ _)
    cases b with
    | false =>
      have s3 := push_after prog _ o0 x0 _ _ s2 X false (hf 2 _ rfl)
      have s4 := jmp_after prog _ o0 x0 _ _ s3 o (hf 3 _ rfl)
      have hS : upd (upd (upd x S (false :: l)) S l) X (false :: upd (upd x S (false :: l)) S l X) S = l := by
        rw [upd_other _ X S _ hSX, upd_same]
      cases unenc_gen prog o S X hf hSX hXS l _ o0 x0 _ s4 hS with
      | intro M hM =>
      cases hM with
      | intro y hy =>
      refine Exists.intro M (Exists.intro y (And.intro (cnt_u N l.length M hy.1) (And.intro hy.2.1
        (And.intro hy.2.2.1 (And.intro ?_ ?_)))))
      · rw [hy.2.2.2.1, upd_same, upd_other _ S X _ hXS, upd_other _ S X _ hXS]
        rfl
      · intro i a c
        rw [hy.2.2.2.2 i a c, upd_other _ X i _ c, upd_other _ S i _ a, upd_other _ S i _ a]
    | true =>
      have s3 := push_after prog _ o0 x0 _ _ s2 X true (hf 4 _ rfl)
      have s4 := jmp_after prog _ o0 x0 _ _ s3 o (hf 5 _ rfl)
      have hS : upd (upd (upd x S (true :: l)) S l) X (true :: upd (upd x S (true :: l)) S l X) S = l := by
        rw [upd_other _ X S _ hSX, upd_same]
      cases unenc_gen prog o S X hf hSX hXS l _ o0 x0 _ s4 hS with
      | intro M hM =>
      cases hM with
      | intro y hy =>
      refine Exists.intro M (Exists.intro y (And.intro (cnt_u N l.length M hy.1) (And.intro hy.2.1
        (And.intro hy.2.2.1 (And.intro ?_ ?_)))))
      · rw [hy.2.2.2.1, upd_same, upd_other _ S X _ hXS, upd_other _ S X _ hXS]
        rfl
      · intro i a c
        rw [hy.2.2.2.2 i a c, upd_other _ X i _ c, upd_other _ S i _ a, upd_other _ S i _ a]
  | [true], N, o0, x0, x, h, hx => by
    have s1 := pop_after prog _ o0 x0 _ _ h S (o + 7) (o + 1) (o + 6) (hf 0 _ rfl) true [] hx
    have s2 := runs_seq _ _ _ _ _ _ _ _ _ s1
      (run1_pop_nil prog (o + 6) S (o + 7) (o + 7) (o + 7) (hf 6 _ rfl) (upd x S []) (upd_same _ _ _))
    refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro s2 (And.intro (upd_same _ _ _)
      (And.intro ?_ ?_)))))
    · exact Nat.add_le_add_left (Nat.le_add_left 2 (2 * 1 + 1)) N
    · rw [upd_other _ S X _ hXS]
      rfl
    · intro i a _
      rw [upd_other _ S i _ a]
  | true :: b :: l, N, o0, x0, x, h, hx => by
    have s1 := pop_after prog _ o0 x0 _ _ h S (o + 7) (o + 1) (o + 6) (hf 0 _ rfl) true (b :: l) hx
    have s2 := pop_after prog _ o0 x0 _ _ s1 S (o + 7) (o + 7) (o + 7) (hf 6 _ rfl) b l (upd_same _ _ _)
    have e7 : Found.Pnp70.bsel b (o + 7) (o + 7) = o + 7 := by cases b <;> rfl
    rw [e7] at s2
    refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro s2 (And.intro (upd_same _ _ _)
      (And.intro ?_ ?_)))))
    · show N + 1 + 1 <= N + (2 * (l.length + 1 + 1) + 3)
      have e : N + (2 * (l.length + 1 + 1) + 3) = N + 1 + 1 + (2 * l.length + 5) := by lib_nat
      rw [e]
      exact Nat.le_add_right _ _
    · rw [upd_other _ S X _ hXS, upd_other _ S X _ hXS]
      rfl
    · intro i a _
      rw [upd_other _ S i _ a, upd_other _ S i _ a]

end Found.Pnp2376
#print axioms Found.Pnp2376.splitE
#print axioms Found.Pnp2376.splitE_enc
#print axioms Found.Pnp2376.cnt_u
#print axioms Found.Pnp2376.unenc_gen
