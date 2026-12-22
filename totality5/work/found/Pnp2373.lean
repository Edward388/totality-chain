/-
  T330 piece 2373. found/Pnp2373 -- reading a certificate as a record (cell 3, step (S0')).

  nrmP S T (10 instructions) reads register S two bits at a time as record entries (0 = none, 1 b = some b; a final
  lone 1 is dropped) and pushes their codes on register T, so T receives rcode (nrm l) (Pnp2372) reversed on top of
  what it held. nrm_run: from the start of the fragment with S = l the run reaches its end within 3|l| + 2 steps
  with S empty, T = revApp (rcode (nrm l)) T and every other register unchanged.
    * nrmP, cnt_f, cnt_t, nrm_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2372
import lib.Semi

namespace Found.Pnp2373

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Pnp70 (run1_pop_nil)
open Found.Pnp2338 (rcode)
open Found.Pnp2345 (pop_after push_after jmp_after)
open Found.Pnp2372 (nrm)

def nrmP (S T : Nat) : List Ins :=
  [.pop S 10 1 3, .push T false, .jmp 0, .pop S 10 4 7, .push T true, .push T false, .jmp 0, .push T true,
    .push T true, .jmp 0]

theorem cnt_f (N L M : Nat) (h : M <= N + 1 + 1 + 1 + 3 * L + 2) : M <= N + 3 * (L + 1) + 2 := by
  have e : N + 1 + 1 + 1 + 3 * L + 2 = N + 3 * (L + 1) + 2 := by lib_nat
  rw [e] at h
  exact h

theorem cnt_t (N L M : Nat) (h : M <= N + 1 + 1 + 1 + 1 + 1 + 3 * L + 2) : M <= N + 3 * (L + 1 + 1) + 2 := by
  have e : N + 3 * (L + 1 + 1) + 2 = N + 1 + 1 + 1 + 1 + 1 + 3 * L + 2 + 1 := by lib_nat
  rw [e]
  exact Nat.le_succ_of_le h

theorem nrm_run (prog : List Ins) (o S T : Nat) (hf : Frag prog o (nrmP S T)) (hST : Nat.beq S T = false)
    (hTS : Nat.beq T S = false) : forall (l : List Bool) (N o0 : Nat) (x0 x : Nat -> List Bool),
    Runs prog N o0 x0 o x -> x S = l ->
    Exists fun M => Exists fun y => M <= N + 3 * l.length + 2 /\ Runs prog M o0 x0 (o + 10) y /\ y S = [] /\
      y T = revApp (rcode (nrm l)) (x T) /\ (forall i, Nat.beq i S = false -> Nat.beq i T = false -> y i = x i)
  | [], N, o0, x0, x, h, hx =>
    Exists.intro (N + 1) (Exists.intro x (And.intro (Nat.add_le_add_left (Nat.le_succ 1) N)
      (And.intro (runs_seq _ _ _ _ _ _ _ _ _ h (run1_pop_nil prog o S (o + 10) (o + 1) (o + 3) (hf 0 _ rfl) x hx))
      (And.intro hx (And.intro rfl (fun _ _ _ => rfl))))))
  | false :: l, N, o0, x0, x, h, hx => by
    have s1 := pop_after prog _ o0 x0 _ _ h S (o + 10) (o + 1) (o + 3) (hf 0 _ rfl) false l hx
    have s2 := push_after prog _ o0 x0 _ _ s1 T false (hf 1 _ rfl)
    have s3 := jmp_after prog _ o0 x0 _ _ s2 o (hf 2 _ rfl)
    have hS : upd (upd x S l) T (false :: upd x S l T) S = l := by
      rw [upd_other _ T S _ hST, upd_same]
    cases nrm_run prog o S T hf hST hTS l _ o0 x0 _ s3 hS with
    | intro M hM =>
    cases hM with
    | intro y hy =>
    refine Exists.intro M (Exists.intro y (And.intro (cnt_f N l.length M hy.1) (And.intro hy.2.1
      (And.intro hy.2.2.1 (And.intro ?_ ?_)))))
    · rw [hy.2.2.2.1, upd_same, upd_other _ S T _ hTS]
      rfl
    · intro i a b
      rw [hy.2.2.2.2 i a b, upd_other _ T i _ b, upd_other _ S i _ a]
  | [true], N, o0, x0, x, h, hx => by
    have s1 := pop_after prog _ o0 x0 _ _ h S (o + 10) (o + 1) (o + 3) (hf 0 _ rfl) true [] hx
    have s2 := runs_seq _ _ _ _ _ _ _ _ _ s1
      (run1_pop_nil prog (o + 3) S (o + 10) (o + 4) (o + 7) (hf 3 _ rfl) (upd x S []) (upd_same _ _ _))
    refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro s2 (And.intro (upd_same _ _ _)
      (And.intro ?_ ?_)))))
    · exact Nat.add_le_add_right (Nat.le_add_right N (3 * 1)) 2
    · rw [upd_other _ S T _ hTS]
      rfl
    · intro i a _
      rw [upd_other _ S i _ a]
  | true :: b :: l, N, o0, x0, x, h, hx => by
    have s1 := pop_after prog _ o0 x0 _ _ h S (o + 10) (o + 1) (o + 3) (hf 0 _ rfl) true (b :: l) hx
    have s2 := pop_after prog _ o0 x0 _ _ s1 S (o + 10) (o + 4) (o + 7) (hf 3 _ rfl) b l (upd_same _ _ _)
    cases b with
    | false =>
      have s3 := push_after prog _ o0 x0 _ _ s2 T true (hf 4 _ rfl)
      have s4 := push_after prog _ o0 x0 _ _ s3 T false (hf 5 _ rfl)
      have s5 := jmp_after prog _ o0 x0 _ _ s4 o (hf 6 _ rfl)
      have hS : upd (upd (upd (upd x S (false :: l)) S l) T (true :: upd (upd x S (false :: l)) S l T)) T
          (false :: upd (upd (upd x S (false :: l)) S l) T (true :: upd (upd x S (false :: l)) S l T) T) S = l := by
        rw [upd_other _ T S _ hST, upd_other _ T S _ hST, upd_same]
      cases nrm_run prog o S T hf hST hTS l _ o0 x0 _ s5 hS with
      | intro M hM =>
      cases hM with
      | intro y hy =>
      refine Exists.intro M (Exists.intro y (And.intro (cnt_t N l.length M hy.1) (And.intro hy.2.1
        (And.intro hy.2.2.1 (And.intro ?_ ?_)))))
      · rw [hy.2.2.2.1, upd_same, upd_same, upd_other _ S T _ hTS, upd_other _ S T _ hTS]
        rfl
      · intro i a c
        rw [hy.2.2.2.2 i a c, upd_other _ T i _ c, upd_other _ T i _ c, upd_other _ S i _ a, upd_other _ S i _ a]
    | true =>
      have s3 := push_after prog _ o0 x0 _ _ s2 T true (hf 7 _ rfl)
      have s4 := push_after prog _ o0 x0 _ _ s3 T true (hf 8 _ rfl)
      have s5 := jmp_after prog _ o0 x0 _ _ s4 o (hf 9 _ rfl)
      have hS : upd (upd (upd (upd x S (true :: l)) S l) T (true :: upd (upd x S (true :: l)) S l T)) T
          (true :: upd (upd (upd x S (true :: l)) S l) T (true :: upd (upd x S (true :: l)) S l T) T) S = l := by
        rw [upd_other _ T S _ hST, upd_other _ T S _ hST, upd_same]
      cases nrm_run prog o S T hf hST hTS l _ o0 x0 _ s5 hS with
      | intro M hM =>
      cases hM with
      | intro y hy =>
      refine Exists.intro M (Exists.intro y (And.intro (cnt_t N l.length M hy.1) (And.intro hy.2.1
        (And.intro hy.2.2.1 (And.intro ?_ ?_)))))
      · rw [hy.2.2.2.1, upd_same, upd_same, upd_other _ S T _ hTS, upd_other _ S T _ hTS]
        rfl
      · intro i a c
        rw [hy.2.2.2.2 i a c, upd_other _ T i _ c, upd_other _ T i _ c, upd_other _ S i _ a, upd_other _ S i _ a]

end Found.Pnp2373
#print axioms Found.Pnp2373.nrmP
#print axioms Found.Pnp2373.cnt_f
#print axioms Found.Pnp2373.cnt_t
#print axioms Found.Pnp2373.nrm_run
