/-
  T330 piece 2375. found/Pnp2375 -- writing the doubled code of a string (cell 3, step (S0')).

  The input of the simulated verifier is enc y w = dbl y ++ [true, true] ++ w (Pnp4). dblP Z T (7 instructions)
  pops register Z bit by bit and pushes false, b on register T, so T receives dbl z reversed on top of what it held.
  dbl_run: from the start of the fragment with Z = z the run reaches its end within 4|z| + 1 steps with Z empty,
  T = revApp (dbl z) T and every other register unchanged.
    * dblP, cnt_d, dbl_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2373
import lib.Semi

namespace Found.Pnp2375

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Pnp70 (run1_pop_nil)
open Found.Pnp4 (dbl)
open Found.Pnp2345 (pop_after push_after jmp_after)

def dblP (Z T : Nat) : List Ins :=
  [.pop Z 7 1 4, .push T false, .push T false, .jmp 0, .push T false, .push T true, .jmp 0]

theorem cnt_d (N L M : Nat) (h : M <= N + 1 + 1 + 1 + 1 + 4 * L + 1) : M <= N + 4 * (L + 1) + 1 := by
  have e : N + 1 + 1 + 1 + 1 + 4 * L + 1 = N + 4 * (L + 1) + 1 := by lib_nat
  rw [e] at h
  exact h

theorem dbl_run (prog : List Ins) (o Z T : Nat) (hf : Frag prog o (dblP Z T)) (hZT : Nat.beq Z T = false)
    (hTZ : Nat.beq T Z = false) : forall (l : List Bool) (N o0 : Nat) (x0 x : Nat -> List Bool),
    Runs prog N o0 x0 o x -> x Z = l ->
    Exists fun M => Exists fun y => M <= N + 4 * l.length + 1 /\ Runs prog M o0 x0 (o + 7) y /\ y Z = [] /\
      y T = revApp (dbl l) (x T) /\ (forall i, Nat.beq i Z = false -> Nat.beq i T = false -> y i = x i)
  | [], N, o0, x0, x, h, hx =>
    Exists.intro (N + 1) (Exists.intro x (And.intro (Nat.le_refl _)
      (And.intro (runs_seq _ _ _ _ _ _ _ _ _ h (run1_pop_nil prog o Z (o + 7) (o + 1) (o + 4) (hf 0 _ rfl) x hx))
      (And.intro hx (And.intro rfl (fun _ _ _ => rfl))))))
  | b :: l, N, o0, x0, x, h, hx => by
    have s1 := pop_after prog _ o0 x0 _ _ h Z (o + 7) (o + 1) (o + 4) (hf 0 _ rfl) b l hx
    cases b with
    | false =>
      have s2 := push_after prog _ o0 x0 _ _ s1 T false (hf 1 _ rfl)
      have s3 := push_after prog _ o0 x0 _ _ s2 T false (hf 2 _ rfl)
      have s4 := jmp_after prog _ o0 x0 _ _ s3 o (hf 3 _ rfl)
      have hS : upd (upd (upd x Z l) T (false :: upd x Z l T)) T
          (false :: upd (upd x Z l) T (false :: upd x Z l T) T) Z = l := by
        rw [upd_other _ T Z _ hZT, upd_other _ T Z _ hZT, upd_same]
      cases dbl_run prog o Z T hf hZT hTZ l _ o0 x0 _ s4 hS with
      | intro M hM =>
      cases hM with
      | intro y hy =>
      refine Exists.intro M (Exists.intro y (And.intro (cnt_d N l.length M hy.1) (And.intro hy.2.1
        (And.intro hy.2.2.1 (And.intro ?_ ?_)))))
      · rw [hy.2.2.2.1, upd_same, upd_same, upd_other _ Z T _ hTZ]
        rfl
      · intro i a c
        rw [hy.2.2.2.2 i a c, upd_other _ T i _ c, upd_other _ T i _ c, upd_other _ Z i _ a]
    | true =>
      have s2 := push_after prog _ o0 x0 _ _ s1 T false (hf 4 _ rfl)
      have s3 := push_after prog _ o0 x0 _ _ s2 T true (hf 5 _ rfl)
      have s4 := jmp_after prog _ o0 x0 _ _ s3 o (hf 6 _ rfl)
      have hS : upd (upd (upd x Z l) T (false :: upd x Z l T)) T
          (true :: upd (upd x Z l) T (false :: upd x Z l T) T) Z = l := by
        rw [upd_other _ T Z _ hZT, upd_other _ T Z _ hZT, upd_same]
      cases dbl_run prog o Z T hf hZT hTZ l _ o0 x0 _ s4 hS with
      | intro M hM =>
      cases hM with
      | intro y hy =>
      refine Exists.intro M (Exists.intro y (And.intro (cnt_d N l.length M hy.1) (And.intro hy.2.1
        (And.intro hy.2.2.1 (And.intro ?_ ?_)))))
      · rw [hy.2.2.2.1, upd_same, upd_same, upd_other _ Z T _ hTZ]
        rfl
      · intro i a c
        rw [hy.2.2.2.2 i a c, upd_other _ T i _ c, upd_other _ T i _ c, upd_other _ Z i _ a]

end Found.Pnp2375
#print axioms Found.Pnp2375.dblP
#print axioms Found.Pnp2375.cnt_d
#print axioms Found.Pnp2375.dbl_run
