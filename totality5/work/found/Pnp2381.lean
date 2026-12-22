/-
  T330 piece 2381. found/Pnp2381 -- copying unary fields with and without a bound (cell 3, step (S0')).

  The code reader of the universal verifier copies the unary fields 1^t 0 of the program code from register A to
  register B. unrP A B xB (5 instructions) copies one field; on a string that does not start with a field it goes to
  the exit xB. untL A B T xB (7 instructions) copies one field while it pops register T = 1^j once for every 1, and
  clears T at the end; a field longer than j, or no field, goes to xB. unr_run, untl_run give the end state and a step
  bound in each case (UnrOut, UntOut on readU of Pnp2380).
    * unrP, UnrOut, cnt3, unr_run, untL, UntB, UntOut, cnt4, untl_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2380
import lib.Semi

namespace Found.Pnp2381

set_option autoImplicit false

open Found.Pnp20 (Ins upd revApp upd_same upd_other)
open Found.Pnp21 (Frag Runs runs_seq)
open Found.Pnp23 (tr)
open Found.Pnp70 (run1_pop_nil)
open Found.Pnp238 (unC)
open Found.Pnp2345 (pop_after push_after jmp_after)
open Found.Pnp2380 (readU)

def unrP (A B xB : Nat) : List Ins := [.pop A xB 1 3, .push B false, .jmp 5, .push B true, .jmp 0]

/-- The outcome of copying one unary field. -/
def UnrOut (prog : List Ins) (o0 : Nat) (x0 : Nat -> List Bool) (N o xB A B L : Nat) (x : Nat -> List Bool) :
    Option (Prod Nat (List Bool)) -> Prop
  | none => Exists fun M => Exists fun y => M <= N + 3 * L + 1 /\ Runs prog M o0 x0 (o + xB) y
  | some (t, s) => Exists fun M => Exists fun y => M <= N + 3 * L + 1 /\ Runs prog M o0 x0 (o + 5) y /\
      y A = s /\ y B = revApp (unC t) (x B) /\ (forall i, Nat.beq i A = false -> Nat.beq i B = false -> y i = x i)

theorem cnt3 (N L M : Nat) (h : M <= N + 1 + 1 + 1 + 3 * L + 1) : M <= N + 3 * (L + 1) + 1 := by
  have e : N + 1 + 1 + 1 + 3 * L + 1 = N + 3 * (L + 1) + 1 := by lib_nat
  rw [e] at h
  exact h

theorem unr_run (prog : List Ins) (o A B xB : Nat) (hf : Frag prog o (unrP A B xB)) (hAB : Nat.beq A B = false)
    (hBA : Nat.beq B A = false) : forall (l : List Bool) (N o0 : Nat) (x0 x : Nat -> List Bool),
    Runs prog N o0 x0 o x -> x A = l -> UnrOut prog o0 x0 N o xB A B l.length x (readU l)
  | [], N, o0, x0, x, h, hx =>
    Exists.intro (N + 1) (Exists.intro x (And.intro (Nat.le_refl _)
      (runs_seq _ _ _ _ _ _ _ _ _ h (run1_pop_nil prog o A (o + xB) (o + 1) (o + 3) (hf 0 _ rfl) x hx))))
  | false :: s, N, o0, x0, x, h, hx => by
    have s1 := pop_after prog _ o0 x0 _ _ h A (o + xB) (o + 1) (o + 3) (hf 0 _ rfl) false s hx
    have s2 := push_after prog _ o0 x0 _ _ s1 B false (hf 1 _ rfl)
    have s3 := jmp_after prog _ o0 x0 _ _ s2 (o + 5) (hf 2 _ rfl)
    refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro s3 (And.intro ?_ (And.intro ?_ ?_)))))
    · show N + 1 + 1 + 1 <= N + 3 * (s.length + 1) + 1
      have e : N + 3 * (s.length + 1) + 1 = N + 1 + 1 + 1 + (3 * s.length + 1) := by lib_nat
      rw [e]
      exact Nat.le_add_right _ _
    · rw [upd_other _ B A _ hAB, upd_same]
    · rw [upd_same, upd_other _ A B _ hBA]
      rfl
    · intro i a b
      rw [upd_other _ B i _ b, upd_other _ A i _ a]
  | true :: r, N, o0, x0, x, h, hx => by
    have s1 := pop_after prog _ o0 x0 _ _ h A (o + xB) (o + 1) (o + 3) (hf 0 _ rfl) true r hx
    have s2 := push_after prog _ o0 x0 _ _ s1 B true (hf 3 _ rfl)
    have s3 := jmp_after prog _ o0 x0 _ _ s2 o (hf 4 _ rfl)
    have hA : upd (upd x A r) B (true :: upd x A r B) A = r := by rw [upd_other _ B A _ hAB, upd_same]
    have ih := unr_run prog o A B xB hf hAB hBA r _ o0 x0 _ s3 hA
    show UnrOut prog o0 x0 N o xB A B (r.length + 1) x (match readU r with
      | none => none
      | some (k, s) => some (k + 1, s))
    cases hr : readU r with
    | none =>
      rw [hr] at ih
      cases ih with
      | intro M hM =>
      cases hM with
      | intro y hy => exact Exists.intro M (Exists.intro y (And.intro (cnt3 N r.length M hy.1) hy.2))
    | some v =>
      cases v with
      | mk t s =>
      rw [hr] at ih
      cases ih with
      | intro M hM =>
      cases hM with
      | intro y hy =>
      refine Exists.intro M (Exists.intro y (And.intro (cnt3 N r.length M hy.1) (And.intro hy.2.1
        (And.intro hy.2.2.1 (And.intro ?_ ?_)))))
      · rw [hy.2.2.2.1, upd_same, upd_other _ A B _ hBA]
        rfl
      · intro i a b
        rw [hy.2.2.2.2 i a b, upd_other _ B i _ b, upd_other _ A i _ a]


def untL (A B T xB : Nat) : List Ins :=
  [.pop A xB 1 4, .push B false, .pop T 3 2 2, .jmp 7, .push B true, .pop T xB 6 6, .jmp 0]

/-- The outcome for a field t with rest s; b says whether t is at most the bound. -/
def UntB (prog : List Ins) (o0 : Nat) (x0 : Nat -> List Bool) (N o xB A B T L j : Nat) (x : Nat -> List Bool)
    (t : Nat) (s : List Bool) : Bool -> Prop
  | true => Exists fun M => Exists fun y => M <= N + 4 * L + j + 3 /\ Runs prog M o0 x0 (o + 7) y /\
      y A = s /\ y B = revApp (unC t) (x B) /\ y T = [] /\
      (forall i, Nat.beq i A = false -> Nat.beq i B = false -> Nat.beq i T = false -> y i = x i)
  | false => Exists fun M => Exists fun y => M <= N + 4 * L + j + 3 /\ Runs prog M o0 x0 (o + xB) y

/-- The outcome of copying one unary field against the bound j held in T. -/
def UntOut (prog : List Ins) (o0 : Nat) (x0 : Nat -> List Bool) (N o xB A B T L j : Nat) (x : Nat -> List Bool) :
    Option (Prod Nat (List Bool)) -> Prop
  | none => Exists fun M => Exists fun y => M <= N + 4 * L + j + 3 /\ Runs prog M o0 x0 (o + xB) y
  | some (t, s) => UntB prog o0 x0 N o xB A B T L j x t s (Nat.ble t j)

theorem cnt4 (N L j M : Nat) (h : M <= N + 1 + 1 + 1 + 1 + 4 * L + j + 3) : M <= N + 4 * (L + 1) + (j + 1) + 3 := by
  have e : N + 4 * (L + 1) + (j + 1) + 3 = N + 1 + 1 + 1 + 1 + 4 * L + j + 3 + 1 := by lib_nat
  rw [e]
  exact Nat.le_succ_of_le h

theorem untl_run (prog : List Ins) (o A B T xB : Nat) (hf : Frag prog o (untL A B T xB)) (hAB : Nat.beq A B = false)
    (hBA : Nat.beq B A = false) (hAT : Nat.beq A T = false) (hTA : Nat.beq T A = false) (hBT : Nat.beq B T = false)
    (hTB : Nat.beq T B = false) : forall (l : List Bool) (j N o0 : Nat) (x0 x : Nat -> List Bool),
    Runs prog N o0 x0 o x -> x A = l -> x T = tr j -> UntOut prog o0 x0 N o xB A B T l.length j x (readU l)
  | [], j, N, o0, x0, x, h, hx, _ => by
    have e : N + 4 * 0 + j + 3 = N + 1 + (j + 2) := by lib_nat
    have b : N + 1 <= N + 4 * 0 + j + 3 := by
      rw [e]
      exact Nat.le_add_right _ _
    exact Exists.intro (N + 1) (Exists.intro x (And.intro b
      (runs_seq _ _ _ _ _ _ _ _ _ h (run1_pop_nil prog o A (o + xB) (o + 1) (o + 4) (hf 0 _ rfl) x hx))))
  | false :: s, j, N, o0, x0, x, h, hx, hT => by
    have s1 := pop_after prog _ o0 x0 _ _ h A (o + xB) (o + 1) (o + 4) (hf 0 _ rfl) false s hx
    have s2 := push_after prog _ o0 x0 _ _ s1 B false (hf 1 _ rfl)
    have s3 := Found.Pnp2349.clr_after prog _ o0 x0 _ _ s2 T (Found.Pnp2349.frag1 prog (o + 2) _ (hf 2 _ rfl))
    have s4 := jmp_after prog _ o0 x0 _ _ s3 (o + 7) (hf 3 _ rfl)
    have eT : upd (upd x A s) B (false :: upd x A s B) T = tr j := by
      rw [upd_other _ B T _ hTB, upd_other _ A T _ hTA, hT]
    rw [eT, Found.Pnp23.tr_len] at s4
    show UntB prog o0 x0 N o xB A B T (s.length + 1) j x 0 s true
    refine Exists.intro _ (Exists.intro _ (And.intro ?_ (And.intro s4 (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))))
    · show N + 1 + 1 + (j + 1) + 1 <= N + 4 * (s.length + 1) + j + 3
      have e : N + 4 * (s.length + 1) + j + 3 = N + 1 + 1 + (j + 1) + 1 + (4 * s.length + 3) := by lib_nat
      rw [e]
      exact Nat.le_add_right _ _
    · rw [upd_other _ T A _ hAT, upd_other _ B A _ hAB, upd_same]
    · rw [upd_other _ T B _ hBT, upd_same, upd_other _ A B _ hBA]
      rfl
    · exact upd_same _ _ _
    · intro i a b c
      rw [upd_other _ T i _ c, upd_other _ B i _ b, upd_other _ A i _ a]
  | true :: r, j, N, o0, x0, x, h, hx, hT => by
    have s1 := pop_after prog _ o0 x0 _ _ h A (o + xB) (o + 1) (o + 4) (hf 0 _ rfl) true r hx
    have s2 := push_after prog _ o0 x0 _ _ s1 B true (hf 4 _ rfl)
    have eT : upd (upd x A r) B (true :: upd x A r B) T = tr j := by
      rw [upd_other _ B T _ hTB, upd_other _ A T _ hTA, hT]
    show UntOut prog o0 x0 N o xB A B T (r.length + 1) j x (match readU r with
      | none => none
      | some (k, s) => some (k + 1, s))
    cases j with
    | zero =>
      have s3 := runs_seq _ _ _ _ _ _ _ _ _ s2
        (run1_pop_nil prog (o + 5) T (o + xB) (o + 6) (o + 6) (hf 5 _ rfl) _ eT)
      have bnd : N + 1 + 1 + 1 <= N + 4 * (r.length + 1) + 0 + 3 := by
        have e : N + 4 * (r.length + 1) + 0 + 3 = N + 1 + 1 + 1 + (4 * r.length + 4) := by lib_nat
        rw [e]
        exact Nat.le_add_right _ _
      cases readU r with
      | none => exact Exists.intro _ (Exists.intro _ (And.intro bnd s3))
      | some v =>
        cases v with
        | mk t s =>
        show UntB prog o0 x0 N o xB A B T (r.length + 1) 0 x (t + 1) s false
        exact Exists.intro _ (Exists.intro _ (And.intro bnd s3))
    | succ j =>
      have s3 := pop_after prog _ o0 x0 _ _ s2 T (o + xB) (o + 6) (o + 6) (hf 5 _ rfl) true (tr j) eT
      have e6 : Found.Pnp70.bsel true (o + 6) (o + 6) = o + 6 := rfl
      rw [e6] at s3
      have s4 := jmp_after prog _ o0 x0 _ _ s3 o (hf 6 _ rfl)
      have hA : upd (upd (upd x A r) B (true :: upd x A r B)) T (tr j) A = r := by
        rw [upd_other _ T A _ hAT, upd_other _ B A _ hAB, upd_same]
      have ih := untl_run prog o A B T xB hf hAB hBA hAT hTA hBT hTB r j _ o0 x0 _ s4 hA (upd_same _ _ _)
      cases hr : readU r with
      | none =>
        rw [hr] at ih
        cases ih with
        | intro M hM =>
        cases hM with
        | intro y hy => exact Exists.intro M (Exists.intro y (And.intro (cnt4 N r.length j M hy.1) hy.2))
      | some v =>
        cases v with
        | mk t s =>
        rw [hr] at ih
        have ih2 : UntB prog o0 x0 _ (o) xB A B T r.length j _ t s (Nat.ble t j) := ih
        show UntB prog o0 x0 N o xB A B T (r.length + 1) (j + 1) x (t + 1) s (Nat.ble t j)
        cases hb : Nat.ble t j with
        | false =>
          rw [hb] at ih2
          cases ih2 with
          | intro M hM =>
          cases hM with
          | intro y hy => exact Exists.intro M (Exists.intro y (And.intro (cnt4 N r.length j M hy.1) hy.2))
        | true =>
          rw [hb] at ih2
          cases ih2 with
          | intro M hM =>
          cases hM with
          | intro y hy =>
          refine Exists.intro M (Exists.intro y (And.intro (cnt4 N r.length j M hy.1) (And.intro hy.2.1
            (And.intro hy.2.2.1 (And.intro ?_ (And.intro hy.2.2.2.2.1 ?_))))))
          · rw [hy.2.2.2.1, upd_other _ T B _ hBT, upd_same, upd_other _ A B _ hBA]
            rfl
          · intro i a b c
            rw [hy.2.2.2.2.2 i a b c, upd_other _ T i _ c, upd_other _ B i _ b, upd_other _ A i _ a]

end Found.Pnp2381

#print axioms Found.Pnp2381.cnt3
#print axioms Found.Pnp2381.unr_run
#print axioms Found.Pnp2381.cnt4
#print axioms Found.Pnp2381.untl_run
