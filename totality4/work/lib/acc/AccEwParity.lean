/-
  lib/acc/AccEwParity.lean — T46 shared library, P vs NP cell 4 (A3-EW), step A5d2: the one-round failure count of
  the Razborov–Smolensky OR over F_2. For a 0/1 vector y with a true entry, exactly half of the masks a ∈ {0,1}^|y|
  have even parity a · y (par_half), so one random parity misses the OR with probability 1/2.
    dotB, orL           mask parity a · y over F_2, some entry true
    cnt_compl           #{¬f} + #{f} = |ws|
    par_half            orL y ⇒ 2 · #{a : a · y = 0} = 2^|y|
    par_zero            y all false ⇒ every mask has parity 0
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccEwDegOps

namespace LibAccEwParity
open LibAccEwSplit LibAccEwHit LibAccEwSZ

def dotB : List Bool → List Bool → Bool
  | [], _ => false
  | _ :: _, [] => false
  | a :: as, b :: ys => xor (a && b) (dotB as ys)

def orL : List Bool → Bool
  | [] => false
  | b :: y => b || orL y

theorem cnt_compl (f : List Bool → Bool) : ∀ ws : List (List Bool), cntT (fun a => !f a) ws + cntT f ws = ws.length
  | [] => rfl
  | w :: ws => by
    show cntT (fun a => !f a) ws + (match !f w with | true => 1 | false => 0) + (cntT f ws + (match f w with | true => 1 | false => 0)) = ws.length + 1
    rw [← cnt_compl f ws]
    cases f w
    · show _ + 1 + (_ + 0) = _; lib_nat
    · show _ + 0 + (_ + 1) = _; lib_nat

/-- **Half of the masks have even parity.** -/
theorem par_half : ∀ y : List Bool, orL y = true → 2 * cntT (fun a => !dotB a y) (cube y.length) = 2 ^ y.length
  | [], h => Bool.noConfusion h
  | b :: y, h => by
    show 2 * cntT (fun a => !dotB a (b :: y)) (cube (y.length + 1)) = 2 ^ y.length * 2
    rw [cnt_cube_succ]
    have e0 : cntT (sh false (fun a => !dotB a (b :: y))) (cube y.length) = cntT (fun a => !dotB a y) (cube y.length) :=
      cnt_ext _ _ _ (fun a _ => by
        show (!xor (false && b) (dotB a y)) = !dotB a y
        cases dotB a y <;> rfl)
    rw [e0]
    cases b with
    | true =>
      have e1 : cntT (sh true (fun a => !dotB a (true :: y))) (cube y.length) = cntT (fun a => dotB a y) (cube y.length) :=
        cnt_ext _ _ _ (fun a _ => by
          show (!xor (true && true) (dotB a y)) = dotB a y
          cases dotB a y <;> rfl)
      rw [e1, cnt_compl, LibAccEwAvg.len_cube]
      exact Nat.mul_comm _ _
    | false =>
      have e1 : cntT (sh true (fun a => !dotB a (false :: y))) (cube y.length) = cntT (fun a => !dotB a y) (cube y.length) :=
        cnt_ext _ _ _ (fun a _ => by
          show (!xor (true && false) (dotB a y)) = !dotB a y
          cases dotB a y <;> rfl)
      rw [e1]
      have ih := par_half y h
      rw [← ih]
      generalize cntT (fun a => !dotB a y) (cube y.length) = c
      lib_nat

/-- all-false inputs: every mask has parity 0. -/
theorem par_zero : ∀ (y a : List Bool), orL y = false → dotB a y = false
  | [], a, _ => by cases a <;> rfl
  | _ :: _, [], _ => rfl
  | b :: y, c :: a, h => by
    have h' : (b || orL y) = false := h
    cases b with
    | true => exact Bool.noConfusion h'
    | false =>
      show xor (c && false) (dotB a y) = false
      rw [par_zero y a h']
      cases c <;> rfl

end LibAccEwParity

#print axioms LibAccEwParity.cnt_compl
#print axioms LibAccEwParity.par_half
#print axioms LibAccEwParity.par_zero
