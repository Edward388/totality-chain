/-
  lib/acc/AccYInterp3.lean — T46 shared library (round 1463): every function on {0,1}^n with values in F_3 is a
  combination of the +-1 basis: for every f there is a coefficient function c with
  f x = sum over all subsets U of c(U) * y_U(x) for every 0/1 vector x of length n (interp_y). Proof by recursion on
  n: from the two halves f(0, .) and f(1, .) the coefficients are c(0U) = 2 c0(U) - c1(U), c(1U) = c1(U) - c0(U).
    sumZ, sumZ_app, sumZ_map, sumZ_add, sumZ_scale, sY, interp_y
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccYBasis3

namespace LibAccYInterp3
open LibAccAnf LibAccAnf3 LibAccAnfIvl LibAccAnfOr LibAccAnfMod3 LibAccYBasis3

def sumZ (f : List Bool → Z3) : List (List Bool) → Z3
  | [] => .z0
  | U :: A => add3 (f U) (sumZ f A)

theorem sumZ_app (f : List Bool → Z3) : ∀ A B : List (List Bool), sumZ f (A ++ B) = add3 (sumZ f A) (sumZ f B)
  | [], _ => rfl
  | U :: A, B => by
    show add3 (f U) (sumZ f (A ++ B)) = add3 (add3 (f U) (sumZ f A)) (sumZ f B)
    rw [sumZ_app f A B, add3_assoc]

theorem sumZ_map (f : List Bool → Z3) (h : Bool) : ∀ A : List (List Bool),
    sumZ f (mapF (List.cons h) A) = sumZ (fun U => f (h :: U)) A
  | [] => rfl
  | U :: A => by
    show add3 (f (h :: U)) (sumZ f (mapF (List.cons h) A)) = _
    rw [sumZ_map f h A]; rfl

theorem sumZ_congr (f g : List Bool → Z3) (e : ∀ U, f U = g U) : ∀ A : List (List Bool), sumZ f A = sumZ g A
  | [] => rfl
  | U :: A => by show add3 (f U) (sumZ f A) = add3 (g U) (sumZ g A); rw [e U, sumZ_congr f g e A]

theorem sumZ_add (f g : List Bool → Z3) : ∀ A : List (List Bool),
    sumZ (fun U => add3 (f U) (g U)) A = add3 (sumZ f A) (sumZ g A)
  | [] => rfl
  | U :: A => by
    show add3 (add3 (f U) (g U)) (sumZ (fun U => add3 (f U) (g U)) A) = add3 (add3 (f U) (sumZ f A)) (add3 (g U) (sumZ g A))
    rw [sumZ_add f g A]
    cases f U <;> cases g U <;> cases sumZ f A <;> cases sumZ g A <;> rfl

theorem sumZ_scale (a : Z3) (f : List Bool → Z3) : ∀ A : List (List Bool),
    sumZ (fun U => mul3 a (f U)) A = mul3 a (sumZ f A)
  | [] => by cases a <;> rfl
  | U :: A => by
    show add3 (mul3 a (f U)) (sumZ (fun U => mul3 a (f U)) A) = mul3 a (add3 (f U) (sumZ f A))
    rw [sumZ_scale a f A, mul_add3]

/-- the y-combination with coefficients c at x. -/
def sY (n : Nat) (c : List Bool → Z3) (x : List Bool) : Z3 := sumZ (fun U => mul3 (c U) (yv U x)) (allV n)

theorem sY_cons (n : Nat) (c : List Bool → Z3) (b : Bool) (x : List Bool) :
    sY (n + 1) c (b :: x) = add3 (sY n (fun U => c (false :: U)) x) (mul3 (add3 .z1 (b3 b)) (sY n (fun U => c (true :: U)) x)) := by
  show sumZ (fun U => mul3 (c U) (yv U (b :: x))) (mapF (List.cons false) (allV n) ++ mapF (List.cons true) (allV n)) = _
  rw [sumZ_app, sumZ_map, sumZ_map,
    sumZ_congr (fun U => mul3 (c (true :: U)) (yv (true :: U) (b :: x)))
      (fun U => mul3 (add3 .z1 (b3 b)) (mul3 (c (true :: U)) (yv U x))) (fun U => by
        show mul3 (c (true :: U)) (mul3 (add3 .z1 (b3 b)) (yv U x)) = mul3 (add3 .z1 (b3 b)) (mul3 (c (true :: U)) (yv U x))
        cases c (true :: U) <;> cases b <;> cases yv U x <;> rfl) (allV n),
    sumZ_scale]
  rfl

theorem neg_sumZ (c : List Bool → Z3) (x : List Bool) (n : Nat) :
    sumZ (fun U => neg3 (mul3 (c U) (yv U x))) (allV n) = neg3 (sumZ (fun U => mul3 (c U) (yv U x)) (allV n)) := by
  have g : ∀ A : List (List Bool), sumZ (fun U => neg3 (mul3 (c U) (yv U x))) A = neg3 (sumZ (fun U => mul3 (c U) (yv U x)) A) := by
    intro A
    induction A with
    | nil => rfl
    | cons U A ih =>
      show add3 (neg3 (mul3 (c U) (yv U x))) (sumZ _ A) = neg3 (add3 (mul3 (c U) (yv U x)) (sumZ _ A))
      rw [ih]
      cases mul3 (c U) (yv U x) <;> cases sumZ (fun U => mul3 (c U) (yv U x)) A <;> rfl
  exact g (allV n)

/-- **every F_3-valued function on {0,1}^n is a combination of the +-1 basis.** -/
theorem interp_y : ∀ (n : Nat) (f : List Bool → Z3), Exists fun c : List Bool → Z3 =>
    ∀ x : List Bool, x.length = n → f x = sY n c x
  | 0, f => ⟨fun _ => f [], fun x hx => by
      match x, hx with
      | [], _ => show f [] = add3 (mul3 (f []) .z1) .z0; cases f [] <;> rfl⟩
  | n + 1, f => by
    obtain ⟨c0, h0⟩ := interp_y n (fun x => f (false :: x))
    obtain ⟨c1, h1⟩ := interp_y n (fun x => f (true :: x))
    refine ⟨fun U => match U with
      | [] => .z0
      | false :: V => add3 (add3 (c0 V) (c0 V)) (neg3 (c1 V))
      | true :: V => add3 (c1 V) (neg3 (c0 V)), fun x hx => ?_⟩
    match x, hx with
    | b :: x', hx' =>
      have hl : x'.length = n := Nat.succ.inj hx'
      rw [sY_cons]
      have eA : sY n (fun V => add3 (add3 (c0 V) (c0 V)) (neg3 (c1 V))) x' =
          add3 (add3 (sY n c0 x') (sY n c0 x')) (neg3 (sY n c1 x')) := by
        unfold sY
        rw [← neg_sumZ c1 x' n, ← sumZ_add, ← sumZ_add]
        exact sumZ_congr _ _ (fun V => by
          show mul3 (add3 (add3 (c0 V) (c0 V)) (neg3 (c1 V))) (yv V x') =
            add3 (add3 (mul3 (c0 V) (yv V x')) (mul3 (c0 V) (yv V x'))) (neg3 (mul3 (c1 V) (yv V x')))
          cases c0 V <;> cases c1 V <;> cases yv V x' <;> rfl) _
      have eB : sY n (fun V => add3 (c1 V) (neg3 (c0 V))) x' = add3 (sY n c1 x') (neg3 (sY n c0 x')) := by
        unfold sY
        rw [← neg_sumZ c0 x' n, ← sumZ_add]
        exact sumZ_congr _ _ (fun V => by
          show mul3 (add3 (c1 V) (neg3 (c0 V))) (yv V x') = add3 (mul3 (c1 V) (yv V x')) (neg3 (mul3 (c0 V) (yv V x')))
          cases c0 V <;> cases c1 V <;> cases yv V x' <;> rfl) _
      show f (b :: x') = add3 (sY n (fun V => add3 (add3 (c0 V) (c0 V)) (neg3 (c1 V))) x')
        (mul3 (add3 .z1 (b3 b)) (sY n (fun V => add3 (c1 V) (neg3 (c0 V))) x'))
      rw [eA, eB, ← h0 x' hl, ← h1 x' hl]
      cases b <;> cases f (false :: x') <;> cases f (true :: x') <;> rfl

end LibAccYInterp3

#print axioms LibAccYInterp3.sumZ_app
#print axioms LibAccYInterp3.sumZ_map
#print axioms LibAccYInterp3.sumZ_congr
#print axioms LibAccYInterp3.sumZ_add
#print axioms LibAccYInterp3.sumZ_scale
#print axioms LibAccYInterp3.sY_cons
#print axioms LibAccYInterp3.neg_sumZ
#print axioms LibAccYInterp3.interp_y
