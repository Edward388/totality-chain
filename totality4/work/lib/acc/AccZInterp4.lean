/-
  lib/acc/AccZInterp4.lean — T46 shared library, P vs NP cell 5' (round 1626, piece (c3) of mod3_lower2): every
  F_4-valued function on {0,1}^n is a combination of the z-basis zv w^2 U (value w^{|U cap x|}, AccZBasis4): for
  every f there is a coefficient function c with f x = sum over all subsets U of c(U) * zv w^2 U x for every 0/1
  vector x of length n (interp_z). Proof by recursion on n: from the halves f(0, .) = A + B and f(1, .) = A + w B
  the coefficients are B = w (f0 + f1) and A = f0 + B (characteristic 2, no signs).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccZBasis4

namespace LibAccZInterp4
open LibAccF4 LibAccAnf LibAccAnfOr LibAccZBasis4

def sumF (f : List Bool → F4) : List (List Bool) → F4
  | [] => .z
  | U :: A => add (f U) (sumF f A)

theorem sumF_app (f : List Bool → F4) : ∀ A B : List (List Bool), sumF f (A ++ B) = add (sumF f A) (sumF f B)
  | [], _ => rfl
  | U :: A, B => by
    show add (f U) (sumF f (A ++ B)) = add (add (f U) (sumF f A)) (sumF f B)
    rw [sumF_app f A B, add_assoc]

theorem sumF_map (f : List Bool → F4) (h : Bool) : ∀ A : List (List Bool),
    sumF f (mapF (List.cons h) A) = sumF (fun U => f (h :: U)) A
  | [] => rfl
  | U :: A => by
    show add (f (h :: U)) (sumF f (mapF (List.cons h) A)) = _
    rw [sumF_map f h A]; rfl

theorem sumF_congr (f g : List Bool → F4) (e : ∀ U, f U = g U) : ∀ A : List (List Bool), sumF f A = sumF g A
  | [] => rfl
  | U :: A => by show add (f U) (sumF f A) = add (g U) (sumF g A); rw [e U, sumF_congr f g e A]

theorem sumF_add (f g : List Bool → F4) : ∀ A : List (List Bool),
    sumF (fun U => add (f U) (g U)) A = add (sumF f A) (sumF g A)
  | [] => rfl
  | U :: A => by
    show add (add (f U) (g U)) (sumF (fun U => add (f U) (g U)) A) = add (add (f U) (sumF f A)) (add (g U) (sumF g A))
    rw [sumF_add f g A]
    generalize f U = a
    generalize g U = b
    generalize sumF f A = s
    generalize sumF g A = t
    cases a <;> cases b <;> cases s <;> cases t <;> rfl

theorem sumF_scale (a : F4) (f : List Bool → F4) : ∀ A : List (List Bool),
    sumF (fun U => mul a (f U)) A = mul a (sumF f A)
  | [] => (mul_z a).symm
  | U :: A => by
    show add (mul a (f U)) (sumF (fun U => mul a (f U)) A) = mul a (add (f U) (sumF f A))
    rw [sumF_scale a f A, mul_add]

/-- the z-combination with coefficients c at x. -/
def sZ (n : Nat) (c : List Bool → F4) (x : List Bool) : F4 := sumF (fun U => mul (c U) (zv .w2 U x)) (allV n)

theorem sZ_cons (n : Nat) (c : List Bool → F4) (b : Bool) (x : List Bool) :
    sZ (n + 1) c (b :: x) = add (sZ n (fun U => c (false :: U)) x)
      (mul (add .o (mul .w2 (bf b))) (sZ n (fun U => c (true :: U)) x)) := by
  show sumF (fun U => mul (c U) (zv .w2 U (b :: x))) (mapF (List.cons false) (allV n) ++ mapF (List.cons true) (allV n)) = _
  rw [sumF_app, sumF_map, sumF_map,
    sumF_congr (fun U => mul (c (true :: U)) (zv .w2 (true :: U) (b :: x)))
      (fun U => mul (add .o (mul .w2 (bf b))) (mul (c (true :: U)) (zv .w2 U x))) (fun U => by
        show mul (c (true :: U)) (mul (add .o (mul .w2 (bf b))) (zv .w2 U x)) =
          mul (add .o (mul .w2 (bf b))) (mul (c (true :: U)) (zv .w2 U x))
        generalize c (true :: U) = a
        generalize zv .w2 U x = v
        cases a <;> cases b <;> cases v <;> rfl) (allV n),
    sumF_scale]
  rfl

theorem sZ_lin (n : Nat) (d0 d1 : List Bool → F4) (x : List Bool) :
    sZ n (fun V => mul .w (add (d0 V) (d1 V))) x = mul .w (add (sZ n d0 x) (sZ n d1 x)) := by
  unfold sZ
  rw [← sumF_add, ← sumF_scale]
  exact sumF_congr _ _ (fun V => by
    show mul (mul .w (add (d0 V) (d1 V))) (zv .w2 V x) = mul .w (add (mul (d0 V) (zv .w2 V x)) (mul (d1 V) (zv .w2 V x)))
    generalize d0 V = a
    generalize d1 V = b
    generalize zv .w2 V x = v
    cases a <;> cases b <;> cases v <;> rfl) _

theorem sZ_lin2 (n : Nat) (d0 d1 : List Bool → F4) (x : List Bool) :
    sZ n (fun V => add (d0 V) (mul .w (add (d0 V) (d1 V)))) x =
      add (sZ n d0 x) (mul .w (add (sZ n d0 x) (sZ n d1 x))) := by
  rw [← sZ_lin n d0 d1 x]
  unfold sZ
  rw [← sumF_add]
  exact sumF_congr _ _ (fun V => by
    show mul (add (d0 V) (mul .w (add (d0 V) (d1 V)))) (zv .w2 V x) =
      add (mul (d0 V) (zv .w2 V x)) (mul (mul .w (add (d0 V) (d1 V))) (zv .w2 V x))
    generalize d0 V = a
    generalize d1 V = b
    generalize zv .w2 V x = v
    cases a <;> cases b <;> cases v <;> rfl) _

/-- **every F_4-valued function on {0,1}^n is a combination of the z-basis.** -/
theorem interp_z : ∀ (n : Nat) (f : List Bool → F4), Exists fun c : List Bool → F4 =>
    ∀ x : List Bool, x.length = n → f x = sZ n c x
  | 0, f => ⟨fun _ => f [], fun x hx => by
      match x, hx with
      | [], _ => show f [] = add (mul (f []) .o) .z; rw [add_z, mul_o]⟩
  | n + 1, f => by
    obtain ⟨d0, h0⟩ := interp_z n (fun x => f (false :: x))
    obtain ⟨d1, h1⟩ := interp_z n (fun x => f (true :: x))
    refine ⟨fun U => match U with
      | [] => .z
      | false :: V => add (d0 V) (mul .w (add (d0 V) (d1 V)))
      | true :: V => mul .w (add (d0 V) (d1 V)), fun x hx => ?_⟩
    match x, hx with
    | b :: x', hx' =>
      have hl : x'.length = n := Nat.succ.inj hx'
      rw [sZ_cons]
      show f (b :: x') = add (sZ n (fun V => add (d0 V) (mul .w (add (d0 V) (d1 V)))) x')
        (mul (add .o (mul .w2 (bf b))) (sZ n (fun V => mul .w (add (d0 V) (d1 V))) x'))
      rw [sZ_lin2, sZ_lin, ← h0 x' hl, ← h1 x' hl]
      cases b <;> (generalize f (false :: x') = a; generalize f (true :: x') = e; cases a <;> cases e <;> rfl)

end LibAccZInterp4

#print axioms LibAccZInterp4.sumF_app
#print axioms LibAccZInterp4.sumF_map
#print axioms LibAccZInterp4.sumF_congr
#print axioms LibAccZInterp4.sumF_add
#print axioms LibAccZInterp4.sumF_scale
#print axioms LibAccZInterp4.sZ_cons
#print axioms LibAccZInterp4.sZ_lin
#print axioms LibAccZInterp4.sZ_lin2
#print axioms LibAccZInterp4.interp_z
