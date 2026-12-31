/-
  ym/SqDone — T45, CL1-b3 (Band0, region of BandP, step 47m-15cx): **the square of an affine map is at least the form of the linear part at a shifted point**.
  Near the center the four holonomies do not commute; the curl of the point then has a constant part, the curvature of the configuration, which is not the curl of a shift.
    sh      for a form with positive pivots and a linear form b there is σ with S(x + σ) = S(x) + 2 b(x) + S(σ) and S(σ) = b(σ)
    sh_f    the same for functions
    done    **if F(x) = Σ_a (L_a x)² + R(x) with R ≥ 0 and Σ_a f_a L_a x is a linear form, there is σ with F(x + σ) ≤ Σ_a (L_a x + f_a)² + R(x) for all x**
  So the curvature is absorbed by a shift of the Gaussian weight, whatever it is.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.PivFun

namespace SqDone

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open PivAdd (Vc ev ln ev_ln PD S ok)
open PivFun (tv fe sur su ev_tv Is)
open GaussSum (sm)

/-- the sum of two points -/
def ad : (n : Nat) → Vc n → Vc n → Vc n
  | 0, _, _ => ()
  | n + 1, x, y => (ratR.add x.1 y.1, ad n x.2 y.2)

theorem ev_ad : ∀ (n : Nat) (b x y : Vc n), ev n b (ad n x y) = ratR.add (ev n b x) (ev n b y)
  | 0, _, _, _ => by
    show ratR.zero = ratR.add ratR.zero ratR.zero
    lib_ring
  | n + 1, b, x, y => by
    show ratR.add (ratR.mul b.1 (ratR.add x.1 y.1)) (ev n b.2 (ad n x.2 y.2)) = ratR.add (ratR.add (ratR.mul b.1 x.1) (ev n b.2 x.2)) (ratR.add (ratR.mul b.1 y.1) (ev n b.2 y.2))
    rw [ev_ad n b.2 x.2 y.2]
    generalize ev n b.2 x.2 = u
    generalize ev n b.2 y.2 = v
    lib_ring

theorem tv_ad : ∀ (n : Nat) (f g : Nat → Q), tv n (fun l => ratR.add (f l) (g l)) = ad n (tv n f) (tv n g)
  | 0, _, _ => rfl
  | n + 1, f, g => by
    show (ratR.add (f n) (g n), tv n (fun l => ratR.add (f l) (g l))) = (ratR.add (f n) (g n), ad n (tv n f) (tv n g))
    rw [tv_ad n f g]

/-- **the shift which belongs to a linear form** -/
theorem sh : ∀ (n : Nat) (D : PD n), ok n D → ∀ b : Vc n, ∃ σ : Vc n, (∀ x, S n D (ad n x σ) = ratR.add (ratR.add (S n D x) (ratR.add (ev n b x) (ev n b x))) (S n D σ)) ∧ S n D σ = ev n b σ
  | 0, _, _, _ => ⟨(), fun _ => by
    show ratR.zero = ratR.add (ratR.add ratR.zero (ratR.add ratR.zero ratR.zero)) ratR.zero
    lib_ring, rfl⟩
  | n + 1, D, h, b => by
    obtain ⟨σ, h1, h2⟩ := sh n D.2 h.2 (ln n (ratR.neg b.1) D.1.2 b.2)
    have e : ratR.mul D.1.1 (invQ D.1.1) = ratR.one := mul_invQ _ h.1.2
    rw [ev_ln] at h2
    refine ⟨(ratR.add (ratR.mul b.1 (invQ D.1.1)) (ratR.neg (ev n D.1.2 σ)), σ), fun x => ?_, ?_⟩
    · have q := h1 x.2
      rw [ev_ln] at q
      show ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add (ratR.add x.1 (ratR.add (ratR.mul b.1 (invQ D.1.1)) (ratR.neg (ev n D.1.2 σ)))) (ev n D.1.2 (ad n x.2 σ))) (ratR.add (ratR.add x.1 (ratR.add (ratR.mul b.1 (invQ D.1.1)) (ratR.neg (ev n D.1.2 σ)))) (ev n D.1.2 (ad n x.2 σ))))) (S n D.2 (ad n x.2 σ)) =
        ratR.add (ratR.add (ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add x.1 (ev n D.1.2 x.2)) (ratR.add x.1 (ev n D.1.2 x.2)))) (S n D.2 x.2)) (ratR.add (ratR.add (ratR.mul b.1 x.1) (ev n b.2 x.2)) (ratR.add (ratR.mul b.1 x.1) (ev n b.2 x.2))))
          (ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add (ratR.add (ratR.mul b.1 (invQ D.1.1)) (ratR.neg (ev n D.1.2 σ))) (ev n D.1.2 σ)) (ratR.add (ratR.add (ratR.mul b.1 (invQ D.1.1)) (ratR.neg (ev n D.1.2 σ))) (ev n D.1.2 σ)))) (S n D.2 σ))
      rw [ev_ad, q]
      generalize ev n D.1.2 x.2 = c1
      generalize ev n D.1.2 σ = c2
      generalize ev n b.2 x.2 = c3
      generalize S n D.2 x.2 = c4
      generalize S n D.2 σ = c5
      generalize invQ D.1.1 = i at e ⊢
      generalize D.1.1 = p at e ⊢
      generalize b.1 = b0
      generalize x.1 = x0
      refine Eq.trans (b := ratR.add (ratR.add (ratR.add (ratR.mul p (ratR.mul (ratR.add x0 c1) (ratR.add x0 c1))) (ratR.mul (ratR.mul p i) (ratR.add (ratR.mul b0 (ratR.add x0 c1)) (ratR.mul b0 (ratR.add x0 c1))))) (ratR.mul p (ratR.mul (ratR.mul b0 i) (ratR.mul b0 i))))
        (ratR.add (ratR.add c4 (ratR.add (ratR.add (ratR.mul (ratR.neg b0) c1) c3) (ratR.add (ratR.mul (ratR.neg b0) c1) c3))) c5)) (by lib_ring) ?_
      rw [e]
      lib_ring
    · show ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add (ratR.add (ratR.mul b.1 (invQ D.1.1)) (ratR.neg (ev n D.1.2 σ))) (ev n D.1.2 σ)) (ratR.add (ratR.add (ratR.mul b.1 (invQ D.1.1)) (ratR.neg (ev n D.1.2 σ))) (ev n D.1.2 σ)))) (S n D.2 σ) =
        ratR.add (ratR.mul b.1 (ratR.add (ratR.mul b.1 (invQ D.1.1)) (ratR.neg (ev n D.1.2 σ)))) (ev n b.2 σ)
      rw [h2]
      generalize ev n D.1.2 σ = c2
      generalize ev n b.2 σ = c3
      generalize invQ D.1.1 = i at e ⊢
      generalize D.1.1 = p at e ⊢
      generalize b.1 = b0
      refine Eq.trans (b := ratR.add (ratR.mul (ratR.mul p i) (ratR.mul b0 (ratR.mul b0 i))) (ratR.add (ratR.mul (ratR.neg b0) c2) c3)) (by lib_ring) ?_
      rw [e]
      lib_ring

/-- the same for functions -/
theorem sh_f (n : Nat) (D : PD n) (F : (Nat → Q) → Q) (h : Is n D F) (b : Nat → Q) :
    ∃ σ : Nat → Q, (∀ x : Nat → Q, F (fun l => ratR.add (x l) (σ l)) = ratR.add (ratR.add (F x) (ratR.add (su n (fun l => ratR.mul (b l) (x l))) (su n (fun l => ratR.mul (b l) (x l))))) (F σ)) ∧ F σ = su n (fun l => ratR.mul (b l) (σ l)) := by
  obtain ⟨s, h1, h2⟩ := sh n D h.1 (tv n b)
  refine ⟨fe n s, fun x => ?_, ?_⟩
  · have q := h1 (tv n x)
    rw [← sur n s, ← tv_ad, h.2, h.2, h.2, ev_tv] at q
    exact q
  · rw [← sur n s, h.2, ev_tv] at h2
    exact h2

section
variable {A : Type} (f g : A → Q)

theorem two : ∀ P : List A, ratO.le (ratR.add (sm ratR (fun a => ratR.mul (f a) (g a)) P) (sm ratR (fun a => ratR.mul (f a) (g a)) P)) (ratR.add (sm ratR (fun a => ratR.mul (f a) (f a)) P) (sm ratR (fun a => ratR.mul (g a) (g a)) P))
  | [] => ratO.le_refl _
  | a :: P => by
    refine of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ (two P)) (TwistGap.sq0 ratR ratO (ratR.add (f a) (ratR.neg (g a))))) ?_
    show ratR.add (ratR.add (ratR.add (ratR.mul (f a) (f a)) (sm ratR (fun a => ratR.mul (f a) (f a)) P)) (ratR.add (ratR.mul (g a) (g a)) (sm ratR (fun a => ratR.mul (g a) (g a)) P)))
      (ratR.neg (ratR.add (ratR.add (ratR.mul (f a) (g a)) (sm ratR (fun a => ratR.mul (f a) (g a)) P)) (ratR.add (ratR.mul (f a) (g a)) (sm ratR (fun a => ratR.mul (f a) (g a)) P)))) = _
    generalize sm ratR (fun a => ratR.mul (f a) (g a)) P = x
    generalize sm ratR (fun a => ratR.mul (f a) (f a)) P = y
    generalize sm ratR (fun a => ratR.mul (g a) (g a)) P = z
    generalize f a = u
    generalize g a = v
    lib_ring

theorem opn : ∀ P : List A, sm ratR (fun a => ratR.mul (ratR.add (g a) (f a)) (ratR.add (g a) (f a))) P =
    ratR.add (ratR.add (sm ratR (fun a => ratR.mul (g a) (g a)) P) (ratR.add (sm ratR (fun a => ratR.mul (f a) (g a)) P) (sm ratR (fun a => ratR.mul (f a) (g a)) P))) (sm ratR (fun a => ratR.mul (f a) (f a)) P)
  | [] => by
    show ratR.zero = ratR.add (ratR.add ratR.zero (ratR.add ratR.zero ratR.zero)) ratR.zero
    lib_ring
  | a :: P => by
    show ratR.add (ratR.mul (ratR.add (g a) (f a)) (ratR.add (g a) (f a))) (sm ratR (fun a => ratR.mul (ratR.add (g a) (f a)) (ratR.add (g a) (f a))) P) =
      ratR.add (ratR.add (ratR.add (ratR.mul (g a) (g a)) (sm ratR (fun a => ratR.mul (g a) (g a)) P)) (ratR.add (ratR.add (ratR.mul (f a) (g a)) (sm ratR (fun a => ratR.mul (f a) (g a)) P)) (ratR.add (ratR.mul (f a) (g a)) (sm ratR (fun a => ratR.mul (f a) (g a)) P)))) (ratR.add (ratR.mul (f a) (f a)) (sm ratR (fun a => ratR.mul (f a) (f a)) P))
    rw [opn P]
    generalize sm ratR (fun a => ratR.mul (f a) (g a)) P = x
    generalize sm ratR (fun a => ratR.mul (f a) (f a)) P = y
    generalize sm ratR (fun a => ratR.mul (g a) (g a)) P = z
    generalize f a = u
    generalize g a = v
    lib_ring
end

/-- **the square is completed** -/
theorem done {A : Type} (n : Nat) (D : PD n) (F R : (Nat → Q) → Q) (h : Is n D F) (P : List A) (L : A → (Nat → Q) → Q) (f : A → Q)
    (hF : ∀ x, F x = ratR.add (sm ratR (fun a => ratR.mul (L a x) (L a x)) P) (R x)) (R0 : ∀ x, ratO.le ratR.zero (R x))
    (b : Nat → Q) (hb : ∀ x, sm ratR (fun a => ratR.mul (f a) (L a x)) P = su n (fun l => ratR.mul (b l) (x l))) :
    ∃ σ : Nat → Q, ∀ x : Nat → Q, ratO.le (F (fun l => ratR.add (x l) (σ l))) (ratR.add (sm ratR (fun a => ratR.mul (ratR.add (L a x) (f a)) (ratR.add (L a x) (f a))) P) (R x)) := by
  obtain ⟨σ, h1, h2⟩ := sh_f n D F h b
  refine ⟨σ, fun x => ?_⟩
  have t := two f (fun a => L a σ) P
  have q := hF σ
  have r := R0 σ
  have e : ratO.le (F σ) (sm ratR (fun a => ratR.mul (f a) (f a)) P) := by
    rw [hb σ, ← h2] at t
    rw [q] at t ⊢
    generalize sm ratR (fun a => ratR.mul (L a σ) (L a σ)) P = x1 at t ⊢
    generalize sm ratR (fun a => ratR.mul (f a) (f a)) P = x2 at t ⊢
    generalize R σ = x3 at t r ⊢
    exact of_cert ratR ratO _ _ _ (nn_add ratR ratO _ _ (to_sub ratR ratO _ _ t) r) (by lib_ring)
  have o := opn f (fun a => L a x) P
  rw [h1, ← hb x, hF x, o]
  refine of_cert ratR ratO _ _ _ (to_sub ratR ratO _ _ e) ?_
  generalize sm ratR (fun a => ratR.mul (L a x) (L a x)) P = x1
  generalize sm ratR (fun a => ratR.mul (f a) (L a x)) P = x2
  generalize sm ratR (fun a => ratR.mul (f a) (f a)) P = x3
  generalize R x = x4
  generalize F σ = x5
  lib_ring

end SqDone
#print axioms SqDone.ev_ad
#print axioms SqDone.tv_ad
#print axioms SqDone.sh
#print axioms SqDone.sh_f
#print axioms SqDone.two
#print axioms SqDone.opn
#print axioms SqDone.done
