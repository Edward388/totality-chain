/-
  ym/PivCat — T45, CL1-b3 (Band0, region of BandP, step 47m-15l): the pivots of a form in two groups of variables.
    uniq     two forms with the same values have the same product of the pivots
    cat      F₁(x + K y) + F₂(y), x with the numbers b, …, b + a − 1 and y with the numbers below b, K any matrix, has the product **∏ p(F₁) · ∏ p(F₂)**
    cat_eq   so for every form G with G(x, y) = F₁(x + K y) + F₂(y)
    copies   k copies of one form have the k-th power
  Meant for the gauge: with A = B + dφ, B = 0 on a tree, |curl A|² + |d*A|² = |curl B|² + |Δφ + d*B|²; the variables φ are moved by a linear function of B.  The box is
  not treated here.  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.BoxPiv

namespace PivCat

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open PivFun (su tv fe sur Is ev_tv tv_ext)
open PivAdd
open ModeSum (su_ext su_add su_mul su_swap)
open BoxPiv (su_spl pick pick_t pick_f)

/-- **the product depends only on the values of the form** -/
theorem uniq (n : Nat) (D E : PD n) (F G : (Nat → Q) → Q) (hD : Is n D F) (hE : Is n E G) (h : ∀ f, F f = G f) : pd n D = pd n E := by
  have e : ∀ x, S n D x = S n E x := fun x => by
    rw [← sur n x, hD.2, hE.2]
    exact h _
  exact ratO.le_antisymm _ _ (mono n D E hD.1 hE.1 (fun x => R2aAbs.leq ratR ratO _ _ (e x))) (mono n E D hE.1 hD.1 (fun x => R2aAbs.leq ratR ratO _ _ (e x).symm))

section
variable (b : Nat) (K : Nat → Nat → Q) (D2 : PD b)

/-- the coefficients of one shift -/
def cf (a : Nat) (c : Vc a) (j : Nat) : Q := pick (ratR.add (K a j) (su a (fun i => ratR.mul (fe a c i) (K i j)))) (fe a c (j - b)) (Nat.decLt j b)

theorem sb_ad : ∀ (b i : Nat), b + i - b = i
  | 0, i => by
    show 0 + i - 0 = i
    exact Nat.zero_add i
  | b + 1, i => by
    have e : b + 1 + i = (b + i) + 1 := by lib_nat
    rw [e]
    exact (Nat.succ_sub_succ_eq_sub (b + i) b).trans (sb_ad b i)

/-- both groups -/
def ct : (a : Nat) → PD a → PD (b + a)
  | 0, _ => D2
  | a + 1, D => ((D.1.1, tv (b + a) (cf b K a D.1.2)), ct a D.2)

theorem ct_ok (h2 : ok b D2) : ∀ (a : Nat) (D : PD a), ok a D → ok (b + a) (ct b K D2 a D)
  | 0, _, _ => h2
  | a + 1, D, h => ⟨h.1, ct_ok h2 a D.2 h.2⟩

theorem ct_pd : ∀ (a : Nat) (D : PD a), pd (b + a) (ct b K D2 a D) = ratR.mul (pd a D) (pd b D2)
  | 0, _ => (ratR.one_mul _).symm
  | a + 1, D => by
    show ratR.mul D.1.1 (pd (b + a) (ct b K D2 a D.2)) = ratR.mul (ratR.mul D.1.1 (pd a D.2)) (pd b D2)
    rw [ct_pd a D.2]
    exact (ratR.mul_assoc _ _ _).symm

/-- the variables of the first group, moved -/
def mx (f : Nat → Q) (i : Nat) : Q := ratR.add (f (b + i)) (su b (fun j => ratR.mul (K i j) (f j)))

theorem cf_ev (a : Nat) (c : Vc a) (f : Nat → Q) : su (b + a) (fun j => ratR.mul (cf b K a c j) (f j)) = ratR.add (su b (fun j => ratR.mul (K a j) (f j))) (ev a c (tv a (mx b K f))) := by
  have e1 : ev a c (tv a (mx b K f)) = su a (fun i => ratR.mul (fe a c i) (mx b K f i)) := by
    rw [← ev_tv, sur]
  have e2 : su a (fun i => ratR.mul (fe a c i) (mx b K f i)) = ratR.add (su a (fun i => ratR.mul (fe a c i) (f (b + i)))) (su b (fun j => su a (fun i => ratR.mul (fe a c i) (ratR.mul (K i j) (f j))))) := by
    rw [← su_swap b (fun i j => ratR.mul (fe a c i) (ratR.mul (K i j) (f j))) a, ← su_add]
    refine su_ext a _ _ (fun i _ => ?_)
    rw [su_mul]
    unfold mx
    generalize su b (fun j => ratR.mul (K i j) (f j)) = z
    lib_ring
  have e3 : su b (fun j => ratR.mul (cf b K a c j) (f j)) = ratR.add (su b (fun j => ratR.mul (K a j) (f j))) (su b (fun j => su a (fun i => ratR.mul (fe a c i) (ratR.mul (K i j) (f j))))) := by
    rw [← su_add]
    refine su_ext b _ _ (fun j hj => ?_)
    unfold cf
    have q : su a (fun i => ratR.mul (fe a c i) (ratR.mul (K i j) (f j))) = ratR.mul (f j) (su a (fun i => ratR.mul (fe a c i) (K i j))) := by
      rw [← su_mul]
      refine su_ext a _ _ (fun i _ => ?_)
      lib_ring
    rw [pick_t _ _ hj, q]
    generalize su a (fun i => ratR.mul (fe a c i) (K i j)) = z
    lib_ring
  have e4 : su a (fun i => ratR.mul (cf b K a c (b + i)) (f (b + i))) = su a (fun i => ratR.mul (fe a c i) (f (b + i))) := su_ext a _ _ (fun i _ => by
    unfold cf
    rw [pick_f _ _ (Nat.not_lt_of_ge (Nat.le_add_right b i)), sb_ad])
  rw [su_spl, e4, e3, e1, e2]
  generalize su a (fun i => ratR.mul (fe a c i) (f (b + i))) = x
  generalize su b (fun j => ratR.mul (K a j) (f j)) = y
  generalize su b (fun j => su a (fun i => ratR.mul (fe a c i) (ratR.mul (K i j) (f j)))) = z
  lib_ring

/-- **the value of the form in both groups** -/
theorem ct_s (f : Nat → Q) : ∀ (a : Nat) (D : PD a), S (b + a) (ct b K D2 a D) (tv (b + a) f) = ratR.add (S a D (tv a (mx b K f))) (S b D2 (tv b f))
  | 0, _ => by
    show S b D2 (tv b f) = ratR.add ratR.zero (S b D2 (tv b f))
    generalize S b D2 (tv b f) = z
    lib_ring
  | a + 1, D => by
    show ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add (f (b + a)) (ev (b + a) (tv (b + a) (cf b K a D.1.2)) (tv (b + a) f))) (ratR.add (f (b + a)) (ev (b + a) (tv (b + a) (cf b K a D.1.2)) (tv (b + a) f))))) (S (b + a) (ct b K D2 a D.2) (tv (b + a) f)) =
      ratR.add (ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add (mx b K f a) (ev a D.1.2 (tv a (mx b K f)))) (ratR.add (mx b K f a) (ev a D.1.2 (tv a (mx b K f)))))) (S a D.2 (tv a (mx b K f)))) (S b D2 (tv b f))
    rw [ct_s f a D.2, ev_tv, cf_ev]
    show ratR.add _ _ = ratR.add (ratR.add (ratR.mul D.1.1 (ratR.mul (ratR.add (ratR.add (f (b + a)) (su b (fun j => ratR.mul (K a j) (f j)))) (ev a D.1.2 (tv a (mx b K f)))) (ratR.add (ratR.add (f (b + a)) (su b (fun j => ratR.mul (K a j) (f j)))) (ev a D.1.2 (tv a (mx b K f)))))) _) _
    generalize su b (fun j => ratR.mul (K a j) (f j)) = x
    generalize ev a D.1.2 (tv a (mx b K f)) = y
    generalize S a D.2 (tv a (mx b K f)) = z
    generalize S b D2 (tv b f) = t
    lib_ring
end

/-- **two groups of variables** -/
theorem cat (a b : Nat) (K : Nat → Nat → Q) (D1 : PD a) (D2 : PD b) (F1 F2 : (Nat → Q) → Q) (h1 : Is a D1 F1) (h2 : Is b D2 F2) :
    ∃ E : PD (b + a), Is (b + a) E (fun f => ratR.add (F1 (mx b K f)) (F2 f)) ∧ pd (b + a) E = ratR.mul (pd a D1) (pd b D2) :=
  ⟨ct b K D2 a D1, ⟨ct_ok b K D2 h2.1 a D1 h1.1, fun f => by
    rw [ct_s, h1.2, h2.2]⟩, ct_pd b K D2 a D1⟩

/-- **a form which splits after a shift** -/
theorem cat_eq (a b : Nat) (K : Nat → Nat → Q) (D1 : PD a) (D2 : PD b) (E : PD (b + a)) (F1 F2 G : (Nat → Q) → Q) (h1 : Is a D1 F1) (h2 : Is b D2 F2) (hE : Is (b + a) E G)
    (h : ∀ f, G f = ratR.add (F1 (mx b K f)) (F2 f)) : pd (b + a) E = ratR.mul (pd a D1) (pd b D2) := by
  obtain ⟨E', e1, e2⟩ := cat a b K D1 D2 F1 F2 h1 h2
  exact (uniq (b + a) E E' _ _ hE e1 h).trans e2

/-- the sum of F over k copies of n variables -/
def cp (n : Nat) (F : (Nat → Q) → Q) (f : Nat → Q) : Nat → Q
  | 0 => ratR.zero
  | k + 1 => ratR.add (F (mx (n * k) (fun _ _ => ratR.zero) f)) (cp n F f k)

/-- **copies** -/
theorem copies (n : Nat) (D : PD n) (F : (Nat → Q) → Q) (h : Is n D F) : ∀ k : Nat, ∃ E : PD (n * k), Is (n * k) E (fun f => cp n F f k) ∧ pd (n * k) E = PivGau.pc (pd n D) k
  | 0 => ⟨(), ⟨trivial, fun _ => rfl⟩, rfl⟩
  | k + 1 => by
    obtain ⟨E, e1, e2⟩ := copies n D F h k
    obtain ⟨E', a, b⟩ := cat n (n * k) (fun _ _ => ratR.zero) D E F _ h e1
    refine ⟨E', a, ?_⟩
    show pd (n * k + n) E' = ratR.mul (pd n D) (PivGau.pc (pd n D) k)
    rw [b, e2]

end PivCat
#print axioms PivCat.uniq
#print axioms PivCat.sb_ad
#print axioms PivCat.ct_ok
#print axioms PivCat.ct_pd
#print axioms PivCat.cf_ev
#print axioms PivCat.ct_s
#print axioms PivCat.cat
#print axioms PivCat.cat_eq
#print axioms PivCat.copies
