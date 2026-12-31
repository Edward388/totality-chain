/-
  lib/ChebPow.lean — T46 shared library (G1064): Chebyshev's sum inequality for powers.

  Lists l of a commutative ring, exponents a, b:
    ps a l              Σ x^a
    pab a b l           Σ x^a x^b    (= Σ x^(a+b), pab_eq)
    cheb_id             n·pab − (ps a)(ps b) = Σ_{i<j} (x_i^a − x_j^a)(x_i^b − x_j^b)
  Ordered commutative ring (YMChain.ORing):
    pw_mono             0 ≤ y ≤ x ⇒ y^a ≤ x^a
    cheb_pow            all x ≥ 0 ⇒ (Σ x^a)(Σ x^b) ≤ n Σ x^(a+b)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PascalLC

namespace LibChebPow
open DetChain LibRing YMChain LibPascalLC

variable {R : Type} (K : CRing R)

theorem pw_add (x : R) (a : Nat) : ∀ b, pw K x (a + b) = K.mul (pw K x a) (pw K x b)
  | 0 => by show pw K x a = K.mul (pw K x a) K.one; lib_ring
  | b + 1 => by show K.mul (pw K x (a + b)) x = K.mul (pw K x a) (K.mul (pw K x b) x); rw [pw_add x a b]; lib_ring

def ps (a : Nat) : List R → R
  | [] => K.zero
  | x :: l => K.add (pw K x a) (ps a l)

def pab (a b : Nat) : List R → R
  | [] => K.zero
  | x :: l => K.add (K.mul (pw K x a) (pw K x b)) (pab a b l)

theorem pab_eq (a b : Nat) : ∀ l : List R, pab K a b l = ps K (a + b) l
  | [] => rfl
  | x :: l => by
    show K.add (K.mul (pw K x a) (pw K x b)) (pab K a b l) = K.add (pw K x (a + b)) (ps K (a + b) l)
    rw [pab_eq a b l, pw_add]

def ci (a b : Nat) (x : R) : List R → R
  | [] => K.zero
  | y :: l => K.add (K.mul (sub K (pw K x a) (pw K y a)) (sub K (pw K x b) (pw K y b))) (ci a b x l)

def cd (a b : Nat) : List R → R
  | [] => K.zero
  | x :: l => K.add (ci K a b x l) (cd a b l)

theorem ci_eq (a b : Nat) (x : R) : ∀ l : List R, ci K a b x l
    = K.add (K.add (K.add (K.mul (castN K l.length) (K.mul (pw K x a) (pw K x b))) (K.neg (K.mul (pw K x a) (ps K b l))))
        (K.neg (K.mul (pw K x b) (ps K a l)))) (pab K a b l)
  | [] => by
    show K.zero = K.add (K.add (K.add (K.mul K.zero (K.mul (pw K x a) (pw K x b))) (K.neg (K.mul (pw K x a) K.zero)))
        (K.neg (K.mul (pw K x b) K.zero))) K.zero
    lib_ring
  | y :: l => by
    show K.add (K.mul (sub K (pw K x a) (pw K y a)) (sub K (pw K x b) (pw K y b))) (ci K a b x l)
      = K.add (K.add (K.add (K.mul (K.add K.one (castN K l.length)) (K.mul (pw K x a) (pw K x b))) (K.neg (K.mul (pw K x a) (K.add (pw K y b) (ps K b l)))))
        (K.neg (K.mul (pw K x b) (K.add (pw K y a) (ps K a l))))) (K.add (K.mul (pw K y a) (pw K y b)) (pab K a b l))
    rw [ci_eq a b x l]; lib_ring

theorem cheb_id (a b : Nat) : ∀ l : List R,
    K.add (K.mul (castN K l.length) (pab K a b l)) (K.neg (K.mul (ps K a l) (ps K b l))) = cd K a b l
  | [] => by show K.add (K.mul K.zero K.zero) (K.neg (K.mul K.zero K.zero)) = K.zero; lib_ring
  | x :: l => by
    show K.add (K.mul (K.add K.one (castN K l.length)) (K.add (K.mul (pw K x a) (pw K x b)) (pab K a b l)))
        (K.neg (K.mul (K.add (pw K x a) (ps K a l)) (K.add (pw K x b) (ps K b l))))
      = K.add (ci K a b x l) (cd K a b l)
    rw [← cheb_id a b l, ci_eq]; lib_ring

variable (O : ORing K)

theorem nn_add0 {x y : R} (hx : O.le K.zero x) (hy : O.le K.zero y) : O.le K.zero (K.add x y) :=
  congr_le K O (show K.add K.zero K.zero = K.zero by lib_ring) rfl (O.add_le_add _ _ _ _ hx hy)

theorem pw_nonneg (x : R) (hx : O.le K.zero x) : ∀ a, O.le K.zero (pw K x a)
  | 0 => LibLCHeat.zero_le_one K O
  | a + 1 => O.mul_nonneg _ _ (pw_nonneg x hx a) hx

theorem pw_mono (x y : R) (hy : O.le K.zero y) (hyx : O.le y x) : ∀ a, O.le (pw K y a) (pw K x a)
  | 0 => O.le_refl _
  | a + 1 => by
    have h1 := O.mul_le_mul_right _ _ _ (pw_mono x y hy hyx a) hy
    have h2 := O.mul_le_mul_right _ _ _ hyx (pw_nonneg K O x (O.le_trans _ _ _ hy hyx) a)
    show O.le (K.mul (pw K y a) y) (K.mul (pw K x a) x)
    exact O.le_trans _ _ _ h1 (congr_le K O (by lib_ring) (by lib_ring) h2)

theorem sub_nn {u v : R} (h : O.le v u) : O.le K.zero (sub K u v) :=
  congr_le K O (show K.add v (K.neg v) = K.zero by lib_ring) rfl (O.add_le_add _ _ _ _ h (O.le_refl (K.neg v)))

theorem term_nonneg (a b : Nat) (x y : R) (hx : O.le K.zero x) (hy : O.le K.zero y) :
    O.le K.zero (K.mul (sub K (pw K x a) (pw K y a)) (sub K (pw K x b) (pw K y b))) := by
  cases O.le_total y x with
  | inl h => exact O.mul_nonneg _ _ (sub_nn K O (pw_mono K O x y hy h a)) (sub_nn K O (pw_mono K O x y hy h b))
  | inr h =>
    have e := O.mul_nonneg _ _ (sub_nn K O (pw_mono K O y x hx h a)) (sub_nn K O (pw_mono K O y x hx h b))
    exact congr_le K O rfl (by lib_ring) e

theorem ci_nonneg (a b : Nat) (x : R) (hx : O.le K.zero x) : ∀ l : List R, (∀ y, y ∈ l → O.le K.zero y) → O.le K.zero (ci K a b x l)
  | [], _ => O.le_refl _
  | y :: l, h => nn_add0 K O (term_nonneg K O a b x y hx (h y (List.Mem.head _))) (ci_nonneg a b x hx l (fun z hz => h z (List.Mem.tail _ hz)))

theorem cd_nonneg (a b : Nat) : ∀ l : List R, (∀ y, y ∈ l → O.le K.zero y) → O.le K.zero (cd K a b l)
  | [], _ => O.le_refl _
  | x :: l, h => nn_add0 K O (ci_nonneg K O a b x (h x (List.Mem.head _)) l (fun z hz => h z (List.Mem.tail _ hz)))
      (cd_nonneg a b l (fun z hz => h z (List.Mem.tail _ hz)))

/-- **Chebyshev for powers**: (Σ x^a)(Σ x^b) ≤ n Σ x^(a+b) for nonnegative entries. -/
theorem cheb_pow (a b : Nat) (l : List R) (h : ∀ y, y ∈ l → O.le K.zero y) :
    O.le (K.mul (ps K a l) (ps K b l)) (K.mul (castN K l.length) (ps K (a + b) l)) := by
  have hd := cd_nonneg K O a b l h
  rw [← cheb_id, pab_eq] at hd
  exact congr_le K O (by lib_ring) (by lib_ring) (O.add_le_add _ _ _ _ hd (O.le_refl (K.mul (ps K a l) (ps K b l))))

end LibChebPow

#print axioms LibChebPow.cheb_id
#print axioms LibChebPow.pw_mono
#print axioms LibChebPow.cheb_pow

#print axioms LibChebPow.pw_add
#print axioms LibChebPow.pab_eq
#print axioms LibChebPow.ci_eq
#print axioms LibChebPow.nn_add0
#print axioms LibChebPow.pw_nonneg
#print axioms LibChebPow.sub_nn
#print axioms LibChebPow.term_nonneg
#print axioms LibChebPow.ci_nonneg
#print axioms LibChebPow.cd_nonneg
