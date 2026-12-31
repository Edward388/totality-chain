/-
  lib/EsymRev.lean — T46 shared library: elementary symmetric sums of the "omit-one" products.

  For l = (x_1, …, x_n), uu l = (Π_{i≠1} x_i, …, Π_{i≠n} x_i) (LibNewtonLast.uu) and pr l = Π x_i:
    esym_smul   e_j(c·l) = c^j e_j(l)
    esym_top    e_n(l) = Π l
    esym_uu     e_{j+1}(uu l) = (Π l)^j · e_a(l)   whenever j + 1 + a = n
    s1_esym … e6_esym   the list recursions s1, e2, …, e6 used in the Newton files are esym 1 … 6
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.NewtonB
import lib.NewtonLast
import lib.NewtonK5Prep

namespace LibEsymRev
open DetChain LibRing LibNewton LibNewtonB LibNewtonLast LibNewtonK1 LibNewtonK2 LibNewtonK3Prep LibNewtonK4Prep LibNewtonK5Prep

variable {R : Type} (K : CRing R)

theorem esym_cons' (a : R) (l : List R) (k : Nat) :
    esym K (a :: l) (k + 1) = K.add (esym K l (k + 1)) (K.mul a (esym K l k)) := rfl

theorem esym_zero (l : List R) : esym K l 0 = K.one := by cases l <;> rfl

theorem s1_esym : ∀ l : List R, s1 K l = esym K l 1
  | [] => rfl
  | x :: l => by rw [esym_cons', esym_zero, ← s1_esym l]; show K.add x (s1 K l) = _; lib_ring

theorem e2_esym : ∀ l : List R, e2 K l = esym K l 2
  | [] => rfl
  | x :: l => by rw [esym_cons', ← s1_esym, ← e2_esym l]; show K.add (K.mul x (s1 K l)) (e2 K l) = _; lib_ring

theorem e3_esym : ∀ l : List R, e3 K l = esym K l 3
  | [] => rfl
  | x :: l => by rw [esym_cons', ← e2_esym, ← e3_esym l]; show K.add (K.mul x (e2 K l)) (e3 K l) = _; lib_ring

theorem e4_esym : ∀ l : List R, e4 K l = esym K l 4
  | [] => rfl
  | x :: l => by rw [esym_cons', ← e3_esym, ← e4_esym l]; show K.add (K.mul x (e3 K l)) (e4 K l) = _; lib_ring

theorem e5_esym : ∀ l : List R, e5 K l = esym K l 5
  | [] => rfl
  | x :: l => by rw [esym_cons', ← e4_esym, ← e5_esym l]; show K.add (K.mul x (e4 K l)) (e5 K l) = _; lib_ring

theorem e6_esym : ∀ l : List R, e6 K l = esym K l 6
  | [] => rfl
  | x :: l => by rw [esym_cons', ← e5_esym, ← e6_esym l]; show K.add (K.mul x (e5 K l)) (e6 K l) = _; lib_ring

theorem esym_smul (c : R) : ∀ (l : List R) (j : Nat), esym K (smul K c l) j = K.mul (pw K c j) (esym K l j)
  | [], 0 => by show K.one = K.mul K.one K.one; lib_ring
  | [], _ + 1 => by show K.zero = K.mul _ K.zero; lib_ring
  | _ :: _, 0 => by show K.one = K.mul K.one K.one; lib_ring
  | y :: l, j + 1 => by
    show K.add (esym K (smul K c l) (j + 1)) (K.mul (K.mul c y) (esym K (smul K c l) j))
      = K.mul (K.mul (pw K c j) c) (K.add (esym K l (j + 1)) (K.mul y (esym K l j)))
    rw [esym_smul c l (j + 1), esym_smul c l j]
    show K.add (K.mul (K.mul (pw K c j) c) _) _ = _
    lib_ring

theorem esym_top : ∀ l : List R, esym K l l.length = pr K l
  | [] => rfl
  | x :: l => by
    show K.add (esym K l (l.length + 1)) (K.mul x (esym K l l.length)) = K.mul x (pr K l)
    rw [esym_big K l _ (Nat.lt_succ_self _), esym_top l]; lib_ring

theorem pw_mul2 (a b : R) : ∀ n, pw K (K.mul a b) n = K.mul (pw K a n) (pw K b n)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | n + 1 => by
    show K.mul (pw K (K.mul a b) n) (K.mul a b) = K.mul (K.mul (pw K a n) a) (K.mul (pw K b n) b)
    rw [pw_mul2 a b n]; lib_ring

theorem esym_uu : ∀ (l : List R) (j a : Nat), j + 1 + a = l.length →
    esym K (uu K l) (j + 1) = K.mul (pw K (pr K l) j) (esym K l a)
  | [], j, a, h => absurd ((Nat.succ_add j a).symm.trans h) (fun e => Nat.noConfusion e)
  | x :: l, j, a, h => by
    show K.add (esym K (smul K x (uu K l)) (j + 1)) (K.mul (pr K l) (esym K (smul K x (uu K l)) j))
      = K.mul (pw K (K.mul x (pr K l)) j) (esym K (x :: l) a)
    rw [esym_smul, esym_smul, pw_mul2]
    have hlen : (uu K l).length = l.length := len_uu K l
    cases a with
    | zero =>
      have hj : j = l.length := Nat.succ.inj h
      have h0 : esym K (uu K l) (j + 1) = K.zero := esym_big K _ _ (by rw [hlen, hj]; exact Nat.lt_succ_self _)
      rw [h0, esym_zero]
      cases j with
      | zero =>
        rw [esym_zero]
        have hl : l = [] := by
          cases l with
          | nil => rfl
          | cons _ _ => exact absurd hj (fun e => Nat.noConfusion e)
        rw [hl]; show K.add (K.mul _ K.zero) (K.mul K.one (K.mul K.one K.one)) = K.mul (K.mul K.one K.one) K.one; lib_ring
      | succ j' =>
        rw [esym_uu l j' 0 hj, esym_zero]
        show K.add _ (K.mul (pr K l) (K.mul (K.mul (pw K x j') x) (K.mul (pw K (pr K l) j') K.one)))
          = K.mul (K.mul (K.mul (pw K x j') x) (K.mul (pw K (pr K l) j') (pr K l))) K.one
        lib_ring
    | succ a' =>
      have h1 : j + 1 + a' = l.length := Nat.succ.inj h
      rw [esym_uu l j a' h1, esym_cons']
      cases j with
      | zero =>
        rw [esym_zero]
        have ha : a' + 1 = l.length := (Nat.add_comm a' 1).trans h1
        have ht : esym K l (a' + 1) = pr K l := by rw [ha]; exact esym_top K l
        rw [ht]
        show K.add (K.mul (K.mul K.one x) (K.mul K.one (esym K l a'))) (K.mul (pr K l) (K.mul K.one K.one))
          = K.mul (K.mul K.one K.one) (K.add (pr K l) (K.mul x (esym K l a')))
        lib_ring
      | succ j' =>
        have h2 : j' + 1 + (a' + 1) = l.length := (Nat.succ_add (j' + 1) a').symm.trans h1
        rw [esym_uu l j' (a' + 1) h2]
        show K.add (K.mul (K.mul (K.mul (pw K x j') x) x) (K.mul (K.mul (pw K (pr K l) j') (pr K l)) (esym K l a')))
            (K.mul (pr K l) (K.mul (K.mul (pw K x j') x) (K.mul (pw K (pr K l) j') (esym K l (a' + 1)))))
          = K.mul (K.mul (K.mul (pw K x j') x) (K.mul (pw K (pr K l) j') (pr K l))) (K.add (esym K l (a' + 1)) (K.mul x (esym K l a')))
        lib_ring

end LibEsymRev

#print axioms LibEsymRev.e6_esym
#print axioms LibEsymRev.esym_smul
#print axioms LibEsymRev.esym_top
#print axioms LibEsymRev.esym_uu

#print axioms LibEsymRev.esym_cons'
#print axioms LibEsymRev.esym_zero
#print axioms LibEsymRev.s1_esym
#print axioms LibEsymRev.e2_esym
#print axioms LibEsymRev.e3_esym
#print axioms LibEsymRev.e4_esym
#print axioms LibEsymRev.e5_esym
#print axioms LibEsymRev.pw_mul2
