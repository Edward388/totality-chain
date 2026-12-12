/-
  ym/R2a7GmI — T45, G56e-4b5 [T1] (R2a-7g): the block moment bounds for a = 0..10 with the geometric tail at ρ₀ = h₀¹⁰
  (R2a7Gm.momB + R2a7Gm.tail_down + R2a7Mom.tail_a):
      momT     0 ≤ h ≤ h₀ ≤ 1, 1 − h₀¹⁰ > 0  ⇒
               (1 − h₀¹⁰)^{a+1}·Σ_{j<n} (j+1)^a h^{j²} ≤ (1 − h₀¹⁰)^{a+1}·Σ_{j<10} (j+1)^a h₀^{j²} + h₀¹⁰⁰·bnd(1 − h₀¹⁰, Cs, 0)
               whenever the tail bound (1 − ρ)^{a+1}·Σ_{k<N} ρ^k (k + 11)^a ≤ bnd(1 − ρ, Cs, 0) holds on 0 ≤ ρ ≤ 1
      mom0 … mom10   the instances Cs = R2a7Mom.Cs_a
  Lean 4 core only, no axioms.
-/
import ym.R2a7Gm

namespace R2a7GmI

open YMChain LibRing LinkIntegral SU2Char QBinom

variable {R : Type} (K : DetChain.CRing R) (O : ORing K)

theorem momT (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h h0 : R) (hh : O.le K.zero h) (hhh : O.le h h0)
    (h01 : O.le h0 K.one) (hp : YMChain.Pos K O (K.add K.one (K.neg (pwR K h0 10)))) (a n : Nat) (Cs : List R)
    (hl : Cs.length = a + 1) (hC : R2aSum.allNN K O Cs)
    (ht : ∀ ρ : R, O.le K.zero ρ → O.le ρ K.one → ∀ N : Nat,
      O.le (K.mul (pwR K (K.add K.one (K.neg ρ)) (a + 1))
        (sumN K (fun k => K.mul (pwR K ρ k) (pwR K (K.add (cN K k) (cN K 11)) a)) N))
        (R2aSum.bnd K (K.add K.one (K.neg ρ)) Cs 0)) :
    O.le (K.mul (pwR K (K.add K.one (K.neg (pwR K h0 10))) (a + 1))
        (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) a) (pwR K h (j * j))) n))
      (K.add (K.mul (pwR K (K.add K.one (K.neg (pwR K h0 10))) (a + 1))
          (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) a) (pwR K h0 (j * j))) 10))
        (K.mul (pwR K h0 (10 * 10)) (R2aSum.bnd K (K.add K.one (K.neg (pwR K h0 10))) Cs 0))) := by
  have h1' : O.le h K.one := O.le_trans _ _ _ hhh h01
  have r0 : O.le (pwR K h 10) (pwR K h0 10) := GaussMom.pw_le K O h1 h h0 hh hhh 10
  have rn : O.le K.zero (pwR K h 10) := AreaLower.pw_nn K O h hh h1 10
  have r1 : O.le (pwR K h 10) K.one :=
    O.le_trans _ _ _ (GaussMom.pw_le K O h1 h K.one hh h1' 10) (N0Close.le_eq K O _ _ (LinkIntegral.pw_one' K 10))
  exact R2a7Gm.momB K O h1 h h0 hh hhh h01 a n _ (fun N =>
    R2a7Gm.tail_down K O h1 h10 (pwR K h 10) (pwR K h0 10) _ r0 hp Cs a hl hC (ht _ rn r1 N))

theorem mom0 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h h0 : R) (hh : O.le K.zero h) (hhh : O.le h h0)
    (h01 : O.le h0 K.one) (hp : YMChain.Pos K O (K.add K.one (K.neg (pwR K h0 10)))) (n : Nat) :
    O.le (K.mul (pwR K (K.add K.one (K.neg (pwR K h0 10))) (0 + 1))
        (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) 0) (pwR K h (j * j))) n))
      (K.add (K.mul (pwR K (K.add K.one (K.neg (pwR K h0 10))) (0 + 1))
          (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) 0) (pwR K h0 (j * j))) 10))
        (K.mul (pwR K h0 (10 * 10)) (R2aSum.bnd K (K.add K.one (K.neg (pwR K h0 10))) (R2a7Mom.Cs0 K) 0))) :=
  momT K O h1 h10 h h0 hh hhh h01 hp 0 n (R2a7Mom.Cs0 K) rfl (R2a7Mom.nn0 K O h1)
    (fun ρ a0 a1 N => R2a7Mom.tail0 K O h1 ρ a0 a1 N)

theorem mom1 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h h0 : R) (hh : O.le K.zero h) (hhh : O.le h h0)
    (h01 : O.le h0 K.one) (hp : YMChain.Pos K O (K.add K.one (K.neg (pwR K h0 10)))) (n : Nat) :
    O.le (K.mul (pwR K (K.add K.one (K.neg (pwR K h0 10))) (1 + 1))
        (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) 1) (pwR K h (j * j))) n))
      (K.add (K.mul (pwR K (K.add K.one (K.neg (pwR K h0 10))) (1 + 1))
          (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) 1) (pwR K h0 (j * j))) 10))
        (K.mul (pwR K h0 (10 * 10)) (R2aSum.bnd K (K.add K.one (K.neg (pwR K h0 10))) (R2a7Mom.Cs1 K) 0))) :=
  momT K O h1 h10 h h0 hh hhh h01 hp 1 n (R2a7Mom.Cs1 K) rfl (R2a7Mom.nn1 K O h1)
    (fun ρ a0 a1 N => R2a7Mom.tail1 K O h1 ρ a0 a1 N)

theorem mom2 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h h0 : R) (hh : O.le K.zero h) (hhh : O.le h h0)
    (h01 : O.le h0 K.one) (hp : YMChain.Pos K O (K.add K.one (K.neg (pwR K h0 10)))) (n : Nat) :
    O.le (K.mul (pwR K (K.add K.one (K.neg (pwR K h0 10))) (2 + 1))
        (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) 2) (pwR K h (j * j))) n))
      (K.add (K.mul (pwR K (K.add K.one (K.neg (pwR K h0 10))) (2 + 1))
          (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) 2) (pwR K h0 (j * j))) 10))
        (K.mul (pwR K h0 (10 * 10)) (R2aSum.bnd K (K.add K.one (K.neg (pwR K h0 10))) (R2a7Mom.Cs2 K) 0))) :=
  momT K O h1 h10 h h0 hh hhh h01 hp 2 n (R2a7Mom.Cs2 K) rfl (R2a7Mom.nn2 K O h1)
    (fun ρ a0 a1 N => R2a7Mom.tail2 K O h1 ρ a0 a1 N)

theorem mom3 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h h0 : R) (hh : O.le K.zero h) (hhh : O.le h h0)
    (h01 : O.le h0 K.one) (hp : YMChain.Pos K O (K.add K.one (K.neg (pwR K h0 10)))) (n : Nat) :
    O.le (K.mul (pwR K (K.add K.one (K.neg (pwR K h0 10))) (3 + 1))
        (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) 3) (pwR K h (j * j))) n))
      (K.add (K.mul (pwR K (K.add K.one (K.neg (pwR K h0 10))) (3 + 1))
          (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) 3) (pwR K h0 (j * j))) 10))
        (K.mul (pwR K h0 (10 * 10)) (R2aSum.bnd K (K.add K.one (K.neg (pwR K h0 10))) (R2a7Mom.Cs3 K) 0))) :=
  momT K O h1 h10 h h0 hh hhh h01 hp 3 n (R2a7Mom.Cs3 K) rfl (R2a7Mom.nn3 K O h1)
    (fun ρ a0 a1 N => R2a7Mom.tail3 K O h1 ρ a0 a1 N)

theorem mom4 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h h0 : R) (hh : O.le K.zero h) (hhh : O.le h h0)
    (h01 : O.le h0 K.one) (hp : YMChain.Pos K O (K.add K.one (K.neg (pwR K h0 10)))) (n : Nat) :
    O.le (K.mul (pwR K (K.add K.one (K.neg (pwR K h0 10))) (4 + 1))
        (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) 4) (pwR K h (j * j))) n))
      (K.add (K.mul (pwR K (K.add K.one (K.neg (pwR K h0 10))) (4 + 1))
          (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) 4) (pwR K h0 (j * j))) 10))
        (K.mul (pwR K h0 (10 * 10)) (R2aSum.bnd K (K.add K.one (K.neg (pwR K h0 10))) (R2a7Mom.Cs4 K) 0))) :=
  momT K O h1 h10 h h0 hh hhh h01 hp 4 n (R2a7Mom.Cs4 K) rfl (R2a7Mom.nn4 K O h1)
    (fun ρ a0 a1 N => R2a7Mom.tail4 K O h1 ρ a0 a1 N)

theorem mom5 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h h0 : R) (hh : O.le K.zero h) (hhh : O.le h h0)
    (h01 : O.le h0 K.one) (hp : YMChain.Pos K O (K.add K.one (K.neg (pwR K h0 10)))) (n : Nat) :
    O.le (K.mul (pwR K (K.add K.one (K.neg (pwR K h0 10))) (5 + 1))
        (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) 5) (pwR K h (j * j))) n))
      (K.add (K.mul (pwR K (K.add K.one (K.neg (pwR K h0 10))) (5 + 1))
          (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) 5) (pwR K h0 (j * j))) 10))
        (K.mul (pwR K h0 (10 * 10)) (R2aSum.bnd K (K.add K.one (K.neg (pwR K h0 10))) (R2a7Mom.Cs5 K) 0))) :=
  momT K O h1 h10 h h0 hh hhh h01 hp 5 n (R2a7Mom.Cs5 K) rfl (R2a7Mom.nn5 K O h1)
    (fun ρ a0 a1 N => R2a7Mom.tail5 K O h1 ρ a0 a1 N)

theorem mom6 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h h0 : R) (hh : O.le K.zero h) (hhh : O.le h h0)
    (h01 : O.le h0 K.one) (hp : YMChain.Pos K O (K.add K.one (K.neg (pwR K h0 10)))) (n : Nat) :
    O.le (K.mul (pwR K (K.add K.one (K.neg (pwR K h0 10))) (6 + 1))
        (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) 6) (pwR K h (j * j))) n))
      (K.add (K.mul (pwR K (K.add K.one (K.neg (pwR K h0 10))) (6 + 1))
          (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) 6) (pwR K h0 (j * j))) 10))
        (K.mul (pwR K h0 (10 * 10)) (R2aSum.bnd K (K.add K.one (K.neg (pwR K h0 10))) (R2a7Mom.Cs6 K) 0))) :=
  momT K O h1 h10 h h0 hh hhh h01 hp 6 n (R2a7Mom.Cs6 K) rfl (R2a7Mom.nn6 K O h1)
    (fun ρ a0 a1 N => R2a7Mom.tail6 K O h1 ρ a0 a1 N)

theorem mom7 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h h0 : R) (hh : O.le K.zero h) (hhh : O.le h h0)
    (h01 : O.le h0 K.one) (hp : YMChain.Pos K O (K.add K.one (K.neg (pwR K h0 10)))) (n : Nat) :
    O.le (K.mul (pwR K (K.add K.one (K.neg (pwR K h0 10))) (7 + 1))
        (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) 7) (pwR K h (j * j))) n))
      (K.add (K.mul (pwR K (K.add K.one (K.neg (pwR K h0 10))) (7 + 1))
          (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) 7) (pwR K h0 (j * j))) 10))
        (K.mul (pwR K h0 (10 * 10)) (R2aSum.bnd K (K.add K.one (K.neg (pwR K h0 10))) (R2a7Mom.Cs7 K) 0))) :=
  momT K O h1 h10 h h0 hh hhh h01 hp 7 n (R2a7Mom.Cs7 K) rfl (R2a7Mom.nn7 K O h1)
    (fun ρ a0 a1 N => R2a7Mom.tail7 K O h1 ρ a0 a1 N)

theorem mom8 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h h0 : R) (hh : O.le K.zero h) (hhh : O.le h h0)
    (h01 : O.le h0 K.one) (hp : YMChain.Pos K O (K.add K.one (K.neg (pwR K h0 10)))) (n : Nat) :
    O.le (K.mul (pwR K (K.add K.one (K.neg (pwR K h0 10))) (8 + 1))
        (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) 8) (pwR K h (j * j))) n))
      (K.add (K.mul (pwR K (K.add K.one (K.neg (pwR K h0 10))) (8 + 1))
          (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) 8) (pwR K h0 (j * j))) 10))
        (K.mul (pwR K h0 (10 * 10)) (R2aSum.bnd K (K.add K.one (K.neg (pwR K h0 10))) (R2a7Mom.Cs8 K) 0))) :=
  momT K O h1 h10 h h0 hh hhh h01 hp 8 n (R2a7Mom.Cs8 K) rfl (R2a7Mom.nn8 K O h1)
    (fun ρ a0 a1 N => R2a7Mom.tail8 K O h1 ρ a0 a1 N)

theorem mom9 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h h0 : R) (hh : O.le K.zero h) (hhh : O.le h h0)
    (h01 : O.le h0 K.one) (hp : YMChain.Pos K O (K.add K.one (K.neg (pwR K h0 10)))) (n : Nat) :
    O.le (K.mul (pwR K (K.add K.one (K.neg (pwR K h0 10))) (9 + 1))
        (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) 9) (pwR K h (j * j))) n))
      (K.add (K.mul (pwR K (K.add K.one (K.neg (pwR K h0 10))) (9 + 1))
          (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) 9) (pwR K h0 (j * j))) 10))
        (K.mul (pwR K h0 (10 * 10)) (R2aSum.bnd K (K.add K.one (K.neg (pwR K h0 10))) (R2a7Mom.Cs9 K) 0))) :=
  momT K O h1 h10 h h0 hh hhh h01 hp 9 n (R2a7Mom.Cs9 K) rfl (R2a7Mom.nn9 K O h1)
    (fun ρ a0 a1 N => R2a7Mom.tail9 K O h1 ρ a0 a1 N)

theorem mom10 (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (h h0 : R) (hh : O.le K.zero h) (hhh : O.le h h0)
    (h01 : O.le h0 K.one) (hp : YMChain.Pos K O (K.add K.one (K.neg (pwR K h0 10)))) (n : Nat) :
    O.le (K.mul (pwR K (K.add K.one (K.neg (pwR K h0 10))) (10 + 1))
        (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) 10) (pwR K h (j * j))) n))
      (K.add (K.mul (pwR K (K.add K.one (K.neg (pwR K h0 10))) (10 + 1))
          (sumN K (fun j => K.mul (pwR K (cN K (j + 1)) 10) (pwR K h0 (j * j))) 10))
        (K.mul (pwR K h0 (10 * 10)) (R2aSum.bnd K (K.add K.one (K.neg (pwR K h0 10))) (R2a7Mom.Cs10 K) 0))) :=
  momT K O h1 h10 h h0 hh hhh h01 hp 10 n (R2a7Mom.Cs10 K) rfl (R2a7Mom.nn10 K O h1)
    (fun ρ a0 a1 N => R2a7Mom.tail10 K O h1 ρ a0 a1 N)

end R2a7GmI

#print axioms R2a7GmI.momT
#print axioms R2a7GmI.mom0
#print axioms R2a7GmI.mom1
#print axioms R2a7GmI.mom2
#print axioms R2a7GmI.mom3
#print axioms R2a7GmI.mom4
#print axioms R2a7GmI.mom5
#print axioms R2a7GmI.mom6
#print axioms R2a7GmI.mom7
#print axioms R2a7GmI.mom8
#print axioms R2a7GmI.mom9
#print axioms R2a7GmI.mom10
