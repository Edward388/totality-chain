/-
  lib/Cl6Term.lean — T46 shared library (G1092a): the summand (−1)^{k+m} ω(k+2m) q^{k(k−1)/2 + m²} and its factorization along j = k + 2m = 3t + s.

  Exponent functions ℤ → ℕ (cases on Int, via tri; cast lemmas c2_* in doubled form):
    trN k = k(k−1)/2,  C0 t = t(3t−1)/2,  C1 t = t(3t+1)/2,  C2 t = 3t(t+1)/2 + 1,  D0 m = m(3m+1),  D1 m = m(3m−1),  D2 m = 3m(m−1)
    G ω q k m = (−1)^{k+m} ω(k+2m) q^{trN k + m²}
    gfac0/1/2   G(3t+s − 2(m+t), m+t) = (−1)^s ω(3t+s) q^{C_s t} · (−1)^m q^{D_s m}
  (the regrouping behind Σ(6n+1)q^{n(3n+1)/2} = (q;q)⁵/(q²;q²)²). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.QuintProd
import lib.JacobiDiag

namespace LibCl6Term
open DetChain LibRing LibSum LibSemi LibInt LibZPow LibQuintTerm LibQBinom LibQuintProd

def trN : Int → Nat
  | Int.ofNat n => tri n
  | Int.negSucc n => tri (n + 2)
def C0 : Int → Nat
  | Int.ofNat n => 3 * tri n + n
  | Int.negSucc n => 3 * tri (n + 1) + 2 * (n + 1)
def C1 : Int → Nat
  | Int.ofNat n => 3 * tri n + 2 * n
  | Int.negSucc n => 3 * tri (n + 1) + (n + 1)
def C2 : Int → Nat
  | Int.ofNat n => 3 * tri (n + 1) + 1
  | Int.negSucc n => 3 * tri (n + 1) + 1
def D0 : Int → Nat
  | Int.ofNat n => n * (3 * n + 1)
  | Int.negSucc n => (n + 1) * (3 * n + 2)
def D1 : Int → Nat
  | Int.ofNat 0 => 0
  | Int.ofNat (n + 1) => (n + 1) * (3 * n + 2)
  | Int.negSucc n => (n + 1) * (3 * n + 4)
def D2 : Int → Nat
  | Int.ofNat 0 => 0
  | Int.ofNat (n + 1) => 3 * (n + 1) * n
  | Int.negSucc n => 3 * (n + 1) * (n + 2)

theorem tri2 (n : Nat) : Int.ofNat (tri n) + Int.ofNat (tri n) = Int.ofNat n * Int.ofNat n - Int.ofNat n := by
  have h := tri_dbl0 n
  have h' : Int.ofNat (tri n + tri n + n) = Int.ofNat (n * n) := congrArg Int.ofNat h
  show _ = Int.ofNat (n * n) - Int.ofNat n
  rw [← h']; show _ = Int.ofNat (tri n) + Int.ofNat (tri n) + Int.ofNat n - Int.ofNat n; lib_int

theorem c2_trN : ∀ k : Int, 2 * Int.ofNat (trN k) = k * (k - 1)
  | Int.ofNat n => by
    show 2 * Int.ofNat (tri n) = Int.ofNat n * (Int.ofNat n - 1)
    rw [show 2 * Int.ofNat (tri n) = Int.ofNat (tri n) + Int.ofNat (tri n) by lib_int, tri2]; lib_int
  | Int.negSucc n => by
    show 2 * Int.ofNat (tri (n + 2)) = -(Int.ofNat n + 1) * (-(Int.ofNat n + 1) - 1)
    rw [show 2 * Int.ofNat (tri (n + 2)) = Int.ofNat (tri (n + 2)) + Int.ofNat (tri (n + 2)) by lib_int, tri2]
    show (Int.ofNat n + 2) * (Int.ofNat n + 2) - (Int.ofNat n + 2) = _; lib_int
theorem c2_C0 : ∀ t : Int, 2 * Int.ofNat (C0 t) = t * (3 * t - 1)
  | Int.ofNat n => by
    show 2 * (3 * Int.ofNat (tri n) + Int.ofNat n) = _
    have h := tri2 n
    show _ = Int.ofNat n * (3 * Int.ofNat n - 1)
    rw [show 2 * (3 * Int.ofNat (tri n) + Int.ofNat n) = 3 * (Int.ofNat (tri n) + Int.ofNat (tri n)) + 2 * Int.ofNat n by lib_int, h]; lib_int
  | Int.negSucc n => by
    show 2 * (3 * Int.ofNat (tri (n + 1)) + 2 * (Int.ofNat n + 1)) = -(Int.ofNat n + 1) * (3 * -(Int.ofNat n + 1) - 1)
    have h := tri2 (n + 1)
    rw [show 2 * (3 * Int.ofNat (tri (n + 1)) + 2 * (Int.ofNat n + 1)) = 3 * (Int.ofNat (tri (n + 1)) + Int.ofNat (tri (n + 1))) + 4 * (Int.ofNat n + 1) by lib_int, h]
    show 3 * ((Int.ofNat n + 1) * (Int.ofNat n + 1) - (Int.ofNat n + 1)) + 4 * (Int.ofNat n + 1) = _; lib_int
theorem c2_C1 : ∀ t : Int, 2 * Int.ofNat (C1 t) = t * (3 * t + 1)
  | Int.ofNat n => by
    show 2 * (3 * Int.ofNat (tri n) + 2 * Int.ofNat n) = Int.ofNat n * (3 * Int.ofNat n + 1)
    have h := tri2 n
    rw [show 2 * (3 * Int.ofNat (tri n) + 2 * Int.ofNat n) = 3 * (Int.ofNat (tri n) + Int.ofNat (tri n)) + 4 * Int.ofNat n by lib_int, h]; lib_int
  | Int.negSucc n => by
    show 2 * (3 * Int.ofNat (tri (n + 1)) + (Int.ofNat n + 1)) = -(Int.ofNat n + 1) * (3 * -(Int.ofNat n + 1) + 1)
    have h := tri2 (n + 1)
    rw [show 2 * (3 * Int.ofNat (tri (n + 1)) + (Int.ofNat n + 1)) = 3 * (Int.ofNat (tri (n + 1)) + Int.ofNat (tri (n + 1))) + 2 * (Int.ofNat n + 1) by lib_int, h]
    show 3 * ((Int.ofNat n + 1) * (Int.ofNat n + 1) - (Int.ofNat n + 1)) + 2 * (Int.ofNat n + 1) = _; lib_int
theorem c2_C2 : ∀ t : Int, 2 * Int.ofNat (C2 t) = 3 * t * (t + 1) + 2
  | Int.ofNat n => by
    show 2 * (3 * Int.ofNat (tri (n + 1)) + 1) = 3 * Int.ofNat n * (Int.ofNat n + 1) + 2
    have h := tri2 (n + 1)
    rw [show 2 * (3 * Int.ofNat (tri (n + 1)) + 1) = 3 * (Int.ofNat (tri (n + 1)) + Int.ofNat (tri (n + 1))) + 2 by lib_int, h]
    show 3 * ((Int.ofNat n + 1) * (Int.ofNat n + 1) - (Int.ofNat n + 1)) + 2 = _; lib_int
  | Int.negSucc n => by
    show 2 * (3 * Int.ofNat (tri (n + 1)) + 1) = 3 * -(Int.ofNat n + 1) * (-(Int.ofNat n + 1) + 1) + 2
    have h := tri2 (n + 1)
    rw [show 2 * (3 * Int.ofNat (tri (n + 1)) + 1) = 3 * (Int.ofNat (tri (n + 1)) + Int.ofNat (tri (n + 1))) + 2 by lib_int, h]
    show 3 * ((Int.ofNat n + 1) * (Int.ofNat n + 1) - (Int.ofNat n + 1)) + 2 = _; lib_int
theorem c_D0 : ∀ m : Int, Int.ofNat (D0 m) = m * (3 * m + 1)
  | Int.ofNat n => rfl
  | Int.negSucc n => by show (Int.ofNat n + 1) * (3 * Int.ofNat n + 2) = -(Int.ofNat n + 1) * (3 * -(Int.ofNat n + 1) + 1); lib_int
theorem c_D1 : ∀ m : Int, Int.ofNat (D1 m) = m * (3 * m - 1)
  | Int.ofNat 0 => by show (0 : Int) = 0 * (3 * 0 - 1); lib_int
  | Int.ofNat (n + 1) => by show (Int.ofNat n + 1) * (3 * Int.ofNat n + 2) = (Int.ofNat n + 1) * (3 * (Int.ofNat n + 1) - 1); lib_int
  | Int.negSucc n => by show (Int.ofNat n + 1) * (3 * Int.ofNat n + 4) = -(Int.ofNat n + 1) * (3 * -(Int.ofNat n + 1) - 1); lib_int
theorem c_D2 : ∀ m : Int, Int.ofNat (D2 m) = 3 * m * (m - 1)
  | Int.ofNat 0 => by show (0 : Int) = 3 * 0 * (0 - 1); lib_int
  | Int.ofNat (n + 1) => by show 3 * (Int.ofNat n + 1) * Int.ofNat n = 3 * (Int.ofNat n + 1) * (Int.ofNat n + 1 - 1); lib_int
  | Int.negSucc n => by show 3 * (Int.ofNat n + 1) * (Int.ofNat n + 2) = 3 * -(Int.ofNat n + 1) * (-(Int.ofNat n + 1) - 1); lib_int

theorem cancel2 (a b : Int) (h : 2 * a = 2 * b) : a = b := by
  have h0 : LibInt.intR.mul 2 (a - b) = LibInt.intR.zero := by
    show 2 * (a - b) = 0
    rw [show 2 * (a - b) = 2 * a - 2 * b by lib_int, h]; lib_int
  cases LibInt.int_noZD 2 (a - b) h0 with
  | inl h2 => exact absurd h2 (by decide)
  | inr h3 =>
    have h3' : a - b = 0 := h3
    calc a = (a - b) + b := by lib_int
      _ = b := by rw [h3']; lib_int

theorem f0 (t m : Int) : trN (t + 0 - 2 * m) + sqN (m + t) = C0 t + D0 m := by
  apply nat_eq
  have h : 2 * Int.ofNat (trN (t + 0 - 2 * m) + sqN (m + t)) = 2 * Int.ofNat (C0 t + D0 m) := by
    show 2 * (Int.ofNat (trN (t + 0 - 2 * m)) + Int.ofNat (sqN (m + t))) = 2 * (Int.ofNat (C0 t) + Int.ofNat (D0 m))
    rw [show ∀ a b : Int, 2 * (a + b) = 2 * a + 2 * b from fun a b => by lib_int, show ∀ a b : Int, 2 * (a + b) = 2 * a + 2 * b from fun a b => by lib_int,
      c2_trN, c_sqN, c2_C0, c_D0]; lib_int
  exact cancel2 _ _ h

theorem f1 (t m : Int) : trN (t + 1 - 2 * m) + sqN (m + t) = C1 t + D1 m := by
  apply nat_eq
  have h : 2 * Int.ofNat (trN (t + 1 - 2 * m) + sqN (m + t)) = 2 * Int.ofNat (C1 t + D1 m) := by
    show 2 * (Int.ofNat (trN (t + 1 - 2 * m)) + Int.ofNat (sqN (m + t))) = 2 * (Int.ofNat (C1 t) + Int.ofNat (D1 m))
    rw [show ∀ a b : Int, 2 * (a + b) = 2 * a + 2 * b from fun a b => by lib_int, show ∀ a b : Int, 2 * (a + b) = 2 * a + 2 * b from fun a b => by lib_int,
      c2_trN, c_sqN, c2_C1, c_D1]; lib_int
  exact cancel2 _ _ h
theorem f2 (t m : Int) : trN (t + 2 - 2 * m) + sqN (m + t) = C2 t + D2 m := by
  apply nat_eq
  have h : 2 * Int.ofNat (trN (t + 2 - 2 * m) + sqN (m + t)) = 2 * Int.ofNat (C2 t + D2 m) := by
    show 2 * (Int.ofNat (trN (t + 2 - 2 * m)) + Int.ofNat (sqN (m + t))) = 2 * (Int.ofNat (C2 t) + Int.ofNat (D2 m))
    rw [show ∀ a b : Int, 2 * (a + b) = 2 * a + 2 * b from fun a b => by lib_int, show ∀ a b : Int, 2 * (a + b) = 2 * a + 2 * b from fun a b => by lib_int,
      c2_trN, c_sqN, c2_C2, c_D2]; lib_int
  exact cancel2 _ _ h

section Fac
variable {R : Type} (K : CRing R) (om : Int → R) (q : R)

/-- the summand (−1)^{k+m} ω(k+2m) q^{k(k−1)/2 + m²} -/
def G (k m : Int) : R :=
  K.mul (K.mul (sg K k) (sg K m)) (K.mul (om (k + 2 * m)) (pw K q (trN k + sqN m)))

theorem gfac_gen (s : Int) (A B : Int → Nat) (hAB : ∀ t m, trN (t + s - 2 * m) + sqN (m + t) = A t + B m) (t m : Int) :
    G K om q (3 * t + s - 2 * (m + t)) (m + t)
      = K.mul (K.mul (sg K s) (K.mul (om (3 * t + s)) (pw K q (A t)))) (K.mul (sg K m) (pw K q (B m))) := by
  unfold G
  rw [show 3 * t + s - 2 * (m + t) = t + s - 2 * m by lib_int, show t + s - 2 * m + 2 * (m + t) = 3 * t + s by lib_int, hAB,
    LibLucasDbl.pw_add' K q (A t) (B m)]
  rw [show t + s - 2 * m = (t + s) + (-m + -m) by lib_int, sg_add, sg_two, sg_add, sg_add K m t]
  have ht := sg_sq K t
  lib_lcz K [ht] [K.mul (K.mul (sg K s) (sg K m)) (K.mul (om (3 * t + s)) (K.mul (pw K q (A t)) (pw K q (B m))))]

end Fac

section Supp
variable {R : Type} (K : CRing R) (om : Int → R) (q : R) (r : Nat) (hP : ∀ e, r < e → pw K q e = K.zero)

include hP in
theorem G_zero (k m : Int) (h : r < trN k + sqN m) : G K om q k m = K.zero := by
  unfold G; rw [hP _ h]; lib_ring

theorem trN_big (c : Nat) : c ≤ trN (Int.ofNat c) + 1 := LibJacobiDiag.tri_ge c
theorem trN_big_neg (c : Nat) : c + 1 ≤ trN (- Int.ofNat (c + 1)) + 1 := by
  show c + 1 ≤ tri (c + 2) + 1
  exact Nat.le_trans (LibJacobiDiag.tri_ge (c + 1)) (Nat.succ_le_succ (Nat.le_add_right (tri (c + 1)) (c + 1)))

include hP in
theorem suppK2 (n : Nat) (hn : r < n) (m : Int) : LibZSum.Supp K (fun k => G K om q k m) n := by
  intro i
  constructor
  · apply G_zero K om q r hP
    have h := trN_big (n + 1 + i)
    have h2 : n ≤ trN (Int.ofNat (n + 1 + i)) := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.le_add_right _ i) h)
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hn h2) (Nat.le_add_right _ _)
  · apply G_zero K om q r hP
    rw [show n + 1 + i = (n + i) + 1 by lib_nat]
    have h := trN_big_neg (n + i)
    have h2 : n ≤ trN (- Int.ofNat (n + i + 1)) := Nat.le_of_succ_le_succ (Nat.le_trans (Nat.succ_le_succ (Nat.le_add_right n i)) h)
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hn h2) (Nat.le_add_right _ _)

include hP in
theorem suppM2 (n : Nat) (hn : r < n) (Gk : Int → Int) : LibZSum.Supp K (fun m => G K om q (Gk m) m) n := by
  intro i
  have big : r < (n + 1 + i) * (n + 1 + i) :=
    Nat.lt_of_lt_of_le hn (Nat.le_trans (Nat.le_trans (Nat.le_succ n) (Nat.le_add_right _ i)) (LibQuintRegroup.le_sq' _))
  constructor
  · exact G_zero K om q r hP _ _ (Nat.lt_of_lt_of_le big (Nat.le_add_left _ _))
  · apply G_zero K om q r hP
    rw [show sqN (- Int.ofNat (n + 1 + i)) = (n + 1 + i) * (n + 1 + i) from LibQuintSplit.sqN_negOfNat _]
    exact Nat.lt_of_lt_of_le big (Nat.le_add_left _ _)

include hP in
theorem suppJ2 (n : Nat) (hn : r < n) : LibZSum.Supp K (fun j => LibZSum.zs K (fun m => G K om q (j - 2 * m) m) n) (3 * n) := by
  intro i
  constructor
  · show LibZSum.zs K (fun m => G K om q (Int.ofNat (3 * n + 1 + i) - 2 * m) m) n = K.zero
    unfold LibZSum.zs
    apply LibZSum.sum_zero_of K _ _
    intro i' hi'
    obtain ⟨e, he⟩ := LibMacMahon.exists_add (Nat.le_of_lt_succ hi')
    apply G_zero K om q r hP
    rw [show Int.ofNat (3 * n + 1 + i) - 2 * (Int.ofNat i' - Int.ofNat n) = Int.ofNat (n + 1 + i + 2 * e) by
      have he' : Int.ofNat (n + n) = Int.ofNat i' + Int.ofNat e := by rw [he]; rfl
      show 3 * Int.ofNat n + 1 + Int.ofNat i - 2 * (Int.ofNat i' - Int.ofNat n) = Int.ofNat n + 1 + Int.ofNat i + 2 * Int.ofNat e
      have : Int.ofNat i' = Int.ofNat n + Int.ofNat n - Int.ofNat e := by
        rw [show Int.ofNat n + Int.ofNat n = Int.ofNat (n + n) from rfl, he']; lib_int
      rw [this]; lib_int]
    have h := trN_big (n + 1 + i + 2 * e)
    have h1 : n + 1 ≤ n + 1 + i + 2 * e := Nat.le_trans (Nat.le_add_right _ i) (Nat.le_add_right _ _)
    have h2 : n ≤ trN (Int.ofNat (n + 1 + i + 2 * e)) := Nat.le_of_succ_le_succ (Nat.le_trans h1 h)
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hn h2) (Nat.le_add_right _ _)
  · show LibZSum.zs K (fun m => G K om q (- Int.ofNat (3 * n + 1 + i) - 2 * m) m) n = K.zero
    unfold LibZSum.zs
    apply LibZSum.sum_zero_of K _ _
    intro i' _
    apply G_zero K om q r hP
    rw [show - Int.ofNat (3 * n + 1 + i) - 2 * (Int.ofNat i' - Int.ofNat n) = - Int.ofNat ((n + i + 2 * i') + 1) by
      show -(3 * Int.ofNat n + 1 + Int.ofNat i) - 2 * (Int.ofNat i' - Int.ofNat n) = -(Int.ofNat n + Int.ofNat i + 2 * Int.ofNat i' + 1); lib_int]
    have h := trN_big_neg (n + i + 2 * i')
    have h1 : n + 1 ≤ n + i + 2 * i' + 1 := Nat.succ_le_succ (Nat.le_trans (Nat.le_add_right n i) (Nat.le_add_right _ _))
    have h2 : n ≤ trN (- Int.ofNat (n + i + 2 * i' + 1)) := Nat.le_of_succ_le_succ (Nat.le_trans h1 h)
    exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hn h2) (Nat.le_add_right _ _)

end Supp

end LibCl6Term

#print axioms LibCl6Term.f0
#print axioms LibCl6Term.f1
#print axioms LibCl6Term.f2
#print axioms LibCl6Term.gfac_gen
#print axioms LibCl6Term.suppK2
#print axioms LibCl6Term.suppM2
#print axioms LibCl6Term.suppJ2

#print axioms LibCl6Term.tri2
#print axioms LibCl6Term.c2_trN
#print axioms LibCl6Term.c2_C0
#print axioms LibCl6Term.c2_C1
#print axioms LibCl6Term.c2_C2
#print axioms LibCl6Term.c_D0
#print axioms LibCl6Term.c_D1
#print axioms LibCl6Term.c_D2
#print axioms LibCl6Term.cancel2
#print axioms LibCl6Term.G_zero
#print axioms LibCl6Term.trN_big
#print axioms LibCl6Term.trN_big_neg
