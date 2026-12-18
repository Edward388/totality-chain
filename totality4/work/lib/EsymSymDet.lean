/-
  lib/EsymSymDet.lean — T46 shared library: the determinant of Sym^n (product of its roots) is det^(n(n+1)/2),
  i.e. the central character of Sym^n.
    prd          product of a list;  ln  length of a list (own recursion)
    prd_perm     permuted lists have the same product
    prd_app      prd (A ++ B) = prd A · prd B
    prd_map      prd (A scaled by c) = c^(ln A) · prd A
    tri          tri 0 = 0, tri (n+1) = tri n + n + 1
    ln_rts       ln (rts a b i j) = i + 1
    pw_add, pw_mul  x^(m+n) = x^m x^n, (xy)^n = x^n y^n
    prd_rts      prd (rts a b n 0) = (a b)^(tri n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSymLBridge

namespace LibEsymSymDet
open DetChain LibRing LibTlatSymEsym LibEsymProdAlg LibEsymCGAll

section
variable {V : Type} (K : CRing V)

def prd : List V → V
  | [] => K.one
  | x :: L => K.mul x (prd L)

def ln : List V → Nat
  | [] => 0
  | _ :: L => ln L + 1

theorem prd_perm {A B : List V} (h : List.Perm A B) : prd K A = prd K B := by
  induction h with
  | nil => rfl
  | cons x _ ih => show K.mul x (prd K _) = K.mul x (prd K _); rw [ih]
  | swap x y l => show K.mul y (K.mul x (prd K l)) = K.mul x (K.mul y (prd K l)); lib_ring
  | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2

theorem prd_app : ∀ A B : List V, prd K (A ++ B) = K.mul (prd K A) (prd K B)
  | [], B => by show prd K B = K.mul K.one (prd K B); lib_ring
  | x :: A, B => by
    show K.mul x (prd K (A ++ B)) = K.mul (K.mul x (prd K A)) (prd K B)
    rw [prd_app A B]; lib_ring

theorem prd_map (c : V) : ∀ A : List V, prd K (A.map (K.mul c)) = K.mul (LibTlatUpPow.pw K c (ln A)) (prd K A)
  | [] => by show K.one = K.mul K.one K.one; lib_ring
  | x :: A => by
    show K.mul (K.mul c x) (prd K (A.map (K.mul c))) = K.mul (K.mul (LibTlatUpPow.pw K c (ln A)) c) (K.mul x (prd K A))
    rw [prd_map c A]; lib_ring

theorem ln_map (c : V) : ∀ A : List V, ln (A.map (K.mul c)) = ln A
  | [] => rfl
  | _ :: A => by show ln (A.map (K.mul c)) + 1 = ln A + 1; rw [ln_map c A]

theorem ln_app : ∀ A B : List V, ln (A ++ B) = ln A + ln B
  | [], B => by show ln B = 0 + ln B; lib_nat
  | _ :: A, B => by
    show ln (A ++ B) + 1 = ln A + 1 + ln B
    rw [ln_app A B]; lib_nat

def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + n + 1

theorem pw_add (x : V) (m : Nat) : ∀ n, LibTlatUpPow.pw K x (m + n) = K.mul (LibTlatUpPow.pw K x m) (LibTlatUpPow.pw K x n)
  | 0 => by show LibTlatUpPow.pw K x m = K.mul (LibTlatUpPow.pw K x m) K.one; lib_ring
  | n + 1 => by
    show K.mul (LibTlatUpPow.pw K x (m + n)) x = K.mul (LibTlatUpPow.pw K x m) (K.mul (LibTlatUpPow.pw K x n) x)
    rw [pw_add x m n]; lib_ring

theorem pw_mul (x y : V) : ∀ n, LibTlatUpPow.pw K (K.mul x y) n = K.mul (LibTlatUpPow.pw K x n) (LibTlatUpPow.pw K y n)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | n + 1 => by
    show K.mul (LibTlatUpPow.pw K (K.mul x y) n) (K.mul x y)
      = K.mul (K.mul (LibTlatUpPow.pw K x n) x) (K.mul (LibTlatUpPow.pw K y n) y)
    rw [pw_mul x y n]; lib_ring

variable (a b : V)

theorem ln_rts : ∀ i j : Nat, ln (rts K a b i j) = i + 1
  | 0, _ => rfl
  | i + 1, j => by show ln (rts K a b i (j + 1)) + 1 = i + 1 + 1; rw [ln_rts i (j + 1)]

/-- **The determinant of Sym^n is det^(n(n+1)/2).** -/
theorem prd_rts : ∀ n : Nat, prd K (rts K a b n 0) = LibTlatUpPow.pw K (K.mul a b) (tri n)
  | 0 => by show K.mul K.one K.one = K.one; lib_ring
  | 1 => by
    show K.mul (K.mul (K.mul K.one a) K.one) (K.mul (K.mul K.one b) K.one) = K.mul K.one (K.mul a b)
    lib_ring
  | n + 2 => by
    rw [prd_perm K (LibEsymSymLBridge.rts_two K a b n), prd_app, prd_map, ln_rts, prd_rts n,
      show tri (n + 2) = tri n + ((n + 1) + (n + 2)) from by show tri n + n + 1 + (n + 1) + 1 = _; lib_nat,
      pw_add K (K.mul a b) (tri n), pw_add K (K.mul a b) (n + 1), pw_mul K a b (n + 1), pw_mul K a b (n + 2)]
    have hp : prd K [LibTlatUpPow.pw K a (n + 2), LibTlatUpPow.pw K b (n + 2)]
      = K.mul (LibTlatUpPow.pw K a (n + 2)) (K.mul (LibTlatUpPow.pw K b (n + 2)) K.one) := rfl
    rw [hp]; lib_ring
end

end LibEsymSymDet

#print axioms LibEsymSymDet.prd_perm
#print axioms LibEsymSymDet.prd_app
#print axioms LibEsymSymDet.prd_map
#print axioms LibEsymSymDet.ln_map
#print axioms LibEsymSymDet.ln_app
#print axioms LibEsymSymDet.pw_add
#print axioms LibEsymSymDet.pw_mul
#print axioms LibEsymSymDet.ln_rts
#print axioms LibEsymSymDet.prd_rts
