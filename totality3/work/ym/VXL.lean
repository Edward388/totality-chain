/-
  ym/VXL — T45, G56e-4b5f (a)(I): the inner-condition polynomial as a computable sparse list.
  With S = L + 1, a_k = |2k − L|, b_k = |2k − L − 1| (k ≤ L), Z = y²:
      A_L(M)(Z) = Σ_k [(M² − a_k²) Z^{a_k²} − (M² − b_k²) Z^{b_k²}],   α_L(Z) = Σ_k [Z^{a_k²} − Z^{b_k²}],
      X_L(Z)    = (1 − Z)·A_L(S) − Z^{S+1}·α_L.
  terms L n m lists the six monomials of each k < m (unmerged); val Z 1 (terms L n (L+1)) = X_L (val_terms),
  so the kernel certificate can be run on dense (scale D (terms L n (L+1))) with no per-L ring identity.
  Lean 4 core only, no axioms.
-/
import ym.VRcLink
import ym.CgSplit
import ym.QBinom

namespace VXL

open DetChain LibRing PolyBox VSparse SU2Char

variable {R : Type} (K : CRing R)

def sub (a b : R) : R := K.add a (K.neg b)

def AL (Z : R) (L M : Nat) : R := QBinom.sumN K (fun k =>
  sub K (K.mul (sub K (cN K (M * M)) (cN K (CgSplit.dist (2 * k) L * CgSplit.dist (2 * k) L)))
          (pw K Z (CgSplit.dist (2 * k) L * CgSplit.dist (2 * k) L)))
        (K.mul (sub K (cN K (M * M)) (cN K (CgSplit.dist (2 * k) (L + 1) * CgSplit.dist (2 * k) (L + 1))))
          (pw K Z (CgSplit.dist (2 * k) (L + 1) * CgSplit.dist (2 * k) (L + 1))))) (L + 1)

def alphaL (Z : R) (L : Nat) : R := QBinom.sumN K (fun k =>
  sub K (pw K Z (CgSplit.dist (2 * k) L * CgSplit.dist (2 * k) L))
        (pw K Z (CgSplit.dist (2 * k) (L + 1) * CgSplit.dist (2 * k) (L + 1)))) (L + 1)

def XL (Z : R) (L : Nat) : R :=
  sub K (K.mul (sub K K.one Z) (AL K Z L (L + 1))) (K.mul (pw K Z (L + 2)) (alphaL K Z L))

/-- six monomials of index k; total degree n (the f slot is n − e, only checked by degOK) -/
def six (L n a b : Nat) : List (Nat × Nat × (Nat × Nat)) :=
  [(a * a, n - a * a, ((L + 1) * (L + 1), a * a)),
   (a * a + 1, n - (a * a + 1), (a * a, (L + 1) * (L + 1))),
   (b * b, n - b * b, (b * b, (L + 1) * (L + 1))),
   (b * b + 1, n - (b * b + 1), ((L + 1) * (L + 1), b * b)),
   (a * a + (L + 2), n - (a * a + (L + 2)), (0, 1)),
   (b * b + (L + 2), n - (b * b + (L + 2)), (1, 0))]

def terms (L n : Nat) : Nat → List (Nat × Nat × (Nat × Nat))
  | 0 => []
  | m + 1 => terms L n m ++ six L n (CgSplit.dist (2 * m) L) (CgSplit.dist (2 * m) (L + 1))

theorem val_cons (Z W : R) (e f : Nat) (c : Nat × Nat) (r : List (Nat × Nat × (Nat × Nat))) :
    val K Z W ((e, f, c) :: r) = K.add (K.mul (K.mul (ev0 K c) (pw K Z e)) (pw K W f)) (val K Z W r) := rfl

theorem val_nil (Z W : R) : val K Z W [] = K.zero := rfl

theorem val_app (Z : R) : ∀ u v : List (Nat × Nat × (Nat × Nat)),
    val K Z K.one (u ++ v) = K.add (val K Z K.one u) (val K Z K.one v)
  | [], v => (K.zero_add _).symm
  | (e, f, c) :: u, v => by
    show K.add _ (val K Z K.one (u ++ v)) = K.add (K.add _ (val K Z K.one u)) (val K Z K.one v)
    rw [val_app Z u v, K.add_assoc]

theorem val_six (Z : R) (L n a b : Nat) :
    val K Z K.one (six L n a b) =
      K.add (sub K (K.mul (sub K K.one Z) (sub K (K.mul (sub K (cN K ((L + 1) * (L + 1))) (cN K (a * a))) (pw K Z (a * a)))
          (K.mul (sub K (cN K ((L + 1) * (L + 1))) (cN K (b * b))) (pw K Z (b * b)))))
        (K.mul (pw K Z (L + 2)) (sub K (pw K Z (a * a)) (pw K Z (b * b))))) K.zero := by
  have z1 : pw K Z 1 = Z := by show K.mul K.one Z = Z; lib_ring
  have c1 : cN K 1 = K.one := by show K.add K.one K.zero = K.one; lib_ring
  have c0 : cN K 0 = K.zero := rfl
  unfold six
  repeat rw [val_cons]
  rw [val_nil]
  repeat rw [VRcLink.pw_one]
  rw [VRcLink.pw_add K Z (a * a) 1, VRcLink.pw_add K Z (b * b) 1, VRcLink.pw_add K Z (a * a) (L + 2),
    VRcLink.pw_add K Z (b * b) (L + 2), z1]
  unfold ev0 sub
  rw [c1, c0]
  generalize pw K Z (a * a) = P; generalize pw K Z (b * b) = Q; generalize pw K Z (L + 2) = T
  generalize cN K ((L + 1) * (L + 1)) = s; generalize cN K (a * a) = u; generalize cN K (b * b) = v
  lib_ring

theorem val_terms (Z : R) (L n : Nat) : ∀ m,
    val K Z K.one (terms L n m) = sub K (K.mul (sub K K.one Z)
        (QBinom.sumN K (fun k =>
          sub K (K.mul (sub K (cN K ((L + 1) * (L + 1))) (cN K (CgSplit.dist (2 * k) L * CgSplit.dist (2 * k) L)))
                  (pw K Z (CgSplit.dist (2 * k) L * CgSplit.dist (2 * k) L)))
                (K.mul (sub K (cN K ((L + 1) * (L + 1))) (cN K (CgSplit.dist (2 * k) (L + 1) * CgSplit.dist (2 * k) (L + 1))))
                  (pw K Z (CgSplit.dist (2 * k) (L + 1) * CgSplit.dist (2 * k) (L + 1))))) m))
      (K.mul (pw K Z (L + 2)) (QBinom.sumN K (fun k =>
          sub K (pw K Z (CgSplit.dist (2 * k) L * CgSplit.dist (2 * k) L))
                (pw K Z (CgSplit.dist (2 * k) (L + 1) * CgSplit.dist (2 * k) (L + 1)))) m))
  | 0 => by show K.zero = K.add (K.mul _ K.zero) (K.neg (K.mul _ K.zero)); lib_ring
  | m + 1 => by
    show val K Z K.one (terms L n m ++ six L n _ _) = _
    have hs : ∀ (f : Nat → R) (j : Nat), QBinom.sumN K f (j + 1) = K.add (QBinom.sumN K f j) (f j) := fun _ _ => rfl
    rw [val_app, val_six, val_terms Z L n m, hs, hs]
    unfold sub
    generalize pw K Z (L + 2) = T
    generalize pw K Z (CgSplit.dist (2 * m) L * CgSplit.dist (2 * m) L) = P
    generalize pw K Z (CgSplit.dist (2 * m) (L + 1) * CgSplit.dist (2 * m) (L + 1)) = Q
    generalize cN K ((L + 1) * (L + 1)) = s
    generalize cN K (CgSplit.dist (2 * m) L * CgSplit.dist (2 * m) L) = u
    generalize cN K (CgSplit.dist (2 * m) (L + 1) * CgSplit.dist (2 * m) (L + 1)) = v
    lib_ring

theorem val_XL (Z : R) (L n : Nat) : val K Z K.one (terms L n (L + 1)) = XL K Z L :=
  val_terms K Z L n (L + 1)

end VXL

#print axioms VXL.val_cons
#print axioms VXL.val_nil
#print axioms VXL.val_app
#print axioms VXL.val_six
#print axioms VXL.val_terms
#print axioms VXL.val_XL
