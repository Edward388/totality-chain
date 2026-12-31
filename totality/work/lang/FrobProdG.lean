/-
  lang/FrobProdG — LGL Shimura step E9 (products: the trace of a tensor product). If the Frobenius of X has roots
  α_1, …, α_k on H^*(X) and that of Y has roots β_1, …, β_l, the Frobenius of X × Y acts on H^*(X) ⊗ H^*(Y) (Künneth)
  with roots α_i β_j (pl). The power sums multiply:
      (a b)^n = a^n b^n                                                                          (pw_mulr)
      Σ_(i,j) (α_i β_j)^n = (Σ_i α_i^n)(Σ_j β_j^n)                                               (ps_prod)
  so the Lefschetz traces, hence (with signs) the point counts, are multiplicative: #(X × Y)(F_(q^n)) =
  #X(F_(q^n)) #Y(F_(q^n)) at the level of the trace formula.
    pw_mulr, pl, psL_app, psL_map_mul, ps_prod and the ring identities m1, z0–z5
  Lean 4 core plus lang/FrobZetaG; proofs by hand (lib_ring), no axioms.
-/
import lang.FrobZetaG

namespace FrobProdG

open DetChain LibRing FrobZetaG

section
variable {R : Type} (K : CRing R)

theorem m1 (x y a b : R) : K.mul (K.mul x y) (K.mul a b) = K.mul (K.mul x a) (K.mul y b) := by lib_ring

/-- **(a b)^n = a^n b^n.** -/
theorem pw_mulr (a b : R) : ∀ n : Nat, FrobPow4.pw K (K.mul a b) n = K.mul (FrobPow4.pw K a n) (FrobPow4.pw K b n)
  | 0 => by
    show K.one = K.mul K.one K.one
    lib_ring
  | n + 1 => by
    show K.mul (FrobPow4.pw K (K.mul a b) n) (K.mul a b) = K.mul (K.mul (FrobPow4.pw K a n) a) (K.mul (FrobPow4.pw K b n) b)
    rw [pw_mulr a b n]
    exact m1 K _ _ a b

/-- the roots α_i β_j. -/
def pl : List R → List R → List R
  | [], _ => []
  | a :: t, bs => List.append (bs.map (K.mul a)) (pl t bs)

theorem z1 (x y z : R) : K.add (K.add x y) z = K.add x (K.add y z) := by lib_ring
theorem z0 (z : R) : z = K.add K.zero z := by lib_ring

theorem psL_app (n : Nat) (ys : List R) : ∀ xs : List R, psL K (List.append xs ys) n = K.add (psL K xs n) (psL K ys n)
  | [] => z0 K _
  | x :: t => by
    show K.add (FrobPow4.pw K x n) (psL K (List.append t ys) n) = K.add (K.add (FrobPow4.pw K x n) (psL K t n)) (psL K ys n)
    rw [psL_app n ys t]
    exact (z1 K _ _ _).symm

theorem z2 (a : R) : K.zero = K.mul a (K.zero : R) := by lib_ring
theorem z3 (a b s : R) : K.add (K.mul a b) (K.mul a s) = K.mul a (K.add b s) := by lib_ring

theorem psL_map_mul (n : Nat) (a : R) : ∀ bs : List R, psL K (bs.map (K.mul a)) n = K.mul (FrobPow4.pw K a n) (psL K bs n)
  | [] => z2 K _
  | b :: t => by
    show K.add (FrobPow4.pw K (K.mul a b) n) (psL K (t.map (K.mul a)) n) = K.mul (FrobPow4.pw K a n) (K.add (FrobPow4.pw K b n) (psL K t n))
    rw [pw_mulr K a b n, psL_map_mul n a t]
    exact z3 K _ _ _

theorem z4 (b : R) : K.zero = K.mul (K.zero : R) b := by lib_ring
theorem z5 (a s b : R) : K.add (K.mul a b) (K.mul s b) = K.mul (K.add a s) b := by lib_ring

/-- **Σ (α_i β_j)^n = (Σ α_i^n)(Σ β_j^n).** -/
theorem ps_prod (n : Nat) (bs : List R) : ∀ as : List R, psL K (pl K as bs) n = K.mul (psL K as n) (psL K bs n)
  | [] => z4 K _
  | a :: t => by
    show psL K (List.append (bs.map (K.mul a)) (pl K t bs)) n = K.mul (K.add (FrobPow4.pw K a n) (psL K t n)) (psL K bs n)
    rw [psL_app K n, psL_map_mul K n a bs, ps_prod n bs t]
    exact z5 K _ _ _

end

end FrobProdG

#print axioms FrobProdG.m1
#print axioms FrobProdG.pw_mulr
#print axioms FrobProdG.pl
#print axioms FrobProdG.z1
#print axioms FrobProdG.z0
#print axioms FrobProdG.psL_app
#print axioms FrobProdG.z2
#print axioms FrobProdG.z3
#print axioms FrobProdG.psL_map_mul
#print axioms FrobProdG.z4
#print axioms FrobProdG.z5
#print axioms FrobProdG.ps_prod
