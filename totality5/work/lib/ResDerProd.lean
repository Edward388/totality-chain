/-
  lib/ResDerProd.lean — T46 shared library: the product rule for (x − b)·q in carry form and the derivative of a
  split polynomial at a root (any commutative ring).
    ev_derA_lgo   ev (derA k ((x − b) q + c)) x = k c + (x − b) ev (derA k q) x + x ev q x
    ev_der_lmul   ev (der ((x − b) q)) x = ev q x + (x − b) ev (der q) x
    der_split_at  f = Π over pre ++ c :: post of (x − ·):  f'(c) = Π_(a ∈ pre) (c − a) · Π_(a ∈ post) (c − a)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.ResDerSplit

namespace LibResDerProd
open DetChain LibRing LibPoly LibResRoots LibPolyDer LibPolyFactor

variable {R : Type} (K : CRing R)

theorem ev_derA_lgo (b x : R) : ∀ (q : List R) (c : R) (k : Nat),
    ev K (derA K k (lgo K b q c)) x
      = K.add (K.add (K.mul (castN K k) c) (K.mul (K.add x (K.neg b)) (ev K (derA K k q) x))) (K.mul x (ev K q x))
  | [], c, k => by
    show K.add (K.mul (castN K k) c) (K.mul x K.zero) = K.add (K.add _ (K.mul _ K.zero)) (K.mul x K.zero); lib_ring
  | d :: q, c, k => by
    show K.add (K.mul (castN K k) (K.add c (K.neg (K.mul b d)))) (K.mul x (ev K (derA K (k + 1) (lgo K b q d)) x))
      = K.add (K.add (K.mul (castN K k) c) (K.mul (K.add x (K.neg b))
          (K.add (K.mul (castN K k) d) (K.mul x (ev K (derA K (k + 1) q) x))))) (K.mul x (K.add d (K.mul x (ev K q x))))
    rw [ev_derA_lgo b x q d (k + 1)]
    show K.add (K.mul (castN K k) (K.add c (K.neg (K.mul b d)))) (K.mul x (K.add (K.add (K.mul (K.add K.one (castN K k)) d)
      (K.mul (K.add x (K.neg b)) (ev K (derA K (k + 1) q) x))) (K.mul x (ev K q x)))) = _
    lib_ring

/-- **Product rule for (x − b)·q.** -/
theorem ev_der_lmul (b x : R) (q : List R) :
    ev K (der K (lmul K b q)) x = K.add (ev K q x) (K.mul (K.add x (K.neg b)) (ev K (der K q) x)) := by
  cases q with
  | nil => show K.zero = K.add K.zero (K.mul _ K.zero); lib_ring
  | cons d q =>
    show ev K (derA K 1 (lgo K b q d)) x = K.add (K.add d (K.mul x (ev K q x))) (K.mul (K.add x (K.neg b)) (ev K (derA K 1 q) x))
    rw [ev_derA_lgo]
    show K.add (K.add (K.mul (K.add K.one K.zero) d) _) _ = _; lib_ring

theorem prodX_mem (c : R) : ∀ as : List R, c ∈ as → prodX K c as = K.zero :=
  LibResPoisson.prodX_zero K c

/-- **f'(c) = Π_(a ≠ c) (c − a)** at the root c of f = Π (x − a) (position given by pre ++ c :: post). -/
theorem der_split_at (c : R) (post : List R) : ∀ pre : List R,
    ev K (der K (prodLin K (pre ++ c :: post))) c = K.mul (prodX K c pre) (prodX K c post)
  | [] => by
    show ev K (der K (lmul K c (prodLin K post))) c = K.mul K.one (prodX K c post)
    rw [ev_der_lmul, ev_prodLin]; lib_ring
  | a :: pre => by
    show ev K (der K (lmul K a (prodLin K (pre ++ c :: post)))) c = K.mul (K.mul (K.add c (K.neg a)) (prodX K c pre)) (prodX K c post)
    rw [ev_der_lmul, ev_prodLin, prodX_mem K c _ (List.mem_append_right pre (List.Mem.head _)), der_split_at c post pre]
    lib_ring

end LibResDerProd

#print axioms LibResDerProd.ev_derA_lgo
#print axioms LibResDerProd.ev_der_lmul
#print axioms LibResDerProd.prodX_mem
#print axioms LibResDerProd.der_split_at
