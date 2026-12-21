/-
  lib/PolyDer.lean — T46 shared library: the formal derivative of coefficient-list polynomials (LibPoly), the
  product rule at the level of evaluation, and the resultant test for square-freeness (agent1 Trager Tr18:
  squarefree norms; computed over Int by decide, transported by castZ).
    derA k p, der p        der (a_0 :: a_1 :: …) = [1·a_1, 2·a_2, …]
    ev_derA_succ           derA (k+1) p = derA k p + p (evaluated)
    ev_der_cons            (a + x p)' = p + x p'
    ev_der_add, ev_der_mulC, ev_der_mul    linearity and the product rule (evaluated)
    double_root            f = (x − a)² h ⇒ f(a) = 0 and f'(a) = 0
    len_der                |f| = m + 2 ⇒ |f'| = m + 1
    castZ_castN, map_der   castZ commutes with the derivative
    sqfree_res             castZ (Res_Z(f, f')) ≠ 0 ⇒ f has no double root (x − a)² h in K
    demo_sqfree            Res(x² − 2, 2x) = −8 (by decide)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SylvResZ

namespace LibPolyDer
open DetChain LibRing LibPoly LibSylvRes

variable {R : Type} (K : CRing R)

def derA : Nat → List R → List R
  | _, [] => []
  | k, a :: p => K.mul (castN K k) a :: derA (k + 1) p

def der : List R → List R
  | [] => []
  | _ :: p => derA K 1 p

theorem ev_derA_succ (x : R) : ∀ (p : List R) (k : Nat), ev K (derA K (k + 1) p) x = K.add (ev K (derA K k p) x) (ev K p x)
  | [], _ => by show K.zero = K.add K.zero K.zero; lib_ring
  | a :: p, k => by
    show K.add (K.mul (castN K (k + 1)) a) (K.mul x (ev K (derA K (k + 1 + 1) p) x))
      = K.add (K.add (K.mul (castN K k) a) (K.mul x (ev K (derA K (k + 1) p) x))) (K.add a (K.mul x (ev K p x)))
    rw [ev_derA_succ x p (k + 1)]
    show K.add (K.mul (K.add K.one (castN K k)) a) _ = _
    lib_ring

/-- **(a + x p)' = p + x p'.** -/
theorem ev_der_cons (x a : R) : ∀ p : List R, ev K (der K (a :: p)) x = K.add (ev K p x) (K.mul x (ev K (der K p) x))
  | [] => by show K.zero = K.add K.zero (K.mul x K.zero); lib_ring
  | b :: q => by
    show K.add (K.mul (castN K 1) b) (K.mul x (ev K (derA K (1 + 1) q) x))
      = K.add (K.add b (K.mul x (ev K q x))) (K.mul x (ev K (derA K 1 q) x))
    rw [ev_derA_succ K x q 1]
    show K.add (K.mul (K.add K.one K.zero) b) _ = _
    lib_ring

theorem ev_der_add (x : R) : ∀ p q : List R, ev K (der K (addP K p q)) x = K.add (ev K (der K p) x) (ev K (der K q) x)
  | [], q => by show ev K (der K q) x = K.add K.zero _; lib_ring
  | a :: p, [] => by show ev K (der K (a :: p)) x = K.add _ K.zero; lib_ring
  | a :: p, b :: q => by
    show ev K (der K (K.add a b :: addP K p q)) x = _
    rw [ev_der_cons, ev_der_cons, ev_der_cons, ev_addP, ev_der_add x p q]
    lib_ring

theorem ev_der_mulC (x c : R) : ∀ p : List R, ev K (der K (mulC K c p)) x = K.mul c (ev K (der K p) x)
  | [] => by show K.zero = K.mul c K.zero; lib_ring
  | a :: p => by
    show ev K (der K (K.mul c a :: mulC K c p)) x = _
    rw [ev_der_cons, ev_der_cons, ev_mulC, ev_der_mulC x c p]
    lib_ring

/-- **Product rule (evaluated).** -/
theorem ev_der_mul (x : R) : ∀ p q : List R,
    ev K (der K (mulP K p q)) x = K.add (K.mul (ev K (der K p) x) (ev K q x)) (K.mul (ev K p x) (ev K (der K q) x))
  | [], q => by show K.zero = K.add (K.mul K.zero (ev K q x)) (K.mul K.zero _); lib_ring
  | a :: p, q => by
    show ev K (der K (addP K (mulC K a q) (K.zero :: mulP K p q))) x = _
    rw [ev_der_add, ev_der_mulC, ev_der_cons, ev_der_cons, ev_mulP, ev_der_mul x p q]
    show _ = K.add _ (K.mul (K.add a (K.mul x (ev K p x))) _)
    lib_ring

/-- **A double root is a root of the derivative.** -/
theorem double_root (a : R) (h : List R) :
    ev K (mulP K (mulP K [K.neg a, K.one] [K.neg a, K.one]) h) a = K.zero ∧
    ev K (der K (mulP K (mulP K [K.neg a, K.one] [K.neg a, K.one]) h)) a = K.zero := by
  have e0 : ev K [K.neg a, K.one] a = K.zero := by
    show K.add (K.neg a) (K.mul a (K.add K.one (K.mul a K.zero))) = K.zero; lib_ring
  refine ⟨?_, ?_⟩
  · rw [ev_mulP, ev_mulP, e0]; lib_ring
  · rw [ev_der_mul, ev_der_mul, ev_mulP, e0]; lib_ring

theorem len_derA : ∀ (p : List R) (k : Nat), (derA K k p).length = p.length
  | [], _ => rfl
  | _ :: p, k => by show (derA K (k + 1) p).length + 1 = p.length + 1; rw [len_derA p (k + 1)]

theorem len_der (m : Nat) : ∀ f : List R, f.length = m + 2 → (der K f).length = m + 1
  | [], h => absurd h (Nat.noConfusion)
  | _ :: p, h => by
    show (derA K 1 p).length = m + 1
    rw [len_derA]; exact Nat.succ.inj h

theorem castZ_castN : ∀ k : Nat, castZ K (castN LibInt.intR k) = castN K k
  | 0 => rfl
  | k + 1 => by
    show castZ K (1 + castN LibInt.intR k) = K.add K.one (castN K k)
    rw [LibCastZ.castZ_add, castZ_castN k]
    show K.add (K.add K.one K.zero) _ = _; lib_ring

theorem map_derA : ∀ (p : List Int) (k : Nat), (derA LibInt.intR k p).map (castZ K) = derA K k (p.map (castZ K))
  | [], _ => rfl
  | a :: p, k => by
    show castZ K (castN LibInt.intR k * a) :: (derA LibInt.intR (k + 1) p).map (castZ K)
      = K.mul (castN K k) (castZ K a) :: derA K (k + 1) (p.map (castZ K))
    rw [LibCastZ.castZ_mul, castZ_castN, map_derA p (k + 1)]

theorem map_der : ∀ p : List Int, (der LibInt.intR p).map (castZ K) = der K (p.map (castZ K))
  | [] => rfl
  | _ :: p => map_derA K p 1

/-- **Resultant test for square-freeness**: if castZ (Res_Z(f, f')) ≠ 0 then f is not (x − a)² h over K. -/
theorem sqfree_res (m : Nat) (f : List Int) (hf : f.length = m + 2) (r : Int)
    (hr : LibDet.det LibInt.intR (m + (m + 1)) (sylv LibInt.intR m f (der LibInt.intR f)) = r) (hne : ¬ castZ K r = K.zero)
    (a : R) (h : List R) : ¬ f.map (castZ K) = mulP K (mulP K [K.neg a, K.one] [K.neg a, K.one]) h := fun e =>
  have hd := double_root K a h
  LibSylvResZ.int_res_no_root K (m + 1) m f (der LibInt.intR f) hf (len_der LibInt.intR m f hf)
    (Nat.lt_of_lt_of_le (Nat.succ_pos m) (Nat.le_add_left (m + 1) m)) r hr hne a
    (by rw [e]; exact hd.1) (by rw [map_der, e]; exact hd.2)

/-- **Example**: Res(x² − 2, 2x) = −8. -/
theorem demo_sqfree : LibDet.det LibInt.intR (1 + (1 + 1)) (sylv LibInt.intR 1 [-2, 0, 1] (der LibInt.intR [-2, 0, 1])) = -8 := by
  decide

end LibPolyDer

#print axioms LibPolyDer.ev_derA_succ
#print axioms LibPolyDer.ev_der_cons
#print axioms LibPolyDer.ev_der_add
#print axioms LibPolyDer.ev_der_mulC
#print axioms LibPolyDer.ev_der_mul
#print axioms LibPolyDer.double_root
#print axioms LibPolyDer.len_derA
#print axioms LibPolyDer.len_der
#print axioms LibPolyDer.castZ_castN
#print axioms LibPolyDer.map_derA
#print axioms LibPolyDer.map_der
#print axioms LibPolyDer.sqfree_res
#print axioms LibPolyDer.demo_sqfree
