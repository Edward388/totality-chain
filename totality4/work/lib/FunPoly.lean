/-
  lib/FunPoly.lean — T46 shared library, cycle 264: every function on a finite field is a polynomial.

  finite field data (LibFFSum: integral domain, 1 ≠ 0, els distinct and exhaustive, |els| = q = n + 2, Fermat):
    fun_poly       every f : R → R has a coefficient list P with |P| ≤ q and P(x) = f(x) for all x
    poly_unique    |p|, |p'| ≤ q and equal values at all x ⇒ polynomial values with equal coefficients (allZ)
  (inverse is x ↦ x^n; Interp.interp applied to the list of (x, f x).)
  Lean 4 core only, no axioms.
-/
import lib.Interp

namespace LibFunPoly
open DetChain LibRing LibPoly LibInterp

variable {R : Type} [DecidableEq R] (K : CRing R)

theorem nodes_graph (f : R → R) : ∀ l : List R, nodes (l.map (fun x => (x, f x))) = l
  | [] => rfl
  | x :: l => by show x :: nodes (l.map (fun x => (x, f x))) = x :: l; rw [nodes_graph f l]

theorem mem_graph (f : R → R) {x : R} : ∀ {l : List R}, x ∈ l → (x, f x) ∈ l.map (fun x => (x, f x))
  | _, h => LibFFInst.mem_map_of (fun x => (x, f x)) h

variable (hK : NoZD K) (h10 : K.one ≠ K.zero) (els : List R) (hd : Dist els) (hall : ∀ x, x ∈ els) (n : Nat)
  (hlen : els.length = n + 2) (hfer : ∀ x, x ≠ K.zero → pw K x (n + 1) = K.one)

include hK h10 hd hall hlen hfer in
/-- **Every function is a polynomial of degree < q.** -/
theorem fun_poly (f : R → R) : ∃ P : List R, P.length ≤ n + 2 ∧ ∀ x, ev K P x = f x := by
  let ps := els.map (fun x => (x, f x))
  have hinv : ∀ x, x ≠ K.zero → K.mul (pw K x n) x = K.one := fun x hx => hfer x hx
  refine ⟨interp K (fun x => pw K x n) ps, ?_, fun x => ?_⟩
  · have := len_interp K (fun x => pw K x n) ps
    rw [LibEulerFF.len_map, hlen] at this; exact this
  · exact interp_ok K (fun x => pw K x n) hK h10 hinv ps (by rw [nodes_graph]; exact hd) x (f x) (mem_graph f (hall x))

include hK hd hlen in
/-- **Equal values ⇒ equal polynomials (as values).** |p|, |p'| ≤ q. -/
theorem poly_unique (p p' : List R) (hp : p.length ≤ n + 2) (hp' : p'.length ≤ n + 2) (hv : ∀ x, ev K p x = ev K p' x) :
    AllZ K (addP K p (mulC K (K.neg K.one) p')) := by
  apply allZ_of_roots K hK els _ hd
  · rw [hlen]; exact len_addP_le K _ _ _ hp (by rw [len_mulC]; exact hp')
  · intro x _; rw [ev_addP, ev_mulC, hv x]; lib_ring

end LibFunPoly

#print axioms LibFunPoly.nodes_graph
#print axioms LibFunPoly.fun_poly
#print axioms LibFunPoly.poly_unique

#print axioms LibFunPoly.mem_graph
