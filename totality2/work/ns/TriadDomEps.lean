/-
  ns/TriadDomEps.lean — T37 cycle 293 (goal G36): TriadDom without the non-vanishing hypotheses, by an ε-shift.

  Lean 4 core plus ns/TriadDom (triad_dom), ns/SignedSum (prod_ne), lib/OField. For every ε ≥ 0, ε ≠ 0 the shifted
  magnitudes A + ε, B + ε, C + ε are non-zero (a + ε = 0 with a, ε ≥ 0 forces ε = 0) and dominate the old ones, so
      t(p,q)² ≤ (A_p B_q C_{σ(p,q)})²   ⇒   T² ≤ (Σ_p (A_p + ε) Σ_q (B_q + ε)(C_{σ(p,q)} + ε))²
  with no condition on zero magnitudes (Fourier modes may vanish). Letting ε → 0 is not available constructively;
  the bound holds for every ε.
    shift_ne, sq_mono, mul_mono, triad_dom_eps
-/
import ns.TriadDom

namespace TriadDomEps
open DetChain NSChain LibRing LibCS LibGron LibOF SignedSum TriadDom

variable {R : Type} (K : CRing R) {I : Type}

theorem shift_ne (P : Pos K) (F : OF K P) (a e : R) (ha : P.nn a) (he : P.nn e) (he0 : e ≠ K.zero) :
    K.add a e ≠ K.zero := by
  intro h
  apply he0
  apply F.antisymm _ he
  rw [show K.neg e = a by
    calc K.neg e = K.add (K.neg e) (K.add a e) := by rw [h]; lib_ring
      _ = a := by lib_ring]
  exact ha

theorem sq_mono (P : Pos K) (x y : R) (hx : P.nn x) (h : le K P x y) : le K P (K.mul x x) (K.mul y y) := by
  unfold le at *
  rw [show sub K (K.mul y y) (K.mul x x) = K.add (K.mul (sub K y x) (sub K y x)) (K.add (K.mul x (sub K y x)) (K.mul x (sub K y x))) by lib_ring]
  exact P.nn_add _ _ (P.nn_sq _) (P.nn_add _ _ (P.nn_mul _ _ hx h) (P.nn_mul _ _ hx h))

theorem mul_mono (P : Pos K) (a b a' b' : R) (ha : P.nn a) (hb' : P.nn b') (h1 : le K P a a') (h2 : le K P b b') :
    le K P (K.mul a b) (K.mul a' b') := by
  unfold le at *
  rw [show sub K (K.mul a' b') (K.mul a b) = K.add (K.mul (sub K a' a) b') (K.mul a (sub K b' b)) by lib_ring]
  exact P.nn_add _ _ (P.nn_mul _ _ h1 hb') (P.nn_mul _ _ ha h2)

theorem le_shift (P : Pos K) (a e : R) (he : P.nn e) : le K P a (K.add a e) := by
  unfold le; rw [show sub K (K.add a e) a = e by lib_ring]; exact he

/-- **Domination for every ε-shift, no non-vanishing hypotheses.** -/
theorem triad_dom_eps (P : Pos K) (F : OF K P) (A B C : I → R) (σf : I → I → I) (t : I → I → R) (l : List I) (T e : R)
    (hT : T = lsum K (fun p => lsum K (t p) l) l)
    (hA : ∀ p, P.nn (A p)) (hB : ∀ q, P.nn (B q)) (hC : ∀ r, P.nn (C r)) (he : P.nn e) (he0 : e ≠ K.zero)
    (ht : ∀ p q, le K P (K.mul (t p q) (t p q))
      (K.mul (K.mul (A p) (K.mul (B q) (C (σf p q)))) (K.mul (A p) (K.mul (B q) (C (σf p q)))))) :
    le K P (K.mul T T)
      (K.mul (lsum K (fun p => K.mul (K.add (A p) e) (lsum K (fun q => K.mul (K.add (B q) e) (K.add (C (σf p q)) e)) l)) l)
             (lsum K (fun p => K.mul (K.add (A p) e) (lsum K (fun q => K.mul (K.add (B q) e) (K.add (C (σf p q)) e)) l)) l)) := by
  apply triad_dom K P F (fun p => K.add (A p) e) (fun q => K.add (B q) e) (fun r => K.add (C r) e) σf t l T hT
    (fun p => P.nn_add _ _ (hA p) he) (fun q => P.nn_add _ _ (hB q) he) (fun r => P.nn_add _ _ (hC r) he)
    (fun p => shift_ne K P F _ _ (hA p) he he0)
    (fun p q => prod_ne K P F _ _ (shift_ne K P F _ _ (hB q) he he0) (shift_ne K P F _ _ (hC _) he he0))
  intro p q
  apply le_trans K P (ht p q)
  apply sq_mono K P _ _ (P.nn_mul _ _ (hA p) (P.nn_mul _ _ (hB q) (hC _)))
  apply mul_mono K P _ _ _ _ (hA p) (P.nn_mul _ _ (P.nn_add _ _ (hB q) he) (P.nn_add _ _ (hC _) he)) (le_shift K P _ _ he)
  exact mul_mono K P _ _ _ _ (hB q) (P.nn_add _ _ (hC _) he) (le_shift K P _ _ he) (le_shift K P _ _ he)

end TriadDomEps

#print axioms TriadDomEps.shift_ne
#print axioms TriadDomEps.sq_mono
#print axioms TriadDomEps.mul_mono
#print axioms TriadDomEps.triad_dom_eps
