/-
  lib/EulerEsym.lean — T46 shared library: Σ_i x_i e_k(l without x_i) = (k+1) e_{k+1}(l)  (Euler / homogeneity identity).

    Rw Φ l        Σ_i x_i Φ(l without x_i)     (list recursion)
    Rw_add, Rw_smul, Rw_congr
    euler_esym    Σ_i x_i e_k(l∖x_i) = (k+1)·e_{k+1}(l)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DerivEsym

namespace LibEulerEsym
open DetChain LibRing LibNewton LibEsymRev LibDerivEsym

variable {R : Type} (K : CRing R)

def Rw : (List R → R) → List R → R
  | _, [] => K.zero
  | Φ, c :: l => K.add (K.mul c (Φ l)) (Rw (fun o => Φ (c :: o)) l)

theorem Rw_congr : ∀ (l : List R) (Φ Ψ : List R → R), (∀ o, Φ o = Ψ o) → Rw K Φ l = Rw K Ψ l
  | [], _, _, _ => rfl
  | c :: l, Φ, Ψ, h => by
    show K.add (K.mul c (Φ l)) (Rw K (fun o => Φ (c :: o)) l) = K.add (K.mul c (Ψ l)) (Rw K (fun o => Ψ (c :: o)) l)
    rw [h l, Rw_congr l _ _ (fun o => h (c :: o))]

theorem Rw_add : ∀ (l : List R) (Φ Ψ : List R → R), Rw K (fun o => K.add (Φ o) (Ψ o)) l = K.add (Rw K Φ l) (Rw K Ψ l)
  | [], _, _ => by show K.zero = K.add K.zero K.zero; lib_ring
  | c :: l, Φ, Ψ => by
    show K.add (K.mul c (K.add (Φ l) (Ψ l))) (Rw K (fun o => K.add (Φ (c :: o)) (Ψ (c :: o))) l)
      = K.add (K.add (K.mul c (Φ l)) (Rw K (fun o => Φ (c :: o)) l)) (K.add (K.mul c (Ψ l)) (Rw K (fun o => Ψ (c :: o)) l))
    rw [Rw_add l (fun o => Φ (c :: o)) (fun o => Ψ (c :: o))]; lib_ring

theorem Rw_smul (a : R) : ∀ (l : List R) (Φ : List R → R), Rw K (fun o => K.mul a (Φ o)) l = K.mul a (Rw K Φ l)
  | [], _ => by show K.zero = K.mul a K.zero; lib_ring
  | c :: l, Φ => by
    show K.add (K.mul c (K.mul a (Φ l))) (Rw K (fun o => K.mul a (Φ (c :: o))) l) = K.mul a (K.add (K.mul c (Φ l)) (Rw K (fun o => Φ (c :: o)) l))
    rw [Rw_smul a l (fun o => Φ (c :: o))]; lib_ring

/-- **Σ_i x_i e_k(l∖x_i) = (k+1) e_{k+1}(l).** -/
theorem euler_esym : ∀ (l : List R) (k : Nat), Rw K (fun o => esym K o k) l = K.mul (castN K (k + 1)) (esym K l (k + 1))
  | [], k => by show K.zero = K.mul _ K.zero; lib_ring
  | c :: l, 0 => by
    show K.add (K.mul c (esym K l 0)) (Rw K (fun o => esym K (c :: o) 0) l) = K.mul (castN K 1) (esym K (c :: l) 1)
    rw [Rw_congr K l _ (fun o => esym K o 0) (fun o => (esym_zero K (c :: o)).trans (esym_zero K o).symm), euler_esym l 0]
    show _ = K.mul (castN K 1) (K.add (esym K l 1) (K.mul c (esym K l 0)))
    rw [esym_zero]; simp only [Nat.zero_add, castN]; lib_ring
  | c :: l, k + 1 => by
    show K.add (K.mul c (esym K l (k + 1))) (Rw K (fun o => esym K (c :: o) (k + 1)) l) = K.mul (castN K (k + 2)) (esym K (c :: l) (k + 2))
    rw [Rw_congr K l _ (fun o => K.add (esym K o (k + 1)) (K.mul c (esym K o k))) (fun o => esym_cons' K c o k), Rw_add, Rw_smul,
      euler_esym l (k + 1), euler_esym l k]
    show _ = K.mul (castN K (k + 2)) (K.add (esym K l (k + 2)) (K.mul c (esym K l (k + 1))))
    simp only [Nat.add_assoc, Nat.reduceAdd, castN]
    lib_ring

end LibEulerEsym

#print axioms LibEulerEsym.euler_esym

#print axioms LibEulerEsym.Rw_congr
#print axioms LibEulerEsym.Rw_add
#print axioms LibEulerEsym.Rw_smul
