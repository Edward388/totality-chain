/-
  lang/SymBC — T43, cycle 122 (functoriality, local): Sym^n commutes with unramified quadratic base change.

  At a prime inert in a quadratic extension, base change squares the Satake data; Sym^n takes (α, β) to (α^(n−i) β^i):
    sq_append, sq_map            squaring data lists
    sym_bc                       (Sym^n data of (α, β))² = Sym^n data of (α², β²)
    sym_bc_poly                  Q_n(t² − 2d, d²)_k = Σ_{i+j=2k} Q_n(t, d)_i (−1)^j Q_n(t, d)_j
  i.e. BC ∘ Sym^n = Sym^n ∘ BC on unramified eigen-systems, in terms of (t, d) = (a(p), p^(k−1)χ(p)) alone.

  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.BaseChangeGLn

namespace SymBC

open GLnLocal SymNLocal BaseChangeGLn

variable {R : Type} (K : DetChain.CRing R)

theorem sq_append : ∀ l1 l2 : List R, sq K (l1 ++ l2) = sq K l1 ++ sq K l2
  | [], _ => rfl
  | a :: l1, l2 => by
    show K.mul a a :: sq K (l1 ++ l2) = K.mul a a :: (sq K l1 ++ sq K l2)
    rw [sq_append l1 l2]

theorem sq_map (c : R) : ∀ l : List R, sq K (l.map (K.mul c)) = (sq K l).map (K.mul (K.mul c c))
  | [] => rfl
  | a :: l => by
    show K.mul (K.mul c a) (K.mul c a) :: sq K (l.map (K.mul c)) = K.mul (K.mul c c) (K.mul a a) :: (sq K l).map (K.mul (K.mul c c))
    rw [sq_map c l, show K.mul (K.mul c a) (K.mul c a) = K.mul (K.mul c c) (K.mul a a) by lib_ring]

theorem sym_bc (α β : R) : ∀ n, sq K (symL K α β n) = symL K (K.mul α α) (K.mul β β) n
  | 0 => by show [K.mul K.one K.one] = [K.one]; rw [K.one_mul]
  | 1 => rfl
  | n + 2 => by
    show sq K ([pw K α (n + 2), pw K β (n + 2)] ++ (symL K α β n).map (K.mul (K.mul α β)))
      = [pw K (K.mul α α) (n + 2), pw K (K.mul β β) (n + 2)] ++ (symL K (K.mul α α) (K.mul β β) n).map (K.mul (K.mul (K.mul α α) (K.mul β β)))
    rw [sq_append, sq_map, sym_bc α β n,
      show pw K (K.mul α α) (n + 2) = K.mul (pw K α (n + 2)) (pw K α (n + 2)) from Frobenius.pw_mul K α α (n + 2),
      show pw K (K.mul β β) (n + 2) = K.mul (pw K β (n + 2)) (pw K β (n + 2)) from Frobenius.pw_mul K β β (n + 2),
      show K.mul (K.mul α β) (K.mul α β) = K.mul (K.mul α α) (K.mul β β) by lib_ring]
    rfl

/-- **BC ∘ Sym^n = Sym^n ∘ BC**, as an identity of Satake polynomials in (t, d). -/
theorem sym_bc_poly (α β : R) (n k : Nat) :
    Q K (K.add (K.mul α α) (K.mul β β)) (K.mul (K.mul α α) (K.mul β β)) n k
      = conv K (Q K (K.add α β) (K.mul α β) n)
          (fun j => K.mul (pw K (K.neg K.one) j) (Q K (K.add α β) (K.mul α β) n j)) (2 * k) := by
  rw [← symn_poly, ← sym_bc, base_change_gln]
  rw [conv_ext_left K _ _ _ (fun i => symn_poly K α β n i) (2 * k)]
  exact conv_ext K _ _ _ (fun j => by rw [symn_poly]) _

end SymBC

#print axioms SymBC.sq_append
#print axioms SymBC.sq_map
#print axioms SymBC.sym_bc
#print axioms SymBC.sym_bc_poly
