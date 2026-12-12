/-
  ns/ForceUniform.lean — T37 cycle 969 (goal G637): the Galerkin force bound with a constant independent of the
  truncation, over an ordered field. For integer modes kz : I → ℤ³, nonzero (every index) and pairwise distinct on the mode list
  l (any finite truncation), the triad indicator δ = [kz_p + kz_q + kz_r = 0] (TriadSparse.delta), any ring vectors
  k, u, v and weights μ_p = |kz_p|_∞², ν_p = |kz_p|_∞^{−2}:
    force_uniform   Σ_r |N_r(u,v)|² ≤ ι² · H_μ(u) · (135 · Z(v)),
  H_μ(u) = Σ_p |kz_p|_∞⁴ |u_p|², Z(v) = Σ_q |k_q|² |v_q|² — the discrete ‖(u·∇)v‖² ≲ ‖u‖²_{H²}‖∇v‖² with a constant
  (135) that does not depend on the number of modes. ForceSob.total_sob + TriadSparse (spA, spB) +
  LatticeBound.lattice_bound (Σ_p ν_p² = Σ_p |kz_p|_∞^{−4} ≤ 135).

  Lean 4 core plus ns/ForceSob, ns/TriadSparse, ns/LatticeBound.
-/
import ns.ForceSob
import ns.TriadSparse
import ns.LatticeBound

namespace ForceUniform
open DetChain NSChain DyadicSmallGlobal LibRing DyadicLarge FourierGalerkin GalerkinForce ForceBound ForceSob
  AbelCount LatticeStep LatticeSum ModeCount CubeCount LatticeBound GoodModesQ

section Gen
variable {R : Type} (K : CRing R) (O : OrdR K) {I : Type}
variable (inv : R → R) (mul_inv : ∀ y, y ≠ K.zero → K.mul y (inv y) = K.one) (h10 : K.one ≠ K.zero)

theorem lsum_norms (g : Nat → R) (kz : I → Mode) :
    ∀ (l : List I), lsum K (fun p => g (nrm (kz p))) l = lsumN K g (norms (l.map kz))
  | [] => rfl
  | p :: l => by
    show K.add (g (nrm (kz p))) (lsum K (fun p => g (nrm (kz p))) l) = K.add (g (nrm (kz p))) (lsumN K g (norms (l.map kz)))
    rw [lsum_norms g kz l]

theorem mem_map_inv (kz : I → Mode) (y : Mode) : ∀ (l : List I), y ∈ l.map kz → ∃ p, p ∈ l ∧ kz p = y
  | [], h => nomatch h
  | p :: l, h => by
    cases h with
    | head => exact ⟨p, List.Mem.head _, rfl⟩
    | tail _ h' =>
      have ⟨q, hq, e⟩ := mem_map_inv kz y l h'
      exact ⟨q, List.Mem.tail _ hq, e⟩

theorem pw_map (kz : I → Mode) : ∀ (l : List I), List.Pairwise (fun a b => kz a ≠ kz b) l →
    List.Pairwise (fun a b => a ≠ b) (l.map kz)
  | [], _ => List.Pairwise.nil
  | p :: l, hp => by
    cases hp with
    | cons hx hl =>
      exact List.Pairwise.cons (fun y hy => by
        have ⟨q, hq, e⟩ := mem_map_inv kz y l hy
        rw [← e]; exact hx q hq) (pw_map kz l hl)

theorem delta01 (kz : I → Mode) (p q r : I) :
    TriadSparse.delta K kz p q r = K.zero ∨ TriadSparse.delta K kz p q r = K.one := by
  show cond _ K.one K.zero = K.zero ∨ cond _ K.one K.zero = K.one
  generalize decide (TriadSparse.tadd (TriadSparse.tadd (kz p) (kz q)) (kz r) = TriadSparse.zero3) = b
  cases b with
  | false => exact Or.inl rfl
  | true => exact Or.inr rfl

include O mul_inv h10 in
theorem inv_cast (n : Nat) (hn : 1 ≤ n) : K.mul (castN K n) (inv (castN K n)) = K.one := by
  cases n with
  | zero => exact absurd hn (Nat.not_succ_le_zero 0)
  | succ n' => exact mul_inv _ (cast_succ_ne K O h10 n')

def mu (kz : I → Mode) (p : I) : R := K.mul (castN K (nrm (kz p))) (castN K (nrm (kz p)))
def nu (kz : I → Mode) (p : I) : R := K.mul (inv (castN K (nrm (kz p)))) (inv (castN K (nrm (kz p))))

include mul_inv h10 in
theorem force_uniform (l : List I) (kz : I → Mode) (hd : List.Pairwise (fun a b => kz a ≠ kz b) l)
    (h1 : ∀ p, 1 ≤ nrm (kz p)) (M : Nat) (hM : ∀ p, p ∈ l → nrm (kz p) ≤ M + 1)
    (ι : R) (k u v : I → V3 R) :
    Le K O.toCone (lsum K (fun r => dot3 K (Nl K l (TriadSparse.delta K kz) ι k u v r) (Nl K l (TriadSparse.delta K kz) ι k u v r)) l)
      (K.mul (K.mul ι ι) (K.mul (lsum K (fun p => K.mul (K.mul (mu K kz p) (mu K kz p)) (dot3 K (u p) (u p))) l)
        (K.mul (castN K 135) (lsum K (fun q => K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q))) l)))) := by
  have hμν : ∀ p, K.mul (mu K kz p) (nu K inv kz p) = K.one := by
    intro p
    have hc := inv_cast K O inv mul_inv h10 (nrm (kz p)) (h1 p)
    show K.mul (K.mul (castN K (nrm (kz p))) (castN K (nrm (kz p))))
      (K.mul (inv (castN K (nrm (kz p)))) (inv (castN K (nrm (kz p))))) = K.one
    generalize castN K (nrm (kz p)) = c at hc
    calc K.mul (K.mul c c) (K.mul (inv c) (inv c)) = K.mul (K.mul c (inv c)) (K.mul c (inv c)) := by lib_ring
      _ = K.one := by rw [hc]; lib_ring
  have T := total_sob K O.toCone l (TriadSparse.delta K kz) ι k u v (mu K kz) (nu K inv kz) (delta01 K kz) hμν
    (fun p r => TriadSparse.spA K O.toCone kz l hd p r) (fun p q => TriadSparse.spB K O.toCone kz l hd p q)
  have eS : lsum K (fun p => K.mul (nu K inv kz p) (nu K inv kz p)) l = lsumN K (f4 K inv) (norms (l.map kz)) :=
    lsum_norms K (f4 K inv) kz l
  have hS := lattice_bound K O inv mul_inv h10 (l.map kz) (pw_map kz l hd)
    (fun k hk => by have ⟨q, _, e⟩ := mem_map_inv kz k l hk; rw [← e]; exact h1 q) M
    (fun k hk => by have ⟨q, hq, e⟩ := mem_map_inv kz k l hk; rw [← e]; exact hM q hq)
  rw [← eS] at hS
  generalize lsum K (fun p => K.mul (nu K inv kz p) (nu K inv kz p)) l = S at T hS
  have Zn : O.nn (lsum K (fun q => K.mul (dot3 K (k q) (k q)) (dot3 K (v q) (v q))) l) :=
    lsum_nn K O.toCone _ (fun q => O.nn_mul _ _ (dot3_nn K O.toCone _) (dot3_nn K O.toCone _)) l
  have Hn : O.nn (lsum K (fun p => K.mul (K.mul (mu K kz p) (mu K kz p)) (dot3 K (u p) (u p))) l) :=
    lsum_nn K O.toCone _ (fun p => O.nn_mul _ _ (O.nn_sq _) (dot3_nn K O.toCone _)) l
  have s1 := le_mul_right' K O.toCone hS Zn
  have s2 := le_mul_nn K O.toCone _ _ _ Hn s1
  have s3 := le_mul_nn K O.toCone _ _ _ (O.nn_sq ι) s2
  exact le_trans' K O.toCone _ _ _ T s3

end Gen

end ForceUniform

#print axioms ForceUniform.lsum_norms
#print axioms ForceUniform.pw_map
#print axioms ForceUniform.force_uniform
