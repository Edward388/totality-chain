/-
  lang/IdemAtom2 — T49 (Kummer step, abstract): **an idempotent whose whole φ-orbit dominates a nonzero element is 1**,
  when φ has period n (φ^n = id) and the only φ-fixed idempotents are 0 and 1.
    prodI, prodQ          Π_{i<k} φ^i(g), Π_{i<k} φ^(i+1)(g)
    phi_prod, prod_succ   φ(Π_{i<k} φ^i g) = Π_{i<k} φ^(i+1) g;  Π_{i<k+1} φ^i g = g·Π_{i<k} φ^(i+1) g
    prod_idem, u_prod     products of idempotents are idempotent; u·φ^i g = u (i < N) ⇒ u·Π_{i<k} φ^i g = u (k ≤ N)
    g_one                 u ≠ 0, u·φ^i g = u for all i < n ⇒ g = 1
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.IdemAtom1

namespace IdemAtom2

open FTAChain DetChain FiniteRecChain IdemAtom1

variable {S : Type} (E : CRing S) (phi : S → S)

def prodI (g : S) : Nat → S
  | 0 => E.one
  | k + 1 => E.mul (prodI g k) (it phi k g)

def prodQ (g : S) : Nat → S
  | 0 => E.one
  | k + 1 => E.mul (prodQ g k) (it phi (k + 1) g)

theorem phi_prod (H : Endo E phi) (g : S) : ∀ k, phi (prodI E phi g k) = prodQ E phi g k
  | 0 => H.hone
  | k + 1 => by
    show phi (E.mul (prodI E phi g k) (it phi k g)) = E.mul (prodQ E phi g k) (it phi (k + 1) g)
    rw [H.hmul, phi_prod H g k]
    rfl

theorem prod_succ (g : S) : ∀ k, prodI E phi g (k + 1) = E.mul g (prodQ E phi g k)
  | 0 => by
    show E.mul E.one g = E.mul g E.one
    rw [E.mul_comm]
  | k + 1 => by
    show E.mul (prodI E phi g (k + 1)) (it phi (k + 1) g) = E.mul g (E.mul (prodQ E phi g k) (it phi (k + 1) g))
    rw [prod_succ g k, E.mul_assoc]

theorem prod_idem (H : Endo E phi) (g : S) (hg : E.mul g g = g) : ∀ k, E.mul (prodI E phi g k) (prodI E phi g k) = prodI E phi g k
  | 0 => E.one_mul E.one
  | k + 1 => by
    show E.mul (E.mul (prodI E phi g k) (it phi k g)) (E.mul (prodI E phi g k) (it phi k g)) = E.mul (prodI E phi g k) (it phi k g)
    calc E.mul (E.mul (prodI E phi g k) (it phi k g)) (E.mul (prodI E phi g k) (it phi k g))
        = E.mul (E.mul (prodI E phi g k) (prodI E phi g k)) (E.mul (it phi k g) (it phi k g)) := by lib_ring
      _ = E.mul (prodI E phi g k) (it phi k g) := by rw [prod_idem H g hg k, it_idem E phi H g hg k]

theorem u_prod (g u : S) (N : Nat) (hu : ∀ i, i < N → E.mul u (it phi i g) = u) : ∀ k, k ≤ N → E.mul u (prodI E phi g k) = u
  | 0, _ => by
    show E.mul u E.one = u
    rw [E.mul_comm, E.one_mul]
  | k + 1, h => by
    show E.mul u (E.mul (prodI E phi g k) (it phi k g)) = u
    rw [← E.mul_assoc, u_prod g u N hu k (Nat.le_of_succ_le h), hu k h]

/-- **g = 1.** -/
theorem g_one (H : Endo E phi) (j' : Nat) (hper : ∀ a, it phi (j' + 1 + 1) a = a)
    (hfixid : ∀ f, phi f = f → E.mul f f = f → f = E.zero ∨ f = E.one)
    (g : S) (hg : E.mul g g = g) (u : S) (hu0 : u ≠ E.zero)
    (hu : ∀ i, i < j' + 1 + 1 → E.mul u (it phi i g) = u) : g = E.one := by
  have hfix : phi (prodI E phi g (j' + 1 + 1)) = prodI E phi g (j' + 1 + 1) := by
    rw [phi_prod E phi H]
    show E.mul (prodQ E phi g (j' + 1)) (it phi (j' + 1 + 1) g) = prodI E phi g (j' + 1 + 1)
    rw [hper, E.mul_comm, ← prod_succ]
  rcases hfixid _ hfix (prod_idem E phi H g hg (j' + 1 + 1)) with h0 | h1
  · exact absurd (calc u = E.mul u (prodI E phi g (j' + 1 + 1)) := (u_prod E phi g u _ hu _ (Nat.le_refl _)).symm
        _ = E.mul u E.zero := by rw [h0]
        _ = E.zero := DetChain.mul_zero E u) hu0
  · calc g = E.mul g E.one := by rw [E.mul_comm, E.one_mul]
      _ = E.mul g (E.mul g (prodQ E phi g (j' + 1))) := by rw [← prod_succ, h1]
      _ = E.mul (E.mul g g) (prodQ E phi g (j' + 1)) := by lib_ring
      _ = E.mul g (prodQ E phi g (j' + 1)) := by rw [hg]
      _ = E.one := by rw [← prod_succ, h1]

end IdemAtom2

#print axioms IdemAtom2.prodI
#print axioms IdemAtom2.prodQ
#print axioms IdemAtom2.phi_prod
#print axioms IdemAtom2.prod_succ
#print axioms IdemAtom2.prod_idem
#print axioms IdemAtom2.u_prod
#print axioms IdemAtom2.g_one
