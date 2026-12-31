/-
  lib/AmGmW.lean — T46 shared library (G1069): weighted AM–GM with natural weights.

    rp a p r          p copies of a in front of r          (own recursion)
    amgm_w            a, b ≥ 0 ⇒ (p+q)^{p+q} a^p b^q ≤ (p a + q b)^{p+q}
  (AmGmN.amgm_n for the list of p copies of a and q copies of b.) Ordered commutative ring (YMChain.ORing) with 1 ≠ 0.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.AmGmN

namespace LibAmGmW
open DetChain LibRing YMChain LibPascalLC LibChebPow LibNewtonK1 LibAmGmN

variable {R : Type} (K : CRing R)

def rp (a : R) : Nat → List R → List R
  | 0, r => r
  | p + 1, r => a :: rp a p r

theorem rp_len (a : R) (r : List R) : ∀ p, (rp a p r).length = p + r.length
  | 0 => by show r.length = 0 + r.length; rw [Nat.zero_add]
  | p + 1 => by show (rp a p r).length + 1 = p + 1 + r.length; rw [rp_len a r p, Nat.add_right_comm]

theorem rp_s1 (a : R) (r : List R) : ∀ p, s1 K (rp a p r) = K.add (K.mul (castN K p) a) (s1 K r)
  | 0 => by show s1 K r = K.add (K.mul K.zero a) (s1 K r); lib_ring
  | p + 1 => by show K.add a (s1 K (rp a p r)) = K.add (K.mul (K.add K.one (castN K p)) a) (s1 K r); rw [rp_s1 a r p]; lib_ring

theorem rp_prod (a : R) (r : List R) : ∀ p, prodL K (rp a p r) = K.mul (pw K a p) (prodL K r)
  | 0 => by show prodL K r = K.mul K.one (prodL K r); lib_ring
  | p + 1 => by show K.mul a (prodL K (rp a p r)) = K.mul (K.mul (pw K a p) a) (prodL K r); rw [rp_prod a r p]; lib_ring

theorem rp_mem (a : R) (r : List R) : ∀ p y, y ∈ rp a p r → y = a ∨ y ∈ r
  | 0, _, h => Or.inr h
  | _ + 1, _, List.Mem.head _ => Or.inl rfl
  | p + 1, y, List.Mem.tail _ h => rp_mem a r p y h

theorem castN_add2 (p q : Nat) : castN K (p + q) = K.add (castN K p) (castN K q) := LibRingZ.castN_add' K p q

variable (O : ORing K)

/-- **Weighted AM–GM**: (p+q)^{p+q} a^p b^q ≤ (p a + q b)^{p+q} for a, b ≥ 0. -/
theorem amgm_w (h10 : K.one ≠ K.zero) (a b : R) (ha : O.le K.zero a) (hb : O.le K.zero b) (p q : Nat) :
    O.le (K.mul (pw K (castN K (p + q)) (p + q)) (K.mul (pw K a p) (pw K b q)))
      (pw K (K.add (K.mul (castN K p) a) (K.mul (castN K q) b)) (p + q)) := by
  have h := amgm_n K O h10 (rp a p (rp b q [])) (fun y hy => by
    cases rp_mem a _ p y hy with
    | inl e => rw [e]; exact ha
    | inr h2 => cases rp_mem b [] q y h2 with
      | inl e => rw [e]; exact hb
      | inr h3 => exact nomatch h3)
  rw [rp_len, rp_len, rp_s1, rp_s1, rp_prod, rp_prod] at h
  have e : p + (q + ([] : List R).length) = p + q := rfl
  rw [e] at h
  exact congr_le K O (show K.mul (pw K (castN K (p + q)) (p + q)) (K.mul (pw K a p) (K.mul (pw K b q) (prodL K [])))
      = K.mul (pw K (castN K (p + q)) (p + q)) (K.mul (pw K a p) (pw K b q)) by
        show K.mul (pw K (castN K (p + q)) (p + q)) (K.mul (pw K a p) (K.mul (pw K b q) K.one)) = _; lib_ring)
    (show pw K (K.add (K.mul (castN K p) a) (K.add (K.mul (castN K q) b) (s1 K []))) (p + q)
      = pw K (K.add (K.mul (castN K p) a) (K.mul (castN K q) b)) (p + q) by
        show pw K (K.add (K.mul (castN K p) a) (K.add (K.mul (castN K q) b) K.zero)) (p + q) = _
        rw [show K.add (K.mul (castN K q) b) K.zero = K.mul (castN K q) b by lib_ring]) h

end LibAmGmW

#print axioms LibAmGmW.amgm_w

#print axioms LibAmGmW.rp_len
#print axioms LibAmGmW.rp_s1
#print axioms LibAmGmW.rp_prod
#print axioms LibAmGmW.rp_mem
#print axioms LibAmGmW.castN_add2
