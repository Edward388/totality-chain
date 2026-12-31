/-
  lang/SCBExtPDSym — SC_MAP step S4d on the exterior model (symmetry of the Poincaré pairing). With the graded
  commutativity of the exterior product (lang/SCBExtMul.bm_comm) and deg e_s + deg e_(σ s) = 2g (lang/SCBExtDeg):
      ⟨e_(σ s), e_s⟩ = (−1)^(deg s) ⟨e_s, e_(σ s)⟩                                               (pd_sym)
  since deg s · (2g − deg s) ≡ deg s (mod 2) (par_mul: a + b = 2g ⇒ (−1)^(a b) = (−1)^a, via (−1)^(a a) = (−1)^a). So
  the pairing H^i × H^(2g − i) → H^(2g) is (−1)^i-symmetric: symmetric on even degrees, alternating on odd degrees.
  The Nat identities are proved by structural recursion (no core arithmetic lemmas).
    mul_add_r, smul, par_sq_self, par_mul, pd_sym
  Lean 4 core plus lang/SCBExtDeg; proofs by hand, no axioms.
-/
import lang.SCBExtDeg

namespace SCBExtPDSym

open DetChain LibRing SCBExtMul SCBExtEnc SCBExtStar SCBExtPD SCBExtDeg

theorem mul_add_r (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c
  | 0 => rfl
  | c + 1 => by
    show a * (b + c) + a = a * b + (a * c + a)
    rw [mul_add_r a b c, nadd_assoc]

theorem smul (a : Nat) : ∀ b : Nat, (a + 1) * b = a * b + b
  | 0 => rfl
  | b + 1 => by
    show (a + 1) * b + (a + 1) = (a * b + a) + (b + 1)
    rw [smul a b]
    exact rearr (a * b) b a 1

section
variable {R : Type} (K : CRing R)

theorem par_sq_self : ∀ a : Nat, par K (a * a) = par K a
  | 0 => rfl
  | a + 1 => by
    have e : (a + 1) * (a + 1) = (a * a + a) + (a + 1) := by
      show (a + 1) * a + (a + 1) = (a * a + a) + (a + 1)
      rw [smul a a]
    rw [e, par_add K (a * a + a) (a + 1), par_add K (a * a) a, par_sq_self a, par_sq K a]
    lib_ring

/-- **a + b = 2g ⇒ (−1)^(a b) = (−1)^a.** -/
theorem par_mul (a b g : Nat) (h : a + b = g + g) : par K (a * b) = par K a := by
  have e : a * a + a * b = a * g + a * g := by
    rw [← mul_add_r a a b, h, mul_add_r a g g]
  have k : K.mul (par K a) (par K (a * b)) = K.one := by
    rw [← par_sq_self K a, ← par_add K (a * a) (a * b), e]
    exact par_two K (a * g)
  calc par K (a * b) = K.mul (K.mul (par K a) (par K a)) (par K (a * b)) := by
        rw [par_sq K a]
        lib_ring
    _ = K.mul (par K a) (K.mul (par K a) (par K (a * b))) := by lib_ring
    _ = par K a := by
        rw [k]
        lib_ring

/-- **⟨e_(σ s), e_s⟩ = (−1)^(deg s) ⟨e_s, e_(σ s)⟩.** -/
theorem pd_sym (g : Nat) (s : List Nat) (hs : Valid g s) :
    bmS K (sig s) s = K.mul (par K (D s)) (bmS K s (sig s)) := by
  rw [bm_comm K s (sig s), par_mul K (D s) (D (sig s)) g (deg_sig g s hs)]

end

end SCBExtPDSym

#print axioms SCBExtPDSym.mul_add_r
#print axioms SCBExtPDSym.smul
#print axioms SCBExtPDSym.par_sq_self
#print axioms SCBExtPDSym.par_mul
#print axioms SCBExtPDSym.pd_sym
