/-
  lib/TlatClassical3.lean — T46 shared library: the operators B_d, W_N and T_n of the lattice library read on the
  classical function F(z) = f(z, 1) (lib/TlatClassical), for f of weight k (s^k f(s ω) = f(ω), s ≠ 0) over a
  commutative ring with an inverse function inv (x ≠ 0 ⇒ x inv x = 1).
    f_scl_inv          f(s ω) = (inv s)^k f(ω)                                  (s ≠ 0)
    fz_bd              (B_d f)(z, 1) = F(d z)
    fz_fricke          f(W_N (z, 1)) = (inv (N z))^k F(−inv (N z))              (N z ≠ 0)
    fz_ut              f([[A, B], [0, D]] (z, 1)) = (inv D)^k F((A z + B) inv D)  (D ≠ 0)
    fz_tlat            (T_n f)(z, 1) = Σ_{AD = n, 0 ≤ B < D} (inv D)^k F((A z + B) inv D)
                       when every positive integer is nonzero in V
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatClassical2
import lib.TlatFricke

namespace LibTlatClassical3
open DetChain LibRing LibHamSplit LibSL2Z LibHeckeLattice LibHeckePPs LibMobiusTr LibCastZ LibAutoFactor LibTlatClassical
  LibHeckeSum LibHeckeAct LibLegSum LibSum LibSemi LibHeckeBox LibTlatBd LibTlatFricke

section
variable {V : Type} (K : CRing V) (inv : V → V) (hinv : ∀ x, x ≠ K.zero → K.mul x (inv x) = K.one)

theorem castZ_one'' : castZ K (1 : Int) = K.one := by show K.add K.one K.zero = K.one; lib_ring

include hinv in
/-- f(s ω) = (inv s)^k f(ω) for f of weight k and s ≠ 0. -/
theorem f_scl_inv (k : Nat) (f : V × V → V) (hhom : ∀ s ω, s ≠ K.zero → K.mul (pw K s k) (f (scl K s ω)) = f ω)
    (s : V) (ω : V × V) (hs : s ≠ K.zero) : f (scl K s ω) = K.mul (pw K (inv s) k) (f ω) := by
  have h1 : K.mul (inv s) s = K.one := by
    rw [show K.mul (inv s) s = K.mul s (inv s) by lib_ring]; exact hinv s hs
  calc f (scl K s ω) = K.mul (pw K K.one k) (f (scl K s ω)) := by rw [pw_one']; lib_ring
    _ = K.mul (pw K (K.mul (inv s) s) k) (f (scl K s ω)) := by rw [h1]
    _ = K.mul (pw K (inv s) k) (K.mul (pw K s k) (f (scl K s ω))) := by rw [pw_mul']; lib_ring
    _ = _ := by rw [hhom s ω hs]

/-- **B_d classically**: (B_d f)(z, 1) = F(d z). -/
theorem fz_bd (d : Nat) (f : V × V → V) (z : V) : Fz K (Bd K d f) z = Fz K f (K.mul (castZ K (d : Int)) z) := by
  show f (K.add (K.mul (castZ K (d : Int)) z) (K.mul (castZ K (0 : Int)) K.one),
      K.add (K.mul (castZ K Z.zero) z) (K.mul (castZ K (1 : Int)) K.one)) = f (K.mul (castZ K (d : Int)) z, K.one)
  rw [castZ_one'', show castZ K Z.zero = K.zero from rfl, castZ_zero']
  rw [show K.add (K.mul (castZ K (d : Int)) z) (K.mul K.zero K.one) = K.mul (castZ K (d : Int)) z by lib_ring,
    show K.add (K.mul K.zero z) (K.mul K.one K.one) = K.one by lib_ring]

include hinv in
/-- **W_N classically**: f(W_N (z, 1)) = (inv (N z))^k F(−inv (N z)). -/
theorem fz_fricke (k : Nat) (N : Int) (f : V × V → V)
    (hhom : ∀ s ω, s ≠ K.zero → K.mul (pw K s k) (f (scl K s ω)) = f ω) (z : V)
    (hs : K.mul (castZ K N) z ≠ K.zero) :
    Fz K (fun w => f (actC K (W N) w)) z
      = K.mul (pw K (inv (K.mul (castZ K N) z)) k) (Fz K f (K.neg (inv (K.mul (castZ K N) z)))) := by
  have h := hinv _ hs
  have e : actC K (W N) (z, K.one) = scl K (K.mul (castZ K N) z) (K.neg (inv (K.mul (castZ K N) z)), K.one) := by
    have cn : castZ K (Z.neg Z.one) = K.neg K.one := by
      show castZ K (-(1 : Int)) = _; rw [castZ_neg, castZ_one'']
    refine Prod.ext ?_ ?_
    · show K.add (K.mul (castZ K Z.zero) z) (K.mul (castZ K (Z.neg Z.one)) K.one)
        = K.mul (K.mul (castZ K N) z) (K.neg (inv (K.mul (castZ K N) z)))
      rw [cn, show castZ K Z.zero = K.zero from rfl,
        show K.mul (K.mul (castZ K N) z) (K.neg (inv (K.mul (castZ K N) z)))
          = K.neg (K.mul (K.mul (castZ K N) z) (inv (K.mul (castZ K N) z))) by lib_ring, h]
      lib_ring
    · show K.add (K.mul (castZ K N) z) (K.mul (castZ K Z.zero) K.one) = K.mul (K.mul (castZ K N) z) K.one
      rw [show castZ K Z.zero = K.zero from rfl]; lib_ring
  show f (actC K (W N) (z, K.one)) = _
  rw [e, f_scl_inv K inv hinv k f hhom _ _ hs]; rfl

include hinv in
/-- One upper triangular term: f([[A, B], [0, D]] (z, 1)) = (inv D)^k F((A z + B) inv D). -/
theorem fz_ut (k : Nat) (f : V × V → V) (hhom : ∀ s ω, s ≠ K.zero → K.mul (pw K s k) (f (scl K s ω)) = f ω)
    (x : Tri) (z : V) (hD : castZ K (x.2.2 : Int) ≠ K.zero) :
    f (actC K (Ut x) (z, K.one)) = K.mul (pw K (inv (castZ K (x.2.2 : Int))) k)
      (Fz K f (K.mul (K.add (K.mul (castZ K (x.1 : Int)) z) (castZ K (x.2.1 : Int))) (inv (castZ K (x.2.2 : Int))))) := by
  have h := hinv _ hD
  have e : actC K (Ut x) (z, K.one) = scl K (castZ K (x.2.2 : Int))
      (K.mul (K.add (K.mul (castZ K (x.1 : Int)) z) (castZ K (x.2.1 : Int))) (inv (castZ K (x.2.2 : Int))), K.one) := by
    refine Prod.ext ?_ ?_
    · show K.add (K.mul (castZ K (x.1 : Int)) z) (K.mul (castZ K (x.2.1 : Int)) K.one)
        = K.mul (castZ K (x.2.2 : Int)) (K.mul (K.add (K.mul (castZ K (x.1 : Int)) z) (castZ K (x.2.1 : Int)))
            (inv (castZ K (x.2.2 : Int))))
      rw [show K.mul (castZ K (x.2.2 : Int)) (K.mul (K.add (K.mul (castZ K (x.1 : Int)) z) (castZ K (x.2.1 : Int)))
            (inv (castZ K (x.2.2 : Int))))
          = K.mul (K.add (K.mul (castZ K (x.1 : Int)) z) (castZ K (x.2.1 : Int)))
            (K.mul (castZ K (x.2.2 : Int)) (inv (castZ K (x.2.2 : Int)))) by lib_ring, h]
      lib_ring
    · show K.add (K.mul (castZ K Z.zero) z) (K.mul (castZ K (x.2.2 : Int)) K.one)
        = K.mul (castZ K (x.2.2 : Int)) K.one
      rw [show castZ K Z.zero = K.zero from rfl]; lib_ring
  rw [e, f_scl_inv K inv hinv k f hhom _ _ hD]; rfl

theorem valid_pos (n : Nat) (A B : Nat) (h : validB n (A, B, 0) = true) : False := by
  revert h
  show (Nat.beq (A * 0) (n + 1) && Nat.blt B 0) = true → False
  cases Nat.beq (A * 0) (n + 1) <;> exact fun h => nomatch h

include hinv in
/-- **T_n classically**: (T_n f)(z, 1) = Σ (inv D)^k F((A z + B) inv D) over AD = n + 1, 0 ≤ B < D. -/
theorem fz_tlat (k n : Nat) (f : V × V → V) (hhom : ∀ s ω, s ≠ K.zero → K.mul (pw K s k) (f (scl K s ω)) = f ω)
    (hpos : ∀ m : Nat, castZ K ((m + 1 : Nat) : Int) ≠ K.zero) (z : V) :
    Fz K (Tlat K n f) z = sum (toSemi K) (fun x => K.mul (indK (toSemi K) (validB n x))
      (K.mul (pw K (inv (castZ K (x.2.2 : Int))) k)
        (Fz K f (K.mul (K.add (K.mul (castZ K (x.1 : Int)) z) (castZ K (x.2.1 : Int))) (inv (castZ K (x.2.2 : Int)))))))
      (box (n + 2)) := by
  show sum (toSemi K) (fun x => K.mul (indK (toSemi K) (validB n x)) (f (actC K (Ut x) (z, K.one)))) (box (n + 2)) = _
  apply sum_ext
  intro x
  obtain ⟨A, B, D⟩ := x
  cases hv : validB n (A, B, D)
  · show K.mul K.zero _ = K.mul K.zero _; lib_ring
  · cases D with
    | zero => exact absurd hv (fun h => valid_pos n A B h)
    | succ m => rw [fz_ut K inv hinv k f hhom (A, B, m + 1) z (hpos m)]
end

end LibTlatClassical3

#print axioms LibTlatClassical3.castZ_one''
#print axioms LibTlatClassical3.f_scl_inv
#print axioms LibTlatClassical3.fz_bd
#print axioms LibTlatClassical3.fz_fricke
#print axioms LibTlatClassical3.fz_ut
#print axioms LibTlatClassical3.valid_pos
#print axioms LibTlatClassical3.fz_tlat
