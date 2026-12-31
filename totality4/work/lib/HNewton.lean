/-
  lib/HNewton.lean — T46 shared library: Newton–Girard for complete homogeneous sums.

    Dg f k        k·f k
    leibniz       D(f ⋆ g) = D f ⋆ g + f ⋆ D g
    cv_sg         (sg·f) ⋆ (sg·g) = sg·(f ⋆ g)            (sg i = (−1)^i)
    esg_newton    k·(−1)^k e_k = −Σ_{i ≥ 1} p_i (−1)^{k−i} e_{k−i}
    h_newton      k·h_k = Σ_{i=1}^{k} p_i h_{k−i}            (from HDual.duality)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HDual
import lib.CvAlg

namespace LibHNewton
open DetChain LibRing LibNewton LibHDual LibCvAlg

variable {R : Type} (K : CRing R)

def Dg (f : Nat → R) (k : Nat) : R := K.mul (castN K k) (f k)

/-- power sums with p_0 := 0. -/
def pp (l : List R) : Nat → R
  | 0 => K.zero
  | i + 1 => psum K l (i + 1)

theorem leibniz : ∀ (k : Nat) (f g : Nat → R),
    Dg K (cv K f g) k = K.add (cv K (Dg K f) g k) (cv K f (Dg K g) k)
  | 0, f, g => by show K.mul K.zero (K.mul (f 0) (g 0)) = K.add (K.mul (K.mul K.zero (f 0)) (g 0)) (K.mul (f 0) (K.mul K.zero (g 0))); lib_ring
  | k + 1, f, g => by
    have ih := leibniz k (fun i => f (i + 1)) g
    unfold Dg at ih ⊢
    show K.mul (castN K (k + 1)) (K.add (K.mul (f 0) (g (k + 1))) (cv K (fun i => f (i + 1)) g k))
      = K.add (K.add (K.mul (K.mul (castN K 0) (f 0)) (g (k + 1))) (cv K (fun i => K.mul (castN K (i + 1)) (f (i + 1))) g k))
          (K.add (K.mul (f 0) (K.mul (castN K (k + 1)) (g (k + 1)))) (cv K (fun i => f (i + 1)) (fun i => K.mul (castN K i) (g i)) k))
    have e : ∀ i, K.mul (castN K (i + 1)) (f (i + 1)) = K.add (K.mul (castN K i) (f (i + 1))) (f (i + 1)) := fun i => by
      show K.mul (K.add K.one (castN K i)) _ = _; lib_ring
    rw [cv_ext K k _ (fun i => K.add (K.mul (castN K i) (f (i + 1))) (f (i + 1))) g g e (fun _ => rfl), cv_add_l]
    have ih' : K.mul (castN K k) (cv K (fun i => f (i + 1)) g k)
        = K.add (cv K (fun i => K.mul (castN K i) (f (i + 1))) g k) (cv K (fun i => f (i + 1)) (fun i => K.mul (castN K i) (g i)) k) := ih
    show K.mul (K.add K.one (castN K k)) (K.add (K.mul (f 0) (g (k + 1))) (cv K (fun i => f (i + 1)) g k))
      = K.add (K.add (K.mul (K.mul K.zero (f 0)) (g (k + 1)))
          (K.add (cv K (fun i => K.mul (castN K i) (f (i + 1))) g k) (cv K (fun i => f (i + 1)) g k)))
        (K.add (K.mul (f 0) (K.mul (K.add K.one (castN K k)) (g (k + 1)))) (cv K (fun i => f (i + 1)) (fun i => K.mul (castN K i) (g i)) k))
    lib_lc K [ih'] [K.one]

theorem sg_succ (i : Nat) : sg K (i + 1) = K.mul (sg K i) (K.neg K.one) := rfl

theorem cv_sg : ∀ (k : Nat) (f g : Nat → R),
    cv K (fun i => K.mul (sg K i) (f i)) (fun j => K.mul (sg K j) (g j)) k = K.mul (sg K k) (cv K f g k)
  | 0, f, g => by show K.mul (K.mul K.one (f 0)) (K.mul K.one (g 0)) = K.mul K.one (K.mul (f 0) (g 0)); lib_ring
  | k + 1, f, g => by
    show K.add (K.mul (K.mul K.one (f 0)) (K.mul (sg K (k + 1)) (g (k + 1)))) (cv K (fun i => K.mul (sg K (i + 1)) (f (i + 1))) (fun j => K.mul (sg K j) (g j)) k)
      = K.mul (sg K (k + 1)) (K.add (K.mul (f 0) (g (k + 1))) (cv K (fun i => f (i + 1)) g k))
    rw [cv_ext K k _ (fun i => K.mul (sg K i) (K.mul (K.neg K.one) (f (i + 1)))) _ _ (fun i => by rw [sg_succ]; lib_ring) (fun _ => rfl),
      cv_sg k (fun i => K.mul (K.neg K.one) (f (i + 1))) g, cv_smul_l, sg_succ]
    lib_ring

theorem sg_sq : ∀ i, K.mul (sg K i) (sg K i) = K.one
  | 0 => by show K.mul K.one K.one = K.one; lib_ring
  | i + 1 => by rw [sg_succ]; have := sg_sq i; lib_lc K [this] [K.one]

theorem cv_delta_l (g : Nat → R) : ∀ k, cv K (delta0 K) g k = g k
  | 0 => by show K.mul K.one (g 0) = g 0; lib_ring
  | k + 1 => by
    show K.add (K.mul K.one (g (k + 1))) (cv K (fun i => delta0 K (i + 1)) g k) = g (k + 1)
    rw [cv_ext K k (fun i => delta0 K (i + 1)) (fun _ => K.zero) g g (fun _ => rfl) (fun _ => rfl), cv_zero_l]; lib_ring

theorem cv_delta_r (f : Nat → R) (k : Nat) : cv K f (delta0 K) k = f k := by
  rw [cv_comm, cv_delta_l]

/-- **Signed Newton**: k·(−1)^k e_k = −Σ p_i (−1)^{k−i} e_{k−i}. -/
theorem esg_newton (l : List R) (k : Nat) : Dg K (esg K l) k = K.neg (cv K (pp K l) (esg K l) k) := by
  have hn := newton K l k
  have hs := cv_sg K k (qs K l) (esym K l)
  rw [hn] at hs
  have pt : ∀ i, K.mul (sg K i) (qs K l i) = K.mul (K.neg K.one) (pp K l i) := fun i => by
    cases i with
    | zero => show K.mul _ K.zero = K.mul _ K.zero; lib_ring
    | succ i =>
      show K.mul (sg K (i + 1)) (K.mul (sg K i) (psum K l (i + 1))) = K.mul (K.neg K.one) (psum K l (i + 1))
      rw [sg_succ]; have := sg_sq K i; lib_lc K [this] [K.neg (psum K l (i + 1))]
  rw [cv_ext K k _ (fun i => K.mul (K.neg K.one) (pp K l i)) (fun j => K.mul (sg K j) (esym K l j)) (esg K l) pt (fun _ => rfl), cv_smul_l] at hs
  show K.mul (castN K k) (K.mul (sg K k) (esym K l k)) = K.neg (cv K (pp K l) (esg K l) k)
  lib_lc K [hs] [K.neg K.one]

/-- **Newton–Girard for complete homogeneous sums**: k·h_k = Σ_{i=1}^{k} p_i h_{k−i}. -/
theorem h_newton (l : List R) (k : Nat) : Dg K (hh K l) k = cv K (pp K l) (hh K l) k := by
  -- (*) esg ⋆ D h = p
  have star : ∀ j, cv K (esg K l) (Dg K (hh K l)) j = pp K l j := by
    intro j
    have hL := leibniz K j (esg K l) (hh K l)
    have hD : Dg K (cv K (esg K l) (hh K l)) j = K.zero := by
      unfold Dg; rw [duality]; cases j with
      | zero => show K.mul K.zero K.one = K.zero; lib_ring
      | succ j => show K.mul _ K.zero = K.zero; lib_ring
    rw [hD, cv_ext K j (Dg K (esg K l)) (fun i => K.mul (K.neg K.one) (cv K (pp K l) (esg K l) i)) _ _
      (fun i => by rw [esg_newton]; lib_ring) (fun _ => rfl), cv_smul_l, cv_assoc,
      cv_ext K j (pp K l) (pp K l) (fun i => cv K (esg K l) (hh K l) i) (delta0 K) (fun _ => rfl) (fun i => duality K l i),
      cv_delta_r] at hL
    lib_lc K [hL] [K.neg K.one]
  calc Dg K (hh K l) k = cv K (delta0 K) (Dg K (hh K l)) k := (cv_delta_l K _ k).symm
    _ = cv K (fun i => cv K (hh K l) (esg K l) i) (Dg K (hh K l)) k :=
        cv_ext K k _ _ _ _ (fun i => by rw [cv_comm, duality]) (fun _ => rfl)
    _ = cv K (hh K l) (fun i => cv K (esg K l) (Dg K (hh K l)) i) k := cv_assoc K k _ _ _
    _ = cv K (hh K l) (pp K l) k := cv_ext K k _ _ _ _ (fun _ => rfl) star
    _ = cv K (pp K l) (hh K l) k := cv_comm K k _ _

end LibHNewton

#print axioms LibHNewton.leibniz
#print axioms LibHNewton.cv_sg
#print axioms LibHNewton.esg_newton
#print axioms LibHNewton.h_newton

#print axioms LibHNewton.sg_succ
#print axioms LibHNewton.sg_sq
#print axioms LibHNewton.cv_delta_l
#print axioms LibHNewton.cv_delta_r
