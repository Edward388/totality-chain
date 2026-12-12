/-
  lib/HHBridge.lean — T46 shared library: the complete homogeneous sums HDual.hh agree with LCGeom.hs.

    hh_cv     h(c :: l) = (c^i) ⋆ h(l)
    hh_hs     h(x :: l) = LCGeom.hs x l
    hh_lc     x, l positive ⇒ h_k(x :: l) positive and log-concave in k
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HNewton
import lib.LCGeom

namespace LibHHBridge
open DetChain LibRing LibNewton LibHDual LibCvAlg LibLCGeom YMChain LibLCHeat

variable {R : Type} (K : CRing R)

/-- h(c :: l) = (c^i) ⋆ h(l). -/
theorem hh_cv (c : R) (l : List R) : ∀ k, hh K (c :: l) k = cv K (pw K c) (hh K l) k := by
  -- G := (c^i) ⋆ h satisfies G 0 = h 0 and G (k+1) = h (k+1) + c G k
  have hG : ∀ k, K.add (cv K (pw K c) (hh K l) k) (K.neg (K.mul c (sh K (cv K (pw K c) (hh K l)) k))) = hh K l k := by
    intro k
    rw [← LibHDual.cv_shift_l K c (pw K c) (hh K l) k]
    rw [cv_ext K k _ (delta0 K) (hh K l) (hh K l) (fun i => by
      cases i with
      | zero => show K.add K.one (K.neg (K.mul c K.zero)) = K.one; lib_ring
      | succ i => show K.add (K.mul (pw K c i) c) (K.neg (K.mul c (pw K c i))) = K.zero; lib_ring) (fun _ => rfl)]
    exact LibHNewton.cv_delta_l K _ k
  intro k
  induction k with
  | zero =>
    show hh K l 0 = K.mul K.one (hh K l 0); lib_ring
  | succ k ih =>
    show K.add (hh K l (k + 1)) (K.mul c (hstep K c (hh K l) k)) = _
    have e : hstep K c (hh K l) k = cv K (pw K c) (hh K l) k := ih
    rw [e]
    have h1 := hG (k + 1)
    have h1' : K.add (cv K (pw K c) (hh K l) (k + 1)) (K.neg (K.mul c (cv K (pw K c) (hh K l) k))) = hh K l (k + 1) := h1
    lib_lc K [h1'] [K.neg K.one]

/-- **h(x :: l) = hs x l.** -/
theorem hh_hs (x : R) : ∀ (l : List R) (k : Nat), hh K (x :: l) k = hs K x l k
  | [], k => by
    rw [hh_cv]
    show cv K (pw K x) (delta0 K) k = pw K x k
    exact LibHNewton.cv_delta_r K _ k
  | y :: l, k => by
    rw [hh_cv, cv_ext K k (pw K x) (pw K x) (hh K (y :: l)) (cv K (pw K y) (hh K l)) (fun _ => rfl) (hh_cv K y l)]
    show _ = cv K (pw K y) (hs K x l) k
    rw [← cv_assoc, cv_ext K k (fun i => cv K (pw K x) (pw K y) i) (fun i => cv K (pw K y) (pw K x) i) _ _ (fun i => cv_comm K i _ _) (fun _ => rfl),
      cv_assoc]
    exact cv_ext K k _ _ _ _ (fun _ => rfl) (fun j => by rw [← hh_cv]; exact hh_hs x l j)

/-- **Positive entries: h_k(x :: l) is positive and log-concave in k.** -/
theorem hh_lc (O : ORing K) (x : R) (hx : Pos K O x) (l : List R) (hl : ∀ y, y ∈ l → Pos K O y) :
    (∀ n, Pos K O (hh K (x :: l) n)) ∧
      ∀ n, O.le (K.mul (hh K (x :: l) n) (hh K (x :: l) (n + 2))) (K.mul (hh K (x :: l) (n + 1)) (hh K (x :: l) (n + 1))) := by
  have h := hs_lc K O x hx l hl
  refine ⟨fun n => ?_, fun n => ?_⟩
  · rw [hh_hs]; exact h.1 n
  · rw [hh_hs, hh_hs, hh_hs]; exact h.2 n

end LibHHBridge

#print axioms LibHHBridge.hh_cv
#print axioms LibHHBridge.hh_hs
#print axioms LibHHBridge.hh_lc
