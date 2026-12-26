/-
  ym/EvenLow — T45C, CL1-a: the truncated exponential of even order is bounded below by a positive constant at every point, so every
  truncated partition function of even order is nonzero, whatever the signs of the plaquette couplings are.
    top_val      the last coordinate of the square vector of E_{2m+2}(y) does not depend on y
    cert_low     **E_{2m+2}(Y) − ((m+1)!)² is certified for every code Y**
    I_low        **((m+1)!)² ≤ I(E_{2m+2}(Y))**, and the integral is positive
  Lean 4 core only, no axioms.
-/
import ym.PeakZ

namespace EvenLow

open YMChain LinkIntegral SU2Char HaarE PolyJensen JensenHaar

/-- (n+1)(n+2)…(n+m) -/
def fp : Nat → Nat → Nat
  | _, 0 => 1
  | n, m + 1 => (n + 1) * fp (n + 1) m

theorem fp_pos : ∀ m n, 1 ≤ fp n m
  | 0, _ => Nat.le_refl _
  | m + 1, n => Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le n)) (fp_pos m (n + 1))

section alg
variable {A : Type} (KA : DetChain.CRing A)

theorem T_top (y : A) (d : Nat → A) (n : Nat) (h : Sup KA d (n + 1)) : T KA y d (n + 1) = KA.mul (cN KA (n + 1)) (d n) := by
  show KA.add (KA.mul y (d (n + 1))) (KA.add (KA.mul (cN KA (2 * n + 3)) (d (n + 1))) (KA.add (KA.mul (cN KA (n + 2)) (d (n + 2))) (KA.mul (cN KA (n + 1)) (d n)))) = _
  rw [h (n + 1) (Nat.le_refl _), h (n + 2) (Nat.le_succ _)]
  generalize cN KA (2 * n + 3) = a
  generalize cN KA (n + 2) = b
  generalize cN KA (n + 1) = c
  generalize d n = e
  lib_ring

theorem top_val (y : A) : ∀ (m n : Nat) (d : Nat → A), Sup KA d (n + 1) → itr KA y m d (n + m) = KA.mul (cN KA (fp n m)) (d n)
  | 0, n, d, _ => by
    show d n = KA.mul (KA.add KA.one KA.zero) (d n)
    lib_ring
  | m + 1, n, d, h => by
    have ih := top_val y m (n + 1) (T KA y d) (sup_T KA y d (n + 1) h)
    show itr KA y m (T KA y d) (n + (m + 1)) = KA.mul (cN KA ((n + 1) * fp (n + 1) m)) (d n)
    rw [show n + (m + 1) = n + 1 + m by lib_nat, ih, T_top KA y d n h, SU2CharExp.cN_mul]
    generalize cN KA (fp (n + 1) m) = a
    generalize cN KA (n + 1) = c
    generalize d n = e
    lib_ring

end alg

section pos
variable {X R : Type} (K : DetChain.CRing R) (Ad C : (X → R) → Prop)
  (cext : ∀ f g, (∀ x, f x = g x) → C f → C g) (cadd : ∀ f g, C f → C g → C (fun x => K.add (f x) (g x)))
  (csq : ∀ f, Ad f → C (fun x => K.mul (f x) (f x))) (czero : C (fun _ => K.zero))

include cext cadd csq czero in
/-- a sum of squares minus one of them -/
theorem c_drop (d : X → Nat → R) (hd : ∀ k, Ad (fun x => d x k)) (j : Nat) : ∀ N, j ≤ N →
    C (fun x => K.add (ip K (N + 1) (d x) (d x)) (K.neg (K.mul (d x j) (d x j))))
  | 0, h => by
    have e : j = 0 := Nat.le_antisymm h (Nat.zero_le _)
    subst e
    exact cext _ _ (fun x => by
      show K.zero = K.add (K.add K.zero (K.mul (d x 0) (d x 0))) (K.neg (K.mul (d x 0) (d x 0)))
      lib_ring) czero
  | N + 1, h => by
    cases Nat.lt_or_ge j (N + 1) with
    | inl g =>
      exact cext _ _ (fun x => by
        show _ = K.add (K.add (ip K (N + 1) (d x) (d x)) (K.mul (d x (N + 1)) (d x (N + 1)))) (K.neg (K.mul (d x j) (d x j)))
        generalize ip K (N + 1) (d x) (d x) = a
        lib_ring) (cadd _ _ (c_drop d hd j N (Nat.le_of_lt_succ g)) (csq _ (hd (N + 1))))
    | inr g =>
      have e : j = N + 1 := Nat.le_antisymm h g
      subst e
      exact cext _ _ (fun x => by
        show _ = K.add (K.add (ip K (N + 1) (d x) (d x)) (K.mul (d x (N + 1)) (d x (N + 1)))) (K.neg (K.mul (d x (N + 1)) (d x (N + 1))))
        generalize ip K (N + 1) (d x) (d x) = a
        lib_ring) (c_ip K Ad C cext cadd csq d hd N)

end pos

variable {R : Type} (K : DetChain.CRing R) (O : ORing K) {G : Type} {L : Nat} (H : HaarE.HaarE K O G L)

/-- (m+1)! -/
def low (m : Nat) : R := cN K (fp 0 (m + 1))

/-- **E_{2m+2}(Y) ≥ ((m+1)!)² at every point** -/
theorem cert_low (Y : H.A) (m : Nat) : H.Cert (H.add (EH K O H Y (2 * m + 2)) (H.neg (H.const (K.mul (low K m) (low K m))))) := by
  have ad : ∀ k, Ad K O H (fun x => itr K (H.ev Y x) (m + 1) (e0 K) k) :=
    ad_itr K (Ad K O H)
      (fun _ _ h ⟨F, hF⟩ => ⟨F, fun c => (hF c).trans (h c)⟩)
      (fun _ _ ⟨F, hF⟩ ⟨F', hF'⟩ => ⟨H.add F F', fun c => by rw [H.ev_add, hF, hF']⟩)
      (fun _ _ ⟨F, hF⟩ ⟨F', hF'⟩ => ⟨H.mul F F', fun c => by rw [H.ev_mul, hF, hF']⟩)
      (fun a => ⟨H.const a, fun c => H.ev_const a c⟩)
      (H.ev Y) ⟨Y, fun _ => rfl⟩ (m + 1) (fun _ => e0 K) (fun k => ⟨H.const (e0 K k), fun c => H.ev_const _ c⟩)
  have s := c_drop K (Ad K O H) (Ce K O H)
      (fun _ _ h ⟨F, cF, hF⟩ => ⟨F, cF, fun c => (hF c).trans (h c)⟩)
      (fun _ _ ⟨F, cF, hF⟩ ⟨F', cF', hF'⟩ => ⟨H.add F F', H.cert_add _ _ cF cF', fun c => by rw [H.ev_add, hF, hF']⟩)
      (fun _ ⟨F, hF⟩ => ⟨H.mul F F, H.cert_sq F, fun c => by rw [H.ev_mul, hF]⟩)
      ⟨H.const K.zero, H.cert_const _ (O.le_refl _), fun c => H.ev_const _ c⟩
      (fun x => itr K (H.ev Y x) (m + 1) (e0 K)) ad (m + 1) (2 * m + 2) (by
        rw [show 2 * m + 2 = m + 1 + (m + 1) by lib_nat]
        exact Nat.le_add_right _ _)
  obtain ⟨F, cF, hF⟩ := s
  refine H.cert_ext F _ (fun c => (hF c).trans ?_) cF
  have q := ip_corner K (H.ev Y c) (2 * m + 2) (m + 1) (m + 1) (Nat.le_of_eq (by lib_nat))
  rw [show m + 1 + (m + 1) = 2 * m + 2 by lib_nat] at q
  have t := top_val K (H.ev Y c) (m + 1) 0 (e0 K) (sup_e0 K)
  rw [Nat.zero_add] at t
  have t' : itr K (H.ev Y c) (m + 1) (e0 K) (m + 1) = low K m := by
    rw [t]
    show K.mul (cN K (fp 0 (m + 1))) K.one = cN K (fp 0 (m + 1))
    lib_ring
  show K.add (ip K (2 * m + 2 + 1) (itr K (H.ev Y c) (m + 1) (e0 K)) (itr K (H.ev Y c) (m + 1) (e0 K)))
    (K.neg (K.mul (itr K (H.ev Y c) (m + 1) (e0 K) (m + 1)) (itr K (H.ev Y c) (m + 1) (e0 K) (m + 1)))) = _
  rw [q, t', H.ev_add, H.ev_neg, H.ev_const, ev_EH]

/-- **every truncated partition function of even order is at least ((m+1)!)², in particular nonzero** -/
theorem I_low (h1 : O.le K.zero K.one) (h10 : K.one ≠ K.zero) (Y : H.A) (m : Nat) :
    O.le (K.mul (low K m) (low K m)) (H.I (EH K O H Y (2 * m + 2))) ∧ YMChain.Pos K O (H.I (EH K O H Y (2 * m + 2))) := by
  have p := H.I_pos _ (cert_low K O H Y m)
  rw [H.I_add, HaarE.I_neg K O H, HaarE.I_const K O H] at p
  have a := VThetaLo.le_of_sub_nn K O _ _ p
  have o : O.le K.one (K.mul (low K m) (low K m)) := by
    have c := SU2CharExp.cN_mono K O h1 1 (fp 0 (m + 1) * fp 0 (m + 1)) (Nat.mul_le_mul (fp_pos (m + 1) 0) (fp_pos (m + 1) 0))
    rw [SU2CharExp.cN_one, SU2CharExp.cN_mul] at c
    exact c
  have g := O.le_trans _ _ _ o a
  exact ⟨a, O.le_trans _ _ _ h1 g, fun e => by
    rw [e] at g
    exact h10 (O.le_antisymm _ _ g h1)⟩

end EvenLow

#print axioms EvenLow.T_top
#print axioms EvenLow.top_val
#print axioms EvenLow.c_drop
#print axioms EvenLow.cert_low
#print axioms EvenLow.I_low
