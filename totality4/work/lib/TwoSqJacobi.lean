/-
  lib/TwoSqJacobi.lean — T46 shared library (G1515, Jacobi's two-square formula).

    prime_cases    a prime p is 2, 4j + 5 or 4k + 3
    eig            a(n) = Q(n) is a T_p-eigenvector with factor χ₋₄(p) and eigenvalue 1 + χ₋₄(p) at every prime p
                   (p = 2: Q(2n) = Q(n);  p ≡ 1: Q(pn) + [p∣n]Q(n/p) = 2Q(n);  p ≡ 3: Q(pn) = [p∣n]Q(n/p))
    jacobi_Q       Q(n) = Σ_{d ∣ n} χ₋₄(d)  for n > 0   (so r₂(n) = 4 Σ_{d ∣ n} χ₋₄(d))
  Proof: Q(1) = 1 and the eigen relations determine a normalized eigen-sequence (LibEisGen.eis_unique2).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TwoSqPiQ

namespace LibTwoSqJacobi
open LibMod LibTwoSqCount LibPrimePow LibInt LibChi4 LibHeckeOp

theorem two_ne_one : (2 : Nat) ≠ 1 := fun h => Nat.noConfusion (Nat.succ.inj h)

theorem prime_cases {p : Nat} (hp : Prime p) : p = 2 ∨ (∃ j, p = 4 * j + 5) ∨ (∃ k, p = 4 * k + 2 + 1) := by
  have s := spec 4 p
  have hr := md_lt (n := 4) (by decide) p
  generalize dv 4 p = q at s
  generalize md 4 p = r at s hr
  match r, hr with
  | 0, _ =>
    left
    cases hp.2 2 ⟨q + q, by rw [s]; lib_nat⟩ with
    | inl h => exact absurd h two_ne_one
    | inr h => exact h.symm
  | 2, _ =>
    left
    cases hp.2 2 ⟨q + q + 1, by rw [s]; lib_nat⟩ with
    | inl h => exact absurd h two_ne_one
    | inr h => exact h.symm
  | 1, _ =>
    cases q with
    | zero => rw [s] at hp; exact absurd hp.1 (Nat.lt_irrefl 1)
    | succ j => exact Or.inr (Or.inl ⟨j, s.trans (by lib_nat)⟩)
  | 3, _ => exact Or.inr (Or.inr ⟨q, s.trans (by lib_nat)⟩)
  | r + 4, h => exact absurd h (fun h' => Nat.lt_irrefl 4 (Nat.lt_of_le_of_lt (Nat.le_add_left 4 r) h'))

def a (n : Nat) : Int := (Q n : Int)

theorem cast_add (x y : Nat) : ((x + y : Nat) : Int) = (x : Int) + (y : Int) := rfl

theorem eig : ∀ p, Prime p → ∀ n,
    hk intR p (intR.mul (chi4 intR p) (LibDivFun.one1 intR p)) a n
      = intR.mul (intR.add (chi4 intR p) (LibDivFun.one1 intR p)) (a n) := by
  intro p hp n
  rcases prime_cases hp with h | ⟨j, h⟩ | ⟨k, h⟩
  · subst h
    have c : chi4 intR 2 = 0 := by
      show F4 intR (md 4 2) = 0; rw [md_of_lt (n := 4) (by decide) (by decide)]; rfl
    unfold hk; rw [c]
    have hq : Q (2 * n) = Q n := by rw [show 2 * n = n + n by lib_nat]; exact LibTwoSqP2.Q_two n
    cases Nat.beq (md 2 n) 0
    · show (Q (2 * n) : Int) + 0 = (0 + 1) * (Q n : Int); rw [hq]; lib_int
    · show (Q (2 * n) : Int) + 0 * 1 * (Q (dv 2 n) : Int) = (0 + 1) * (Q n : Int); rw [hq]; lib_int
  · subst h
    have e : LibEulerCrit.k (2 * j + 1) + 1 = 4 * j + 5 := by show 2 * (2 * j + 1 + 1) + 1 = 4 * j + 5; lib_nat
    have hP1 : LibZp.Prime1 (LibEulerCrit.k (2 * j + 1)) := fun d hd => by
      rw [e] at hd ⊢; exact hp.2 d hd
    obtain ⟨u, v, huv⟩ := LibFermatTwoSq.fermat_two_sq j hP1
    rw [e] at huv
    have hu := LibTwoSqUniq.pos_of_prime_sq hp huv
    have hv := LibTwoSqUniq.pos_of_prime_sq hp (show v * v + u * u = 4 * j + 5 by rw [← huv]; lib_nat)
    have hp0 : 0 < 4 * j + 5 := Nat.zero_lt_succ _
    have h2 : ¬ 4 * j + 5 ∣ 2 := fun hd =>
      Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : 2 < 5) (Nat.le_add_left 5 (4 * j)))
        (LibTwoSqUniq.eq_of_dvd_le hd (by decide) (Nat.le_trans (by decide : 2 ≤ 5) (Nat.le_add_left 5 (4 * j))))
    have c : chi4 intR (4 * j + 5) = 1 := by
      show F4 intR (md 4 (4 * j + 5)) = 1
      rw [(md_unique (n := 4) (a := 4 * j + 5) (q := j + 1) (r := 1) (by decide) (by lib_nat)).1]; rfl
    unfold hk; rw [c]
    cases eb : Nat.beq (md (4 * j + 5) n) 0
    · have hn : ¬ 4 * j + 5 ∣ n := fun hd => by
        rw [md_zero_of_dvd hp0 hd, LibMod.beq_self] at eb; exact Bool.noConfusion eb
      show (Q ((4 * j + 5) * n) : Int) + 0 = (1 + 1) * (Q n : Int)
      rw [LibTwoSqPiQ.Q_pi_ndvd huv hp.2 h2 hu hv hn, cast_add]; lib_int
    · show (Q ((4 * j + 5) * n) : Int) + 1 * 1 * (Q (dv (4 * j + 5) n) : Int) = (1 + 1) * (Q n : Int)
      have sn := spec (4 * j + 5) n
      rw [Nat.eq_of_beq_eq_true eb, Nat.add_zero] at sn
      generalize dv (4 * j + 5) n = m at sn ⊢
      subst sn
      have hI : (Q ((4 * j + 5) * ((4 * j + 5) * m)) : Int) + (Q m : Int)
          = (Q ((4 * j + 5) * m) : Int) + (Q ((4 * j + 5) * m) : Int) :=
        congrArg (fun x : Nat => (x : Int)) (LibTwoSqPiQ.Q_pi_dvd huv hp.2 h2 hu hv m)
      have hX : (Q ((4 * j + 5) * ((4 * j + 5) * m)) : Int)
          = (Q ((4 * j + 5) * m) : Int) + (Q ((4 * j + 5) * m) : Int) - (Q m : Int) := by rw [← hI]; lib_int
      rw [hX]; lib_int
  · subst h
    have hp1 : LibZp.Prime1 (4 * k + 2) := hp.2
    have hp0 : 0 < 4 * k + 2 + 1 := Nat.zero_lt_succ _
    have c : chi4 intR (4 * k + 2 + 1) = -1 := by
      show F4 intR (md 4 (4 * k + 2 + 1)) = -1
      rw [(md_unique (n := 4) (a := 4 * k + 2 + 1) (q := k) (r := 3) (by decide) (by lib_nat)).1]; rfl
    unfold hk; rw [c]
    cases eb : Nat.beq (md (4 * k + 2 + 1) n) 0
    · have hn : ¬ 4 * k + 2 + 1 ∣ n := fun hd => by
        rw [md_zero_of_dvd hp0 hd, LibMod.beq_self] at eb; exact Bool.noConfusion eb
      show (Q ((4 * k + 2 + 1) * n) : Int) + 0 = (-1 + 1) * (Q n : Int)
      rw [LibTwoSqP3.Q_p3_zero k hp1 hn]
      show (0 : Int) + 0 = (-1 + 1) * (Q n : Int)
      generalize (Q n : Int) = X; lib_int
    · show (Q ((4 * k + 2 + 1) * n) : Int) + -1 * 1 * (Q (dv (4 * k + 2 + 1) n) : Int) = (-1 + 1) * (Q n : Int)
      have sn := spec (4 * k + 2 + 1) n
      rw [Nat.eq_of_beq_eq_true eb, Nat.add_zero] at sn
      generalize dv (4 * k + 2 + 1) n = m at sn ⊢
      subst sn
      rw [show (4 * k + 2 + 1) * ((4 * k + 2 + 1) * m) = (4 * k + 2 + 1) * (4 * k + 2 + 1) * m by lib_nat,
        LibTwoSqP3.Q_p3_scale k hp1 m]
      generalize (Q m : Int) = X; generalize (Q ((4 * k + 2 + 1) * m) : Int) = Y
      lib_int

/-- **Jacobi's two-square theorem** (quarter form): Q(n) = Σ_{d ∣ n} χ₋₄(d) for n > 0. -/
theorem jacobi_Q {n : Nat} (hn : 0 < n) : a n = LibEisGen.e intR (chi4 intR) (LibDivFun.one1 intR) n :=
  LibEisGen.eis_unique2 intR (chi4 intR) (LibDivFun.one1 intR) (chi4_cmult intR) (LibEisBridge.one1_cmult intR) a eig rfl hn

end LibTwoSqJacobi

#print axioms LibTwoSqJacobi.two_ne_one
#print axioms LibTwoSqJacobi.prime_cases
#print axioms LibTwoSqJacobi.cast_add
#print axioms LibTwoSqJacobi.eig
#print axioms LibTwoSqJacobi.jacobi_Q
