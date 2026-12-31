/-
  lib/acc/AccAmpW5.lean — T46 shared library, P vs NP cell 5' (round 1520, amplification step toward S5).
  Abstract form of the Allender–Koucky amplification (J. ACM 57:14, 2010, Thm 12 / Cor 13; original read in round
  1427) for a problem with a block self-reduction, such as width-5 branching-program reachability (W5-STCONN), where an
  instance of size r*m is the Boolean product of r blocks of size m. Comp n D W means: instances of size n have a
  circuit of depth at most D with at most W wires.
    Mono, Split       monotonicity, and the block self-reduction as a hypothesis: circuits for size m (depth D1,
                      wires W1) and size r (D2, W2) give one for size r*m with depth D1 + D2 + c0 and wires
                      r*(a*W1) + a*W2 + c1*(m*r)
    Poly C k d0       every size m has a depth-d0 circuit with C*m^k wires
    amp               Poly + Split give, for size m^(t+1), depth dep t and wires bnd t (explicit recursion)
    bnd_le, dep_le    bnd t <= (a+1)^t*(t+1)*((C+c1)*m^k*m^t), dep t <= (t+1)*(d0+c0)
    PowLB, mag        PowLB (for every C, k, d0 some t, m >= 1 where size m^(t+1) has no circuit of depth
                      (t+1)*(d0+c0) with (a+1)^t*(t+1)*((C+c1)*m^k*m^t) wires) excludes every Poly C k d0 with
                      k >= 1. With n = m^(t+1) the wire budget is about n^(1 + (k-1)/(t+1)): PowLB asks for
                      near-linear wire lower bounds n^(1+c/D) at depth D, not only superlinear ones.
  Lean 4 core only, hand proofs, no axioms.
-/
import lib.Semi
namespace LibAccAmpW5
set_option autoImplicit false

def Mono (Comp : Nat → Nat → Nat → Prop) : Prop :=
  ∀ n D W D' W', Comp n D W → D ≤ D' → W ≤ W' → Comp n D' W'

def Split (Comp : Nat → Nat → Nat → Prop) (a c0 c1 : Nat) : Prop :=
  ∀ m r D1 W1 D2 W2, Comp m D1 W1 → Comp r D2 W2 →
    Comp (r * m) (D1 + D2 + c0) (r * (a * W1) + a * W2 + c1 * (m * r))

def Poly (Comp : Nat → Nat → Nat → Prop) (C k d0 : Nat) : Prop := ∀ m, Comp m d0 (C * m ^ k)

def dep (d0 c0 : Nat) : Nat → Nat
  | 0 => d0
  | t + 1 => d0 + dep d0 c0 t + c0

def bnd (a C c1 k m : Nat) : Nat → Nat
  | 0 => C * m ^ k
  | t + 1 => m ^ (t + 1) * (a * (C * m ^ k)) + a * bnd a C c1 k m t + c1 * (m * m ^ (t + 1))

theorem amp (Comp : Nat → Nat → Nat → Prop) (a c0 c1 C k d0 m : Nat) (hS : Split Comp a c0 c1)
    (hP : Poly Comp C k d0) : ∀ t, Comp (m ^ (t + 1)) (dep d0 c0 t) (bnd a C c1 k m t)
  | 0 => by
    have e : m ^ (0 + 1) = m := by show m ^ 0 * m = m; rw [Nat.pow_zero, Nat.one_mul]
    rw [e]; exact hP m
  | t + 1 => by
    have ih := amp Comp a c0 c1 C k d0 m hS hP t
    have h := hS m (m ^ (t + 1)) d0 (C * m ^ k) (dep d0 c0 t) (bnd a C c1 k m t) (hP m) ih
    exact h

theorem dep_le (d0 c0 : Nat) : ∀ t, dep d0 c0 t ≤ (t + 1) * (d0 + c0)
  | 0 => by show d0 ≤ (0 + 1) * (d0 + c0); rw [Nat.zero_add, Nat.one_mul]; exact Nat.le_add_right d0 c0
  | t + 1 => by
    have ih := dep_le d0 c0 t
    have e : (t + 1 + 1) * (d0 + c0) = d0 + (t + 1) * (d0 + c0) + c0 := by
      show (t + 1 + 1) * (d0 + c0) = d0 + (t + 1) * (d0 + c0) + c0
      rw [Nat.succ_mul]
      generalize (t + 1) * (d0 + c0) = u
      lib_nat
    show d0 + dep d0 c0 t + c0 ≤ (t + 1 + 1) * (d0 + c0)
    rw [e]; exact Nat.add_le_add_right (Nat.add_le_add_left ih d0) c0

theorem one_le_pw (m : Nat) (hm : 1 ≤ m) : ∀ t, 1 ≤ m ^ t
  | 0 => Nat.le_refl 1
  | t + 1 => by
    show 1 ≤ m ^ t * m
    exact Nat.le_trans (one_le_pw m hm t) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one (m ^ t)).symm) (Nat.mul_le_mul_left (m ^ t) hm))

theorem pw_le_succ (m : Nat) (hm : 1 ≤ m) (t : Nat) : m ^ t ≤ m ^ (t + 1) := by
  show m ^ t ≤ m ^ t * m
  exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one (m ^ t)).symm) (Nat.mul_le_mul_left (m ^ t) hm)

theorem le_pw (m : Nat) (hm : 1 ≤ m) : ∀ k, 1 ≤ k → m ≤ m ^ k
  | 0, h => absurd h (by decide)
  | k + 1, _ => by
    show m ≤ m ^ k * m
    exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul m).symm) (Nat.mul_le_mul_right m (one_le_pw m hm k))

/-- (a + 1) + a * F <= (a + 1)^(t+1) * (t + 2) when F = (a+1)^t * (t+1). -/
theorem fac_step (a t : Nat) : (a + 1) + a * ((a + 1) ^ t * (t + 1)) ≤ (a + 1) ^ (t + 1) * (t + 1 + 1) := by
  have h1 : 1 ≤ (a + 1) ^ t := one_le_pw (a + 1) (Nat.le_add_left 1 a) t
  have e : (a + 1) ^ (t + 1) * (t + 1 + 1) = (a + 1) ^ t * (a + 1) * (t + 1) + (a + 1) ^ t * (a + 1) := by
    show (a + 1) ^ t * (a + 1) * (t + 1 + 1) = (a + 1) ^ t * (a + 1) * (t + 1) + (a + 1) ^ t * (a + 1)
    generalize (a + 1) ^ t * (a + 1) = u
    rw [Nat.mul_succ]
  rw [e]
  have g1 : a * ((a + 1) ^ t * (t + 1)) ≤ (a + 1) ^ t * (a + 1) * (t + 1) := by
    have q : a * ((a + 1) ^ t * (t + 1)) = (a + 1) ^ t * a * (t + 1) := by
      generalize (a + 1) ^ t = p
      show a * (p * (t + 1)) = p * a * (t + 1)
      lib_nat
    rw [q]; exact Nat.mul_le_mul_right (t + 1) (Nat.mul_le_mul_left ((a + 1) ^ t) (Nat.le_add_right a 1))
  have g2 : a + 1 ≤ (a + 1) ^ t * (a + 1) :=
    Nat.le_trans (Nat.le_of_eq (Nat.one_mul (a + 1)).symm) (Nat.mul_le_mul_right (a + 1) h1)
  rw [Nat.add_comm (a + 1)]
  exact Nat.add_le_add g1 g2

theorem bnd_le (a C c1 k m : Nat) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∀ t, bnd a C c1 k m t ≤ (a + 1) ^ t * (t + 1) * ((C + c1) * m ^ k * m ^ t)
  | 0 => by
    show C * m ^ k ≤ (a + 1) ^ 0 * (0 + 1) * ((C + c1) * m ^ k * m ^ 0)
    rw [Nat.pow_zero, Nat.pow_zero, Nat.mul_one, Nat.mul_one]
    show C * m ^ k ≤ 1 * ((C + c1) * m ^ k)
    rw [Nat.one_mul]
    exact Nat.mul_le_mul_right (m ^ k) (Nat.le_add_right C c1)
  | t + 1 => by
    have ih := bnd_le a C c1 k m hm hk t
    show m ^ (t + 1) * (a * (C * m ^ k)) + a * bnd a C c1 k m t + c1 * (m * m ^ (t + 1))
      ≤ (a + 1) ^ (t + 1) * (t + 1 + 1) * ((C + c1) * m ^ k * m ^ (t + 1))
    have hY : m ^ t ≤ m ^ (t + 1) := pw_le_succ m hm t
    have hmk : m ≤ m ^ k := le_pw m hm k hk
    generalize hF : (a + 1) ^ t * (t + 1) = F at ih
    have hfac := fac_step a t
    rw [hF] at hfac
    generalize (a + 1) ^ (t + 1) * (t + 1 + 1) = G at hfac ⊢
    generalize m ^ (t + 1) = M1 at hY ⊢
    generalize m ^ t = M0 at ih hY
    generalize m ^ k = K at hmk ih ⊢
    have t1 : M1 * (a * (C * K)) ≤ a * ((C + c1) * K * M1) := by
      have q : M1 * (a * (C * K)) = a * (C * K * M1) := by lib_nat
      rw [q]; exact Nat.mul_le_mul_left a (Nat.mul_le_mul_right M1 (Nat.mul_le_mul_right K (Nat.le_add_right C c1)))
    have t2 : a * bnd a C c1 k m t ≤ a * (F * ((C + c1) * K * M1)) :=
      Nat.mul_le_mul_left a (Nat.le_trans ih (Nat.mul_le_mul_left F (Nat.mul_le_mul_left ((C + c1) * K) hY)))
    have t3 : c1 * (m * M1) ≤ (C + c1) * K * M1 := by
      have q : c1 * (m * M1) = c1 * m * M1 := by lib_nat
      rw [q]
      exact Nat.mul_le_mul_right M1 (Nat.le_trans (Nat.mul_le_mul_left c1 hmk)
        (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm c1 K)) (Nat.le_trans (Nat.mul_le_mul_left K (Nat.le_add_left c1 C))
          (Nat.le_of_eq (Nat.mul_comm K (C + c1))))))
    generalize (C + c1) * K * M1 = Y at t1 t2 t3 ⊢
    have s : a * Y + a * (F * Y) + Y = ((a + 1) + a * F) * Y := by lib_nat
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add t1 t2) t3)
      (Nat.le_trans (Nat.le_of_eq s) (Nat.mul_le_mul_right Y hfac))

def PowLB (Comp : Nat → Nat → Nat → Prop) (a c0 c1 : Nat) : Prop :=
  ∀ C k d0 : Nat, ∃ t m : Nat, 1 ≤ m ∧
    ¬ Comp (m ^ (t + 1)) ((t + 1) * (d0 + c0)) ((a + 1) ^ t * (t + 1) * ((C + c1) * m ^ k * m ^ t))

theorem mag (Comp : Nat → Nat → Nat → Prop) (a c0 c1 : Nat) (hM : Mono Comp) (hS : Split Comp a c0 c1)
    (hL : PowLB Comp a c0 c1) (C k d0 : Nat) (hk : 1 ≤ k) : ¬ Poly Comp C k d0 := fun hP =>
  match hL C k d0 with
  | ⟨t, m, hm, hn⟩ =>
    hn (hM _ _ _ _ _ (amp Comp a c0 c1 C k d0 m hS hP t) (dep_le d0 c0 t) (bnd_le a C c1 k m hm hk t))

end LibAccAmpW5

#print axioms LibAccAmpW5.amp
#print axioms LibAccAmpW5.dep_le
#print axioms LibAccAmpW5.one_le_pw
#print axioms LibAccAmpW5.pw_le_succ
#print axioms LibAccAmpW5.le_pw
#print axioms LibAccAmpW5.fac_step
#print axioms LibAccAmpW5.bnd_le
#print axioms LibAccAmpW5.mag
