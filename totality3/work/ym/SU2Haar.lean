/-
  ym/SU2Haar — T45, S1: the SU(2) Haar integral on class functions, algebraically.

  A class function of U ∈ SU(2) is a function of y = tr U ∈ [−2, 2]. Under Haar measure y follows the semicircle law;
  its moments are counted by walks on ℕ:
    P m s t        number of walks of m steps ±1 from s to t that stay ≥ 0 (first-step recursion)
    last_step      the last-step recursion P (m+1) s (t+1) = P m s t + P m s (t+2), P (m+1) s 0 = P m s 1
    P_symm         P m s t = P m t s
    mom m := P m 0 0  (the Haar moment ∫ (tr U)^m dU)
    first_return   P (m+1) 0 (n+1) = Σ_{a+b=m} mom a · P b 0 n
    catalan        mom 0 = 1, mom 1 = 0, mom (m+2) = Σ_{a+b=m} mom a · mom b   (so mom (2k) = C_k, mom (2k+1) = 0;
                   in terms of tr U/2 the moments are C_k/4^k: the semicircle law)
    odd_zero       mom (2k+1) = 0
  The integral of a polynomial class function p(y) = Σ_i p_i y^i (coefficient list over any commutative ring) is
    I p = Σ_i p_i · mom i      (Im m p = Σ_i p_i · mom (m+i) = I(y^m p))
    I_add, I_smul  linearity;  I_one  normalisation I 1 = 1;  Im_shift  I(y · p) = Im 1 p.
  Positivity and invariance (I χ_n = δ_{n0}, orthogonality) are in ym/SU2Char (S2).

  Lean 4 core only, proofs by hand, no axioms.
-/
import ym.Decrement
import lib.RingTac
import lib.Semi

namespace SU2Haar

open DetChain

/-- Kronecker delta on ℕ. -/
def dl : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | s + 1, t + 1 => dl s t

/-- Walks of `m` steps ±1 from `s` to `t` staying in ℕ. -/
def P : Nat → Nat → Nat → Nat
  | 0, s, t => dl s t
  | m + 1, 0, t => P m 1 t
  | m + 1, s + 1, t => P m s t + P m (s + 2) t

theorem dl_symm : ∀ s t, dl s t = dl t s
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | s + 1, t + 1 => dl_symm s t

/-- **Last-step recursion.** -/
theorem last_step : ∀ m s, (∀ t, P (m + 1) s (t + 1) = P m s t + P m s (t + 2)) ∧ P (m + 1) s 0 = P m s 1
  | 0, 0 => ⟨fun t => by
      show dl 1 (t + 1) = dl 0 t + dl 0 (t + 2)
      show dl 0 t = dl 0 t + 0; rfl, rfl⟩
  | 0, k + 1 => ⟨fun t => by
      show dl k (t + 1) + dl (k + 2) (t + 1) = dl (k + 1) t + dl (k + 1) (t + 2)
      show dl k (t + 1) + dl (k + 1) t = dl (k + 1) t + dl k (t + 1)
      exact Nat.add_comm _ _, by
      show dl k 0 + dl (k + 2) 0 = dl (k + 1) 1
      show dl k 0 + 0 = dl k 0; rfl⟩
  | m + 1, 0 => by
    have ih := last_step m 1
    exact ⟨fun t => ih.1 t, ih.2⟩
  | m + 1, k + 1 => by
    have ia := last_step m k
    have ib := last_step m (k + 2)
    refine ⟨fun t => ?_, ?_⟩
    · show P (m + 1) k (t + 1) + P (m + 1) (k + 2) (t + 1)
        = (P m k t + P m (k + 2) t) + (P m k (t + 2) + P m (k + 2) (t + 2))
      rw [ia.1 t, ib.1 t]
      lib_nat
    · show P (m + 1) k 0 + P (m + 1) (k + 2) 0 = P m k 1 + P m (k + 2) 1
      rw [ia.2, ib.2]

/-- **Walk reversal.** -/
theorem P_symm : ∀ m s t, P m s t = P m t s
  | 0, s, t => dl_symm s t
  | m + 1, 0, t => by
    show P m 1 t = P (m + 1) t 0
    rw [(last_step m t).2, P_symm m 1 t]
  | m + 1, k + 1, t => by
    show P m k t + P m (k + 2) t = P (m + 1) t (k + 1)
    rw [(last_step m t).1 k, P_symm m k t, P_symm m (k + 2) t]

/-- Haar moments of tr U. -/
def mom (m : Nat) : Nat := P m 0 0

/-- splittings m = a + b, as pairs (a, b). -/
def spl : Nat → List (Nat × Nat)
  | 0 => [(0, 0)]
  | m + 1 => (m + 1, 0) :: (spl m).map (fun p => (p.1, p.2 + 1))

def sN (f : Nat × Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | p :: l => f p + sN f l

theorem sN_map (f : Nat × Nat → Nat) (g : Nat × Nat → Nat × Nat) : ∀ l, sN f (l.map g) = sN (fun p => f (g p)) l
  | [] => rfl
  | p :: l => by show f (g p) + sN f (l.map g) = _; rw [sN_map f g l]; rfl

theorem sN_add (f g : Nat × Nat → Nat) : ∀ l, sN (fun p => f p + g p) l = sN f l + sN g l
  | [] => rfl
  | p :: l => by
    show f p + g p + sN (fun p => f p + g p) l = (f p + sN f l) + (g p + sN g l)
    rw [sN_add f g l]; lib_nat

theorem sN_ext (f g : Nat × Nat → Nat) (h : ∀ p, f p = g p) : ∀ l, sN f l = sN g l
  | [] => rfl
  | p :: l => by show f p + sN f l = g p + sN g l; rw [h p, sN_ext f g h l]

/-- **First-return decomposition.** -/
theorem first_return : ∀ m n, P (m + 1) 0 (n + 1) = sN (fun p => mom p.1 * P p.2 0 n) (spl m)
  | 0, n => by
    show dl 1 (n + 1) = mom 0 * P 0 0 n + 0
    show dl 0 n = 1 * dl 0 n + 0
    rw [Nat.one_mul]; rfl
  | m + 1, n => by
    rw [(last_step (m + 1) 0).1 n]
    show _ = mom (m + 1) * P 0 0 n + sN (fun p => mom p.1 * P p.2 0 n) ((spl m).map (fun p => (p.1, p.2 + 1)))
    rw [sN_map]
    cases n with
    | zero =>
      show P (m + 1) 0 0 + P (m + 1) 0 2 = mom (m + 1) * 1 + sN (fun p => mom p.1 * P (p.2 + 1) 0 0) (spl m)
      rw [sN_ext _ (fun p => mom p.1 * P p.2 0 1) (fun p => by rw [(last_step p.2 0).2]) (spl m),
        ← first_return m 1, Nat.mul_one]
      rfl
    | succ k =>
      show P (m + 1) 0 (k + 1) + P (m + 1) 0 (k + 3) = mom (m + 1) * 0 + sN (fun p => mom p.1 * P (p.2 + 1) 0 (k + 1)) (spl m)
      rw [sN_ext _ (fun p => mom p.1 * P p.2 0 k + mom p.1 * P p.2 0 (k + 2))
          (fun p => by rw [(last_step p.2 0).1 k, Nat.mul_add]) (spl m),
        sN_add, ← first_return m k, ← first_return m (k + 2), Nat.mul_zero, Nat.zero_add]

/-- **The Haar moments of tr U satisfy the Catalan recursion.** -/
theorem catalan : mom 0 = 1 ∧ mom 1 = 0 ∧ ∀ m, mom (m + 2) = sN (fun p => mom p.1 * mom p.2) (spl m) :=
  ⟨rfl, rfl, fun m => by
    show P (m + 2) 0 0 = _
    rw [(last_step (m + 1) 0).2, first_return m 0]
    rfl⟩

theorem mom_values : mom 2 = 1 ∧ mom 4 = 2 ∧ mom 6 = 5 ∧ mom 8 = 14 ∧ mom 3 = 0 := by decide

/-- parity of walks -/
theorem P_parity : ∀ m s t, StrongZ2.parity (m + s + t) = false → P m s t = 0
  | 0, s, t, h => by
    show dl s t = 0
    revert h
    induction s generalizing t with
    | zero => cases t with
      | zero => intro h; exact Bool.noConfusion h
      | succ t => intro _; rfl
    | succ s ih => cases t with
      | zero => intro _; rfl
      | succ t =>
        intro h
        apply ih t
        have e : 0 + (s + 1) + (t + 1) = 0 + s + t + 1 + 1 := by lib_nat
        rw [e] at h
        show StrongZ2.parity (0 + s + t) = false
        have h' : (!(!(StrongZ2.parity (0 + s + t)))) = false := h
        cases e2 : StrongZ2.parity (0 + s + t) <;> rw [e2] at h' <;> first | rfl | exact h'
  | m + 1, 0, t, h => by
    show P m 1 t = 0
    apply P_parity m 1 t
    have e : m + 1 + 0 + t = m + 1 + t := by lib_nat
    rw [e] at h; exact h
  | m + 1, k + 1, t, h => by
    show P m k t + P m (k + 2) t = 0
    have e1 : m + 1 + (k + 1) + t = m + k + t + 1 + 1 := by lib_nat
    have e2 : m + (k + 2) + t = m + k + t + 1 + 1 := by lib_nat
    have hp : StrongZ2.parity (m + k + t) = false := by
      rw [e1] at h
      have h' : (!(!(StrongZ2.parity (m + k + t)))) = false := h
      cases e3 : StrongZ2.parity (m + k + t) <;> rw [e3] at h' <;> first | rfl | exact h'
    rw [P_parity m k t hp, P_parity m (k + 2) t (by rw [e2]; exact (by
      show (!(!(StrongZ2.parity (m + k + t)))) = false
      rw [hp]; rfl))]

theorem parity_double_succ (k : Nat) : StrongZ2.parity (2 * k + 1) = false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e : 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 := by lib_nat
    rw [e]
    show (!(!(StrongZ2.parity (2 * k + 1)))) = false
    rw [ih]; rfl

/-- **Odd moments vanish.** -/
theorem odd_zero (k : Nat) : mom (2 * k + 1) = 0 :=
  P_parity (2 * k + 1) 0 0 (by
    have e : 2 * k + 1 + 0 + 0 = 2 * k + 1 := by lib_nat
    rw [e]; exact parity_double_succ k)

/-! ## The integral on polynomial class functions -/

section Integral
variable {R : Type} (K : CRing R)

/-- `Im m p = Σ_i p_i · mom (m + i) = I(y^m · p)` -/
def Im : Nat → List R → R
  | _, [] => K.zero
  | m, c :: p => K.add (K.mul c (LibRing.castN K (mom m))) (Im (m + 1) p)

/-- the Haar integral of the class function y ↦ Σ_i p_i y^i -/
def I (p : List R) : R := Im K 0 p

def addL : List R → List R → List R
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => K.add a b :: addL p q

def smulL (c : R) (p : List R) : List R := p.map (K.mul c)

theorem Im_add : ∀ (m : Nat) (p q : List R), Im K m (addL K p q) = K.add (Im K m p) (Im K m q)
  | _, [], q => by show Im K _ q = K.add K.zero _; rw [K.zero_add]
  | _, a :: p, [] => by show Im K _ (a :: p) = K.add _ K.zero; rw [add_zero']
  | m, a :: p, b :: q => by
    show K.add (K.mul (K.add a b) _) (Im K (m + 1) (addL K p q)) = K.add (K.add (K.mul a _) (Im K (m + 1) p))
      (K.add (K.mul b _) (Im K (m + 1) q))
    rw [Im_add (m + 1) p q]
    lib_ring

theorem Im_smul (c : R) : ∀ (m : Nat) (p : List R), Im K m (smulL K c p) = K.mul c (Im K m p)
  | _, [] => by show K.zero = K.mul c K.zero; rw [mul_zero]
  | m, a :: p => by
    show K.add (K.mul (K.mul c a) _) (Im K (m + 1) (smulL K c p)) = K.mul c (K.add (K.mul a _) (Im K (m + 1) p))
    rw [Im_smul c (m + 1) p]
    lib_ring

/-- multiplication by y shifts the moment index -/
theorem Im_shift (m : Nat) (p : List R) : Im K m (K.zero :: p) = Im K (m + 1) p := by
  show K.add (K.mul K.zero _) _ = _
  rw [K.mul_comm, mul_zero, K.zero_add]

/-- **Linearity.** -/
theorem I_add (p q : List R) : I K (addL K p q) = K.add (I K p) (I K q) := Im_add K 0 p q
theorem I_smul (c : R) (p : List R) : I K (smulL K c p) = K.mul c (I K p) := Im_smul K c 0 p

/-- **Normalisation.** -/
theorem I_one : I K [K.one] = K.one := by
  show K.add (K.mul K.one (K.add K.one K.zero)) K.zero = K.one
  rw [add_zero', K.one_mul, add_zero']

end Integral

end SU2Haar

#print axioms SU2Haar.last_step
#print axioms SU2Haar.P_symm
#print axioms SU2Haar.first_return
#print axioms SU2Haar.catalan
#print axioms SU2Haar.mom_values
#print axioms SU2Haar.odd_zero
#print axioms SU2Haar.I_add
#print axioms SU2Haar.I_one
