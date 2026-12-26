/-
  lib/acc/AccGBent.lean — T46 shared library, P vs NP cell 5' (round 1190, ladder U2' of slice_unc).
  g = (-1)^e2 with e2 the second count bit. Gw n m = sum over x of g(x) eps m x.
    gw_step: Gw (n+2) (mu :: nu :: m) = (1 - sg mu sg nu) Gw n m + (sg mu + sg nu) Gw n (flipAll m);
    g_bent: for n = 2k every Walsh coefficient of g is plus or minus 2^k (g is bent).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccE2Polar
namespace LibAccGBent
open LibAccWalsh3 LibAccB2Walsh LibAccB2Aff LibAccXm6Sep LibAccE2Polar

def sg (b : Bool) : Int := cond b (-1) 1

/-- Walsh coefficient of g = (-1)^e2. -/
def Gw (n : Nat) (m : List Bool) : Int := sumV n (fun x => sg (e2 x) * eps m x)

theorem len_flip : ∀ a : List Bool, (flipAll a).length = a.length
  | [] => rfl
  | _ :: a => by show (flipAll a).length + 1 = a.length + 1; rw [len_flip a]

theorem e2_ff (x : List Bool) : e2 (false :: false :: x) = e2 x := by
  rw [e2_cons, e2_cons]; generalize e2 x = e; cases e <;> rfl
theorem e2_ft (x : List Bool) : e2 (false :: true :: x) = xor (par (cntB x)) (e2 x) := by
  rw [e2_cons, e2_cons]; generalize e2 x = e; generalize par (cntB x) = p; cases e <;> cases p <;> rfl
theorem e2_tf (x : List Bool) : e2 (true :: false :: x) = xor (par (cntB x)) (e2 x) := by
  rw [e2_cons, e2_cons]
  show xor (true && par (cntB x)) (xor (false && par (cntB x)) (e2 x)) = _
  generalize e2 x = e; generalize par (cntB x) = p; cases e <;> cases p <;> rfl
theorem e2_tt (x : List Bool) : e2 (true :: true :: x) = !(e2 x) := by
  rw [e2_cons, e2_cons]
  show xor (true && par (cntB x + 1)) (xor (true && par (cntB x)) (e2 x)) = _
  show xor (!par (cntB x)) (xor (par (cntB x)) (e2 x)) = _
  generalize e2 x = e; generalize par (cntB x) = p; cases e <;> cases p <;> rfl

theorem sg_xor (a b : Bool) : sg (xor a b) = sg a * sg b := by cases a <;> cases b <;> rfl
theorem sg_not (a : Bool) : sg (!a) = -(sg a) := by cases a <;> rfl

theorem flip_term (m x : List Bool) (h : m.length = x.length) :
    sg (xor (par (cntB x)) (e2 x)) * eps m x = sg (e2 x) * eps (flipAll m) x := by
  unfold eps
  rw [ip_flip m x h, sg_xor]
  generalize par (cntB x) = p; generalize e2 x = e; generalize ip m x = q
  cases p <;> cases e <;> cases q <;> rfl

theorem eps2 (μ ν a b : Bool) (m x : List Bool) :
    eps (μ :: ν :: m) (a :: b :: x) = sg (μ && a) * (sg (ν && b) * eps m x) := by
  unfold eps
  show cond (pxor (μ && a) (pxor (ν && b) (ip m x))) (-1) 1 = _
  generalize ip m x = q
  cases μ <;> cases ν <;> cases a <;> cases b <;> cases q <;> rfl

theorem and_f (b : Bool) : (b && false) = false := by cases b <;> rfl
theorem and_t (b : Bool) : (b && true) = b := by cases b <;> rfl
theorem sg_f : sg false = 1 := rfl

/-- Two-coordinate recursion. -/
theorem gw_step (n : Nat) (μ ν : Bool) (m : List Bool) (hm : m.length = n) :
    Gw (n + 2) (μ :: ν :: m) = (1 - sg μ * sg ν) * Gw n m + (sg μ + sg ν) * Gw n (flipAll m) := by
  show sumV n (fun x => sg (e2 (false :: false :: x)) * eps (μ :: ν :: m) (false :: false :: x)) +
      sumV n (fun x => sg (e2 (false :: true :: x)) * eps (μ :: ν :: m) (false :: true :: x)) +
      (sumV n (fun x => sg (e2 (true :: false :: x)) * eps (μ :: ν :: m) (true :: false :: x)) +
      sumV n (fun x => sg (e2 (true :: true :: x)) * eps (μ :: ν :: m) (true :: true :: x))) = _
  rw [sumV_congr n (fun x => sg (e2 (false :: false :: x)) * eps (μ :: ν :: m) (false :: false :: x))
      (fun x => 1 * (sg (e2 x) * eps m x)) (fun x _ => by
        rw [e2_ff, eps2, and_f, and_f, sg_f]; generalize sg (e2 x) = s; generalize eps m x = e; lib_int),
    sumV_congr n (fun x => sg (e2 (false :: true :: x)) * eps (μ :: ν :: m) (false :: true :: x))
      (fun x => sg ν * (sg (e2 x) * eps (flipAll m) x)) (fun x hx => by
        rw [e2_ft, eps2, ← flip_term m x (by rw [hm, hx]), and_f, and_t, sg_f]
        generalize sg (xor (par (cntB x)) (e2 x)) = s; generalize eps m x = e; generalize sg ν = q; lib_int),
    sumV_congr n (fun x => sg (e2 (true :: false :: x)) * eps (μ :: ν :: m) (true :: false :: x))
      (fun x => sg μ * (sg (e2 x) * eps (flipAll m) x)) (fun x hx => by
        rw [e2_tf, eps2, ← flip_term m x (by rw [hm, hx]), and_f, and_t, sg_f]
        generalize sg (xor (par (cntB x)) (e2 x)) = s; generalize eps m x = e; generalize sg μ = q; lib_int),
    sumV_congr n (fun x => sg (e2 (true :: true :: x)) * eps (μ :: ν :: m) (true :: true :: x))
      (fun x => (-(sg μ * sg ν)) * (sg (e2 x) * eps m x)) (fun x _ => by
        rw [e2_tt, eps2, sg_not, and_t, and_t]
        generalize sg (e2 x) = s; generalize eps m x = e; generalize sg μ = p; generalize sg ν = q; lib_int)]
  rw [sumV_mul, sumV_mul, sumV_mul, sumV_mul]
  show 1 * Gw n m + sg ν * Gw n (flipAll m) + (sg μ * Gw n (flipAll m) + -(sg μ * sg ν) * Gw n m) = _
  generalize Gw n m = A; generalize Gw n (flipAll m) = B; generalize sg μ = p; generalize sg ν = q
  lib_int

/-- **Bentness.** For n = 2k every Walsh coefficient of (-1)^e2 is plus or minus 2^k. -/
theorem g_bent : ∀ (k : Nat) (m : List Bool), m.length = 2 * k → ∃ σ, Gw (2 * k) m = val σ k
  | 0, [], _ => ⟨false, rfl⟩
  | 0, _ :: _, h => Nat.noConfusion h
  | _ + 1, [], h => Nat.noConfusion h
  | _ + 1, [_], h => Nat.noConfusion (Nat.succ.inj h)
  | k + 1, μ :: ν :: m, h => by
    have hm : m.length = 2 * k := Nat.succ.inj (Nat.succ.inj h)
    have hf : (flipAll m).length = 2 * k := by rw [len_flip, hm]
    obtain ⟨σ, hσ⟩ := g_bent k m hm
    obtain ⟨τ, hτ⟩ := g_bent k (flipAll m) hf
    show ∃ σ', Gw (2 * k + 2) (μ :: ν :: m) = val σ' (k + 1)
    rw [gw_step (2 * k) μ ν m hm, hσ, hτ]
    cases μ <;> cases ν
    · refine ⟨τ, ?_⟩
      show (1 - 1 * 1) * val σ k + (1 + 1) * val τ k = val τ (k + 1)
      rw [← val_two]; generalize val σ k = a; generalize val τ k = b; lib_int
    · refine ⟨σ, ?_⟩
      show (1 - 1 * -1) * val σ k + (1 + -1) * val τ k = val σ (k + 1)
      rw [← val_two]; generalize val σ k = a; generalize val τ k = b; lib_int
    · refine ⟨σ, ?_⟩
      show (1 - -1 * 1) * val σ k + (-1 + 1) * val τ k = val σ (k + 1)
      rw [← val_two]; generalize val σ k = a; generalize val τ k = b; lib_int
    · refine ⟨!τ, ?_⟩
      show (1 - -1 * -1) * val σ k + (-1 + -1) * val τ k = val (!τ) (k + 1)
      rw [← val_two, ← val_neg]; generalize val σ k = a; generalize val τ k = b; lib_int

end LibAccGBent

#print axioms LibAccGBent.g_bent
#print axioms LibAccGBent.gw_step
#print axioms LibAccGBent.flip_term
#print axioms LibAccGBent.eps2
#print axioms LibAccGBent.e2_ff
#print axioms LibAccGBent.e2_ft
#print axioms LibAccGBent.e2_tf
#print axioms LibAccGBent.e2_tt
#print axioms LibAccGBent.sg_xor
#print axioms LibAccGBent.sg_not
#print axioms LibAccGBent.len_flip
#print axioms LibAccGBent.and_f
#print axioms LibAccGBent.and_t
#print axioms LibAccGBent.sg_f
