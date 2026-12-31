/-
  lib/Newton.lean — T46 shared library, cycle 79: Newton's identities (division-free form, any commutative ring).

  For a list of roots l:
    esym l k                 elementary symmetric polynomial e_k   (e_k(a::l) = e_k(l) + a·e_{k−1}(l))
    psum l i                 power sum p_i = Σ α^i
    cv f g k                 Σ_{i+j=k} f i · g j  (convolution, structural recursion)
    newton                   Σ_{i=1}^{k} (−1)^{i−1} p_i e_{k−i} = k · e_k          (also at k = 0: 0 = 0)
    newton_field             if k is invertible then e_k = k⁻¹ · Σ … — the p determine the e
  ("Newton identities — needs division by k" in agent1 LANGLANDS_LOG cycles 94, 113, 114: the division-free form holds everywhere;
   the coefficients of cf (Π(1 − α_i X)) are (−1)^k e_k.)
  Proof: induction on the list. Telescoping (cv_rho): the convolution of r = aX/(1 + aX) with (1 + aX)e gives aXe.

  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.RingTac
import lib.IntRing

namespace LibNewton
open DetChain LibRing

variable {R : Type} (K : CRing R)

def esym : List R → Nat → R
  | [], 0 => K.one
  | [], _ + 1 => K.zero
  | _ :: _, 0 => K.one
  | a :: l, k + 1 => K.add (esym l (k + 1)) (K.mul a (esym l k))

def psum : List R → Nat → R
  | [], _ => K.zero
  | a :: l, i => K.add (pw K a i) (psum l i)

/-- Convolution Σ_{i+j=k} f i · g j. -/
def cv (f g : Nat → R) : Nat → R
  | 0 => K.mul (f 0) (g 0)
  | k + 1 => K.add (K.mul (f 0) (g (k + 1))) (cv (fun i => f (i + 1)) g k)

/-- Shift by one: sh g 0 = 0, sh g (j+1) = g j. -/
def sh (g : Nat → R) : Nat → R
  | 0 => K.zero
  | j + 1 => g j

theorem cv_ext : ∀ (k : Nat) (f f' g g' : Nat → R), (∀ i, f i = f' i) → (∀ j, g j = g' j) → cv K f g k = cv K f' g' k
  | 0, f, f', g, g', hf, hg => by show K.mul (f 0) (g 0) = K.mul (f' 0) (g' 0); rw [hf, hg]
  | k + 1, f, f', g, g', hf, hg => by
    show K.add (K.mul (f 0) (g (k + 1))) (cv K (fun i => f (i + 1)) g k)
      = K.add (K.mul (f' 0) (g' (k + 1))) (cv K (fun i => f' (i + 1)) g' k)
    rw [hf, hg, cv_ext k (fun i => f (i + 1)) (fun i => f' (i + 1)) g g' (fun i => hf (i + 1)) hg]

theorem cv_add_l : ∀ (k : Nat) (f f' g : Nat → R),
    cv K (fun i => K.add (f i) (f' i)) g k = K.add (cv K f g k) (cv K f' g k)
  | 0, f, f', g => by show K.mul (K.add (f 0) (f' 0)) (g 0) = K.add (K.mul (f 0) (g 0)) (K.mul (f' 0) (g 0)); lib_ring
  | k + 1, f, f', g => by
    show K.add (K.mul (K.add (f 0) (f' 0)) (g (k + 1))) (cv K (fun i => K.add (f (i + 1)) (f' (i + 1))) g k)
      = K.add (K.add (K.mul (f 0) (g (k + 1))) (cv K (fun i => f (i + 1)) g k))
          (K.add (K.mul (f' 0) (g (k + 1))) (cv K (fun i => f' (i + 1)) g k))
    rw [cv_add_l k (fun i => f (i + 1)) (fun i => f' (i + 1)) g]; lib_ring

theorem cv_add_r : ∀ (k : Nat) (f g g' : Nat → R),
    cv K f (fun j => K.add (g j) (g' j)) k = K.add (cv K f g k) (cv K f g' k)
  | 0, f, g, g' => by show K.mul (f 0) (K.add (g 0) (g' 0)) = K.add (K.mul (f 0) (g 0)) (K.mul (f 0) (g' 0)); lib_ring
  | k + 1, f, g, g' => by
    show K.add (K.mul (f 0) (K.add (g (k + 1)) (g' (k + 1)))) (cv K (fun i => f (i + 1)) (fun j => K.add (g j) (g' j)) k)
      = K.add (K.add (K.mul (f 0) (g (k + 1))) (cv K (fun i => f (i + 1)) g k))
          (K.add (K.mul (f 0) (g' (k + 1))) (cv K (fun i => f (i + 1)) g' k))
    rw [cv_add_r k (fun i => f (i + 1)) g g']; lib_ring

theorem cv_smul_r : ∀ (k : Nat) (c : R) (f g : Nat → R), cv K f (fun j => K.mul c (g j)) k = K.mul c (cv K f g k)
  | 0, c, f, g => by show K.mul (f 0) (K.mul c (g 0)) = K.mul c (K.mul (f 0) (g 0)); lib_ring
  | k + 1, c, f, g => by
    show K.add (K.mul (f 0) (K.mul c (g (k + 1)))) (cv K (fun i => f (i + 1)) (fun j => K.mul c (g j)) k)
      = K.mul c (K.add (K.mul (f 0) (g (k + 1))) (cv K (fun i => f (i + 1)) g k))
    rw [cv_smul_r k c (fun i => f (i + 1)) g]; lib_ring

theorem cv_zero_l : ∀ (k : Nat) (g : Nat → R), cv K (fun _ => K.zero) g k = K.zero
  | 0, g => by show K.mul K.zero (g 0) = K.zero; lib_ring
  | k + 1, g => by
    show K.add (K.mul K.zero (g (k + 1))) (cv K (fun _ => K.zero) g k) = K.zero
    rw [cv_zero_l k g]; lib_ring

/-- Convolution with a shifted g. -/
theorem cv_sh_r : ∀ (k : Nat) (f g : Nat → R), cv K f (sh K g) (k + 1) = cv K f g k
  | 0, f, g => by
    show K.add (K.mul (f 0) (g 0)) (K.mul (f 1) K.zero) = K.mul (f 0) (g 0); lib_ring
  | k + 1, f, g => by
    show K.add (K.mul (f 0) (g (k + 1))) (cv K (fun i => f (i + 1)) (sh K g) (k + 1))
      = K.add (K.mul (f 0) (g (k + 1))) (cv K (fun i => f (i + 1)) g k)
    rw [cv_sh_r k (fun i => f (i + 1)) g]

theorem cv_sh_r0 (f g : Nat → R) : cv K f (sh K g) 0 = K.zero := by
  show K.mul (f 0) K.zero = K.zero; lib_ring

/-- Convolution with a shifted f. -/
theorem cv_sh_l (f g : Nat → R) (k : Nat) : cv K (sh K f) g (k + 1) = cv K f g k := by
  show K.add (K.mul K.zero (g (k + 1))) (cv K (fun i => sh K f (i + 1)) g k) = cv K f g k
  rw [cv_ext K k (fun i => sh K f (i + 1)) f g g (fun _ => rfl) (fun _ => rfl)]; lib_ring

theorem cv_sh_l0 (f g : Nat → R) : cv K (sh K f) g 0 = K.zero := by
  show K.mul K.zero (g 0) = K.zero; lib_ring

/-- **Telescoping.** The convolution of ρ_c(i) = c·(−a)^i with (1 + aX)g is c·g. -/
theorem cv_rho (a : R) (g : Nat → R) : ∀ (k : Nat) (c : R),
    cv K (fun i => K.mul c (pw K (K.neg a) i)) (fun j => K.add (g j) (K.mul a (sh K g j))) k = K.mul c (g k)
  | 0, c => by show K.mul (K.mul c K.one) (K.add (g 0) (K.mul a K.zero)) = K.mul c (g 0); lib_ring
  | k + 1, c => by
    show K.add (K.mul (K.mul c K.one) (K.add (g (k + 1)) (K.mul a (g k))))
        (cv K (fun i => K.mul c (pw K (K.neg a) (i + 1))) (fun j => K.add (g j) (K.mul a (sh K g j))) k)
      = K.mul c (g (k + 1))
    rw [cv_ext K k (fun i => K.mul c (pw K (K.neg a) (i + 1))) (fun i => K.mul (K.mul (K.neg c) a) (pw K (K.neg a) i))
      _ _ (fun i => by show K.mul c (K.mul (pw K (K.neg a) i) (K.neg a)) = _; lib_ring) (fun _ => rfl),
      cv_rho a g k (K.mul (K.neg c) a)]
    lib_ring

/-- Signs of the form (−1)^i. -/
def sg (i : Nat) : R := pw K (K.neg K.one) i

theorem pw_neg (a : R) : ∀ i, pw K (K.neg a) i = K.mul (sg K i) (pw K a i)
  | 0 => by show K.one = K.mul K.one K.one; lib_ring
  | i + 1 => by
    show K.mul (pw K (K.neg a) i) (K.neg a) = K.mul (K.mul (sg K i) (K.neg K.one)) (K.mul (pw K a i) a)
    rw [pw_neg a i]; lib_ring

/-- q_i = (−1)^{i−1} p_i (i ≥ 1), q_0 = 0. -/
def qs (l : List R) : Nat → R
  | 0 => K.zero
  | i + 1 => K.mul (sg K i) (psum K l (i + 1))

theorem esym_cons (a : R) (l : List R) (k : Nat) :
    esym K (a :: l) k = K.add (esym K l k) (K.mul a (sh K (esym K l) k)) := by
  cases k with
  | zero =>
    show K.one = K.add (esym K l 0) (K.mul a K.zero)
    cases l with
    | nil => show K.one = K.add K.one (K.mul a K.zero); lib_ring
    | cons _ _ => show K.one = K.add K.one (K.mul a K.zero); lib_ring
  | succ k => rfl

theorem esym_nil_succ (k : Nat) : esym K ([] : List R) (k + 1) = K.zero := rfl

theorem aux1 (a u t w : R) : K.mul u (K.add (K.mul t a) w) = K.add (K.mul u w) (K.mul a (K.mul u t)) := by lib_ring

/-- **Newton's identities** (division-free): Σ_{i=1}^{k} (−1)^{i−1} p_i e_{k−i} = k e_k. -/
theorem newton : ∀ (l : List R) (k : Nat), cv K (qs K l) (esym K l) k = K.mul (castN K k) (esym K l k)
  | [], k => by
    rw [cv_ext K k (qs K []) (fun _ => K.zero) _ _ (fun i => by
      cases i with
      | zero => rfl
      | succ i => show K.mul (sg K i) K.zero = K.zero; lib_ring)
      (fun _ => rfl), cv_zero_l]
    cases k with
    | zero => show K.zero = K.mul K.zero K.one; lib_ring
    | succ k => show K.zero = K.mul (castN K (k + 1)) K.zero; lib_ring
  | a :: l, k => by
    -- q' = q + r, r = sh ρ_a, e' = e + a·sh e
    have hq : ∀ i, qs K (a :: l) i = K.add (qs K l i) (sh K (fun i => K.mul a (pw K (K.neg a) i)) i) := by
      intro i
      cases i with
      | zero => show K.zero = K.add K.zero K.zero; lib_ring
      | succ i =>
        show K.mul (sg K i) (K.add (pw K a (i + 1)) (psum K l (i + 1)))
          = K.add (K.mul (sg K i) (psum K l (i + 1))) (K.mul a (pw K (K.neg a) i))
        rw [pw_neg]; show _ = K.add _ (K.mul a (K.mul (sg K i) (pw K a i)))
        show K.mul (sg K i) (K.add (K.mul (pw K a i) a) (psum K l (i + 1))) = _
        exact aux1 K _ _ _ _
    rw [cv_ext K k _ _ _ _ hq (esym_cons K a l), cv_add_l]
    -- first term: cv q (e + a sh e) = cv q e + a cv q (sh e)
    rw [cv_add_r, cv_smul_r]
    cases k with
    | zero =>
      rw [cv_sh_r0, cv_sh_l0]
      show K.add (K.add (cv K (qs K l) (esym K l) 0) (K.mul a K.zero)) K.zero
        = K.mul K.zero (esym K (a :: l) 0)
      rw [newton l 0]; show K.add (K.add (K.mul K.zero _) _) _ = _; lib_ring
    | succ k =>
      rw [cv_sh_r, cv_sh_l, cv_rho K a (esym K l) k a, newton l (k + 1), newton l k, esym_cons K a l (k + 1)]
      show K.add (K.add (K.mul (K.add K.one (castN K k)) (esym K l (k + 1))) (K.mul a (K.mul (castN K k) (esym K l k))))
          (K.mul a (esym K l k))
        = K.mul (K.add K.one (castN K k)) (K.add (esym K l (k + 1)) (K.mul a (esym K l k)))
      lib_ring

/-- Over a field: if k is invertible, e_k is determined by p and the lower e. -/
theorem newton_field (l : List R) (k : Nat) (inv : R) (hinv : K.mul (castN K k) inv = K.one) :
    esym K l k = K.mul inv (cv K (qs K l) (esym K l) k) := by
  rw [newton]
  calc esym K l k = K.mul (K.mul (castN K k) inv) (esym K l k) := by rw [hinv]; lib_ring
    _ = K.mul inv (K.mul (castN K k) (esym K l k)) := by lib_ring

end LibNewton

section test
open LibNewton
/-- Test: with integer roots 1, 2, 3, e₂ = 11 (k = 2): p₁ e₁ − p₂ e₀ = 6·6 − 14 = 22 = 2·11. -/
example : esym LibInt.intR [1, 2, 3] 2 = 11 := by decide
end test

#print axioms LibNewton.cv_rho
#print axioms LibNewton.newton
#print axioms LibNewton.newton_field

#print axioms LibNewton.cv_ext
#print axioms LibNewton.cv_add_l
#print axioms LibNewton.cv_add_r
#print axioms LibNewton.cv_smul_r
#print axioms LibNewton.cv_zero_l
#print axioms LibNewton.cv_sh_r
#print axioms LibNewton.cv_sh_r0
#print axioms LibNewton.cv_sh_l
#print axioms LibNewton.cv_sh_l0
#print axioms LibNewton.pw_neg
#print axioms LibNewton.esym_cons
#print axioms LibNewton.esym_nil_succ
#print axioms LibNewton.aux1
