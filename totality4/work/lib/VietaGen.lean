/-
  lib/VietaGen.lean — T46 shared library, cycle 292: elementary symmetric polynomials and general Vieta.

    esym l k         e_k(l): e_0 = 1, e_{k+1}(r :: l) = e_{k+1}(l) + r e_k(l)
    esym_big         k > |l| ⇒ e_k(l) = 0
    vieta_gen        Π_{r ∈ l} (1 + r t) = Σ_{k ≤ |l|} e_k(l) t^k
  (general version of Vieta3 (cubic), subtraction-free generating-function form: coefficients of Π(x − r) via t = −1/x.)
  Lean 4 core only, no axioms.
-/
import lib.Binom

namespace LibVietaGen
open DetChain LibRing LibSum LibSemi LibBinom

variable {R : Type} (K : CRing R)

def esym : List R → Nat → R
  | [], 0 => K.one
  | [], _ + 1 => K.zero
  | _ :: _, 0 => K.one
  | r :: l, k + 1 => K.add (esym l (k + 1)) (K.mul r (esym l k))

theorem esym_zero : ∀ l : List R, esym K l 0 = K.one
  | [] => rfl
  | _ :: _ => rfl

theorem esym_big : ∀ (l : List R) (k : Nat), l.length < k → esym K l k = K.zero
  | [], 0, h => absurd h (Nat.lt_irrefl 0)
  | [], _ + 1, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_lt_zero _)
  | r :: l, k + 1, h => by
    show K.add (esym K l (k + 1)) (K.mul r (esym K l k)) = K.zero
    have h' : l.length < k := Nat.lt_of_succ_lt_succ h
    rw [esym_big l (k + 1) (Nat.lt_succ_of_lt h'), esym_big l k h']; lib_ring

def prod1 (t : R) : List R → R
  | [] => K.one
  | r :: l => K.mul (K.add K.one (K.mul r t)) (prod1 t l)

theorem sum_shift1 (f : Nat → R) : ∀ N, sum (toSemi K) f (rng (N + 1)) = K.add (f 0) (sum (toSemi K) (fun j => f (j + 1)) (rng N))
  | 0 => by show K.add (f 0) K.zero = K.add (f 0) K.zero; rfl
  | N + 1 => by
    rw [sum_rng_succ (toSemi K) f (N + 1), sum_shift1 f N, sum_rng_succ (toSemi K) (fun j => f (j + 1)) N]
    show K.add (K.add (f 0) _) (f (N + 1)) = K.add (f 0) (K.add _ (f (N + 1))); lib_ring

/-- **General Vieta.** Π (1 + r t) = Σ_{k ≤ n} e_k t^k. -/
theorem vieta_gen (t : R) : ∀ l : List R,
    prod1 K t l = sum (toSemi K) (fun k => K.mul (esym K l k) (pw K t k)) (rng (l.length + 1))
  | [] => by show K.one = K.add (K.mul K.one K.one) K.zero; lib_ring
  | r :: l => by
    show K.mul (K.add K.one (K.mul r t)) (prod1 K t l) = sum (toSemi K) (fun k => K.mul (esym K (r :: l) k) (pw K t k)) (rng (l.length + 1 + 1))
    rw [vieta_gen t l]
    have hT := sum_shift1 K (fun k => K.mul (esym K l k) (pw K t k)) l.length
    have hR := sum_shift1 K (fun k => K.mul (esym K (r :: l) k) (pw K t k)) (l.length + 1)
    rw [hT, hR]
    have hS : sum (toSemi K) (fun j => K.mul (esym K (r :: l) (j + 1)) (pw K t (j + 1))) (rng (l.length + 1))
        = K.add (sum (toSemi K) (fun j => K.mul (esym K l (j + 1)) (pw K t (j + 1))) (rng (l.length + 1)))
            (K.mul (K.mul r t) (sum (toSemi K) (fun k => K.mul (esym K l k) (pw K t k)) (rng (l.length + 1)))) := by
      rw [show K.mul (K.mul r t) (sum (toSemi K) (fun k => K.mul (esym K l k) (pw K t k)) (rng (l.length + 1)))
          = sum (toSemi K) (fun k => K.mul (K.mul r t) (K.mul (esym K l k) (pw K t k))) (rng (l.length + 1)) from mul_sum (toSemi K) _ _ _,
        show K.add (sum (toSemi K) (fun j => K.mul (esym K l (j + 1)) (pw K t (j + 1))) (rng (l.length + 1)))
            (sum (toSemi K) (fun k => K.mul (K.mul r t) (K.mul (esym K l k) (pw K t k))) (rng (l.length + 1)))
          = sum (toSemi K) (fun j => K.add (K.mul (esym K l (j + 1)) (pw K t (j + 1))) (K.mul (K.mul r t) (K.mul (esym K l j) (pw K t j)))) (rng (l.length + 1))
          from (sum_add (toSemi K) _ _ _).symm]
      apply sum_ext (toSemi K); intro j
      show K.mul (K.add (esym K l (j + 1)) (K.mul r (esym K l j))) (K.mul (pw K t j) t)
        = K.add (K.mul (esym K l (j + 1)) (K.mul (pw K t j) t)) (K.mul (K.mul r t) (K.mul (esym K l j) (pw K t j)))
      lib_ring
    rw [hS, hT, sum_rng_succ (toSemi K) (fun j => K.mul (esym K l (j + 1)) (pw K t (j + 1))) l.length,
      esym_big K l (l.length + 1) (Nat.lt_succ_self _)]
    show _ = K.add (K.mul K.one K.one) _
    rw [esym_zero]
    generalize sum (toSemi K) (fun j => K.mul (esym K l (j + 1)) (pw K t (j + 1))) (rng l.length) = S
    show K.mul (K.add K.one (K.mul r t)) (K.add (K.mul K.one K.one) S)
      = K.add (K.mul K.one K.one) (K.add (K.add S (K.mul K.zero (pw K t (l.length + 1)))) (K.mul (K.mul r t) (K.add (K.mul K.one K.one) S)))
    lib_ring

end LibVietaGen

#print axioms LibVietaGen.esym_big
#print axioms LibVietaGen.vieta_gen

#print axioms LibVietaGen.esym_zero
#print axioms LibVietaGen.sum_shift1
