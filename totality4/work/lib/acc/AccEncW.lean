/-
  lib/acc/AccEncW.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the concatenated code as a
  binary word. encW n t p lists, for every outer point x < n+1 and mask w ∈ {0,1}^t, the bit bitC n t p x w
  (outer Reed–Solomon symbol p(x), inner Hadamard bit). The word agreement of two codewords is the sum over outer
  points of the agreeing masks (agr_encW), so 2·agr ≤ 2^t·((n+1) + #{x : p(x) = p'(x)}) (encW_agr2) and, for
  different coefficient lists over the prime field, agr + 1 ≤ 2^t·(k m + 1 + kk) (encW_ne).
    bindB, encW, len_app, agr_app, agr_mpN, len_bindB, len_encW, agr_encW, encW_agr2, encW_ne
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAdvice
import lib.acc.AccConcatAgr

namespace LibAccEncW
open LibMod LibAccSmallBias LibAccEwSplit LibAccEwHit LibAccEwProb LibAccEwParity LibAccPrgLink LibAccNWGen LibAccNWSeed
open LibAccNWPolys LibAccNWDesSeed LibAccHadAgree LibAccConcatPos LibZp LibFFInst LibAccConcatAgr LibAccJohnson1

def bindB (f : Nat → List Bool) : List Nat → List Bool
  | [] => []
  | x :: xs => f x ++ bindB f xs

def encW (n t : Nat) (p : List Nat) : List Bool := bindB (fun x => mpN (fun w => bitC n t p x w) (cube t)) (rng (n + 1))

theorem agr_app : ∀ (u v u' v' : List Bool), u.length = v.length → agr (u ++ u') (v ++ v') = agr u v + agr u' v'
  | [], [], u', v', _ => (Nat.zero_add _).symm
  | [], _ :: _, _, _, h => Nat.noConfusion h
  | _ :: _, [], _, _, h => Nat.noConfusion h
  | a :: u, b :: v, u', v', h => by
    show eqb a b + agr (u ++ u') (v ++ v') = (eqb a b + agr u v) + agr u' v'
    rw [agr_app u v u' v' (Nat.succ.inj h)]
    generalize eqb a b = e; generalize agr u v = x; generalize agr u' v' = y; lib_nat

theorem agr_mpN (f g : List Bool → Bool) : ∀ ws : List (List Bool),
    agr (mpN f ws) (mpN g ws) = cntT (fun w => !xor (f w) (g w)) ws
  | [] => rfl
  | w :: ws => by
    show eqb (f w) (g w) + agr (mpN f ws) (mpN g ws) = cntT (fun w => !xor (f w) (g w)) ws + (match !xor (f w) (g w) with | true => 1 | false => 0)
    rw [agr_mpN f g ws]
    have e : eqb (f w) (g w) = (match !xor (f w) (g w) with | true => 1 | false => 0) := by
      cases f w <;> cases g w <;> rfl
    rw [e]; exact Nat.add_comm _ _

theorem len_app : ∀ (u v : List Bool), (u ++ v).length = u.length + v.length
  | [], v => (Nat.zero_add _).symm
  | _ :: u, v => by
    show (u ++ v).length + 1 = (u.length + 1) + v.length
    rw [len_app u v]; generalize u.length = a; generalize v.length = b; lib_nat

theorem len_bindB (f : Nat → List Bool) (c : Nat) (hf : ∀ x, (f x).length = c) : ∀ xs : List Nat,
    (bindB f xs).length = xs.length * c
  | [] => (Nat.zero_mul c).symm
  | x :: xs => by
    show (f x ++ bindB f xs).length = (xs.length + 1) * c
    rw [len_app, hf x, len_bindB f c hf xs]
    generalize xs.length = l; lib_nat

theorem len_encW (n t : Nat) (p : List Nat) : (encW n t p).length = (n + 1) * 2 ^ t := by
  unfold encW
  rw [len_bindB _ (2 ^ t) (fun x => by rw [len_mpN, LibAccEwAvg.len_cube]), len_rng]

theorem agr_bindB (n t : Nat) (p p' : List Nat) : ∀ xs : List Nat,
    agr (bindB (fun x => mpN (fun w => bitC n t p x w) (cube t)) xs) (bindB (fun x => mpN (fun w => bitC n t p' x w) (cube t)) xs)
      = sumS (fun x => cntT (fun w => !xor (bitC n t p x w) (bitC n t p' x w)) (cube t)) xs
  | [] => rfl
  | x :: xs => by
    show agr (mpN (fun w => bitC n t p x w) (cube t) ++ bindB (fun x => mpN (fun w => bitC n t p x w) (cube t)) xs)
        (mpN (fun w => bitC n t p' x w) (cube t) ++ bindB (fun x => mpN (fun w => bitC n t p' x w) (cube t)) xs) = _
    rw [agr_app _ _ _ _ (by rw [len_mpN, len_mpN]), agr_mpN, agr_bindB n t p p' xs]
    rfl

theorem agr_encW (n t : Nat) (p p' : List Nat) :
    agr (encW n t p) (encW n t p') = sumS (fun x => cntT (fun w => !xor (bitC n t p x w) (bitC n t p' x w)) (cube t)) (rng (n + 1)) :=
  agr_bindB n t p p' (rng (n + 1))

/-- **Agreement of two codewords of the concatenated code.** -/
theorem encW_agr2 (n t : Nat) (hT : n + 1 ≤ 2 ^ t) (p p' : List Nat) :
    2 * agr (encW n t p) (encW n t p') ≤ 2 ^ t * ((n + 1) + (agrQ n p p' (rng (n + 1))).length) := by
  rw [agr_encW, ← LibAccNWAdv.sum_mul_l]
  refine Nat.le_trans (sum_le _ _ _ (fun x _ => had_x n t hT p p' x)) ?_
  rw [sum_mul_one, sum_eqB, len_rng]
  exact Nat.le_refl _

/-- **Different coefficient lists agree in fewer than 2^t·(k m + 1 + kk) places.** -/
theorem encW_ne (m : Nat) (hp : Prime1 (LibEulerCrit.k m)) (kk t : Nat) (hT : LibEulerCrit.k m + 1 ≤ 2 ^ (t + 1))
    (pi pj : List Nat) (hl : pi.length = kk) (hl' : pj.length = kk)
    (hc : ∀ c, c ∈ pi → c < LibEulerCrit.k m + 1) (hc' : ∀ c, c ∈ pj → c < LibEulerCrit.k m + 1) (hne : pj ≠ pi) :
    agr (encW (LibEulerCrit.k m) (t + 1) pi) (encW (LibEulerCrit.k m) (t + 1) pj) + 1 ≤
      2 ^ t * (LibEulerCrit.k m + 1 + kk) := by
  have hA := LibAccNWDesignQ.design_ne m hp kk pi pj hl hl' hc hc' hne
  have h2 := encW_agr2 (LibEulerCrit.k m) (t + 1) hT pi pj
  generalize agr (encW (LibEulerCrit.k m) (t + 1) pi) (encW (LibEulerCrit.k m) (t + 1) pj) = L at h2 ⊢
  generalize (agrQ (LibEulerCrit.k m) pi pj (rng (LibEulerCrit.k m + 1))).length = A at h2 hA
  have hc1 : 1 ≤ 2 ^ t := LibAccEwParam.one_le_pow 2 (by decide) t
  have e2 : 2 ^ (t + 1) * (LibEulerCrit.k m + 1 + A) = 2 * (2 ^ t * (LibEulerCrit.k m + 1 + A)) := by
    show 2 ^ t * 2 * (LibEulerCrit.k m + 1 + A) = _
    generalize 2 ^ t = c; generalize LibEulerCrit.k m = K; lib_nat
  rw [e2] at h2
  have h3 : L ≤ 2 ^ t * (LibEulerCrit.k m + 1 + A) := half_le L 1 _ (by
    have e : 2 * 1 * (2 ^ t * (LibEulerCrit.k m + 1 + A)) = 2 * (2 ^ t * (LibEulerCrit.k m + 1 + A)) := by
      generalize 2 ^ t * (LibEulerCrit.k m + 1 + A) = z; lib_nat
    rw [e]; exact h2) |> fun h => by
      have e : 1 * (2 ^ t * (LibEulerCrit.k m + 1 + A)) = 2 ^ t * (LibEulerCrit.k m + 1 + A) := Nat.one_mul _
      rw [e] at h; exact h
  have h4 : 2 ^ t * (LibEulerCrit.k m + 1 + A) + 1 ≤ 2 ^ t * (LibEulerCrit.k m + 1 + A) + 2 ^ t := Nat.add_le_add_left hc1 _
  have h5 : 2 ^ t * (LibEulerCrit.k m + 1 + A) + 2 ^ t = 2 ^ t * (LibEulerCrit.k m + 1 + (A + 1)) := by
    generalize 2 ^ t = c; generalize LibEulerCrit.k m = K; lib_nat
  exact Nat.le_trans (Nat.add_le_add_right h3 1) (Nat.le_trans h4 (Nat.le_trans (Nat.le_of_eq h5)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hA _))))

end LibAccEncW

#print axioms LibAccEncW.agr_app
#print axioms LibAccEncW.agr_mpN
#print axioms LibAccEncW.len_app
#print axioms LibAccEncW.len_bindB
#print axioms LibAccEncW.len_encW
#print axioms LibAccEncW.agr_bindB
#print axioms LibAccEncW.agr_encW
#print axioms LibAccEncW.encW_agr2
#print axioms LibAccEncW.encW_ne
