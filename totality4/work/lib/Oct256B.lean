/-
  lib/Oct256B.lean — T46 shared library: character sums for v² = w⁵ + w over 𝔽_p (p = 2m+3), part B.

    stepB     Σ_aΣ_b [ab = 1](a/p)((a²+b²)/p) = Σ_u ((u² − 2)/p)·(((u+2)/p) + ((u−2)/p))      ((a, b) ↦ (a+b, a−b))
    w5_sum    Σ_w ((w⁵ + w)/p) = Σ_x ((x³ − 4x² + 2x)/p) + Σ_x ((x³ + 4x² + 2x)/p)
  The second sum is the trace term of 256a (y² = x³ + 4x² + 2x); for p ≡ 1 (mod 4) the two sums are equal.
  With #{y⁸ = t(1−t)³} − #{y⁴ = t(1−t)³} = Σ_w ((w⁵ + w)/p) this is the missing step of agent1 OPEN 256a-split.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.Oct256A

namespace LibOct256B
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLeg LibLegSum LibSqrt LibJac LibOct256A

variable (m : Nat) (hp : Prime1 (k m))
include hp

/-- **Step B.** -/
theorem stepB :
    sum ZK (fun a => sum ZK (fun b => ZK.mul (indK ZK (decide ((znR (k m)).mul a b = (znR (k m)).one)))
        (leg m a * leg m ((znR (k m)).add ((znR (k m)).mul a a) ((znR (k m)).mul b b)))) (allZN m)) (allZN m)
    = sum ZK (fun u => leg m (sub (znR (k m)) ((znR (k m)).mul u u) ((znR (k m)).add (znR (k m)).one (znR (k m)).one))
        * (leg m ((znR (k m)).add u ((znR (k m)).add (znR (k m)).one (znR (k m)).one))
          + leg m (sub (znR (k m)) u ((znR (k m)).add (znR (k m)).one (znR (k m)).one)))) (allZN m) := by
  let F := znR (k m)
  obtain ⟨h, hh⟩ := zp_inv (k m) hp (F.add F.one F.one) (two_ne m)
  let σ : ZN (k m) × ZN (k m) → ZN (k m) × ZN (k m) := fun q => (F.mul h (F.add q.1 q.2), F.mul h (sub F q.1 q.2))
  let τ : ZN (k m) × ZN (k m) → ZN (k m) × ZN (k m) := fun q => (F.add q.1 q.2, sub F q.1 q.2)
  have hst : ∀ q, σ (τ q) = q := by
    intro q
    apply LibQuad.pext
    · show F.mul h (F.add (F.add q.1 q.2) (sub F q.1 q.2)) = q.1
      lib_lc F [hh] [q.1]
    · show F.mul h (sub F (F.add q.1 q.2) (sub F q.1 q.2)) = q.2
      lib_lc F [hh] [q.2]
  have hts : ∀ q, τ (σ q) = q := by
    intro q
    apply LibQuad.pext
    · show F.add (F.mul h (F.add q.1 q.2)) (F.mul h (sub F q.1 q.2)) = q.1
      lib_lc F [hh] [q.1]
    · show sub F (F.mul h (F.add q.1 q.2)) (F.mul h (sub F q.1 q.2)) = q.2
      lib_lc F [hh] [q.2]
  let f : ZN (k m) × ZN (k m) → Int := fun q => ZK.mul (indK ZK (decide (F.mul q.1 q.2 = F.one)))
    (leg m q.1 * leg m (F.add (F.mul q.1 q.1) (F.mul q.2 q.2)))
  let four := F.add (F.add F.one F.one) (F.add F.one F.one)
  let g : ZN (k m) × ZN (k m) → Int := fun q => ZK.mul (indK ZK (decide (F.mul q.2 q.2 = sub F (F.mul q.1 q.1) four)))
    (leg m (F.mul h (F.add q.1 q.2)) * leg m (sub F (F.mul q.1 q.1) (F.add F.one F.one)))
  have hall := onehot_prodL ZK (allZN m) (onehot_allZN m ZK)
  have pt : ∀ q, f (σ q) = g q := by
    intro q
    show ZK.mul (indK ZK (decide (F.mul (F.mul h (F.add q.1 q.2)) (F.mul h (sub F q.1 q.2)) = F.one)))
        (leg m (F.mul h (F.add q.1 q.2)) * leg m (F.add (F.mul (F.mul h (F.add q.1 q.2)) (F.mul h (F.add q.1 q.2)))
          (F.mul (F.mul h (sub F q.1 q.2)) (F.mul h (sub F q.1 q.2)))))
      = ZK.mul (indK ZK (decide (F.mul q.2 q.2 = sub F (F.mul q.1 q.1) four)))
        (leg m (F.mul h (F.add q.1 q.2)) * leg m (sub F (F.mul q.1 q.1) (F.add F.one F.one)))
    have hiff1 : F.mul (F.mul h (F.add q.1 q.2)) (F.mul h (sub F q.1 q.2)) = F.one → F.mul q.2 q.2 = sub F (F.mul q.1 q.1) four := by
      intro e
      show _ = sub F (F.mul q.1 q.1) (F.add (F.add F.one F.one) (F.add F.one F.one))
      lib_lc F [e, hh] [F.neg (F.add (F.add F.one F.one) (F.add F.one F.one)),
        F.mul (sub F (F.mul q.1 q.1) (F.mul q.2 q.2)) (F.add (F.add h h) F.one)]
    have hiff2 : F.mul q.2 q.2 = sub F (F.mul q.1 q.1) four → F.mul (F.mul h (F.add q.1 q.2)) (F.mul h (sub F q.1 q.2)) = F.one := by
      intro e
      lib_lc F [e, hh] [F.neg (F.mul h h), F.add (F.add h h) F.one]
    rw [LibGS.decide_congr hiff1 hiff2]
    cases hd : decide (F.mul q.2 q.2 = sub F (F.mul q.1 q.1) four) with
    | false => show (0 : Int) * _ = 0 * _; lib_int
    | true =>
      have e := of_decide_eq_true hd
      have e2 : F.add (F.mul (F.mul h (F.add q.1 q.2)) (F.mul h (F.add q.1 q.2)))
          (F.mul (F.mul h (sub F q.1 q.2)) (F.mul h (sub F q.1 q.2))) = sub F (F.mul q.1 q.1) (F.add F.one F.one) := by
        lib_lc F [e, hh] [F.add (F.mul h h) (F.mul h h), F.mul (sub F (F.mul q.1 q.1) (F.add F.one F.one)) (F.add (F.add h h) F.one)]
      rw [e2]
  calc _ = sum ZK f (prodL (allZN m)) := (sum_prodL ZK f (allZN m)).symm
    _ = sum ZK (fun q => f (σ q)) (prodL (allZN m)) := (reindex_bij ZK _ hall σ τ hst hts f).symm
    _ = sum ZK g (prodL (allZN m)) := sum_ext ZK _ _ pt _
    _ = sum ZK (fun u => sum ZK (fun y => g (u, y)) (allZN m)) (allZN m) := sum_prodL ZK g _
    _ = _ := by
      apply sum_ext ZK
      intro u
      have hm : ∀ y, g (u, y) = ZK.mul (ZK.mul (indK ZK (decide (F.mul y y = sub F (F.mul u u) four)))
          (leg m (F.mul h (F.add u y)))) (leg m (sub F (F.mul u u) (F.add F.one F.one))) := by
        intro y; exact (ZK.mul_assoc _ _ _).symm
      rw [sum_ext ZK _ _ hm, ← sum_mul ZK, stepC m hp h hh u]
      exact ZK.mul_comm _ _

omit hp in
theorem shift_sum (c : ZN (k m)) (G : ZN (k m) → Int) :
    sum ZK (fun x => G ((znR (k m)).add x c)) (allZN m) = sum ZK G (allZN m) :=
  reindex_bij ZK _ (onehot_allZN m ZK) (fun x => (znR (k m)).add x c) (fun x => sub (znR (k m)) x c)
    (fun x => by show (znR (k m)).add (sub (znR (k m)) x c) c = x; lib_ring)
    (fun x => by show sub (znR (k m)) ((znR (k m)).add x c) c = x; lib_ring) G

/-- **Σ_w ((w⁵ + w)/p) = Σ_x ((x³ − 4x² + 2x)/p) + Σ_x ((x³ + 4x² + 2x)/p)** over 𝔽_p, p = 2m+3 prime. -/
theorem w5_sum :
    sum ZK (fun w => leg m ((znR (k m)).add ((znR (k m)).mul w ((znR (k m)).mul ((znR (k m)).mul w w) ((znR (k m)).mul w w))) w)) (allZN m)
    = sum ZK (fun x => leg m ((znR (k m)).mul x ((znR (k m)).add (sub (znR (k m)) ((znR (k m)).mul x x)
          ((znR (k m)).mul ((znR (k m)).add ((znR (k m)).add (znR (k m)).one (znR (k m)).one) ((znR (k m)).add (znR (k m)).one (znR (k m)).one)) x))
          ((znR (k m)).add (znR (k m)).one (znR (k m)).one)))) (allZN m)
      + sum ZK (fun x => leg m ((znR (k m)).mul x ((znR (k m)).add ((znR (k m)).add ((znR (k m)).mul x x)
          ((znR (k m)).mul ((znR (k m)).add ((znR (k m)).add (znR (k m)).one (znR (k m)).one) ((znR (k m)).add (znR (k m)).one (znR (k m)).one)) x))
          ((znR (k m)).add (znR (k m)).one (znR (k m)).one)))) (allZN m) := by
  let F := znR (k m)
  let two := F.add F.one F.one
  rw [stepA m hp, stepB m hp]
  have hsplit : ∀ u, leg m (sub F (F.mul u u) two) * (leg m (F.add u two) + leg m (sub F u two))
      = ZK.add (leg m (F.mul (F.add u two) (sub F (F.mul u u) two))) (leg m (F.mul (sub F u two) (sub F (F.mul u u) two))) := by
    intro u
    rw [leg_mul m hp, leg_mul m hp]
    show _ = (_ : Int) * _ + (_ : Int) * _; lib_int
  rw [sum_ext ZK _ _ hsplit, sum_add ZK]
  let G1 : ZN (k m) → Int := fun u => leg m (F.mul (F.add u two) (sub F (F.mul u u) two))
  let G2 : ZN (k m) → Int := fun u => leg m (F.mul (sub F u two) (sub F (F.mul u u) two))
  have e1 : sum ZK (fun x => leg m (F.mul x (F.add (sub F (F.mul x x) (F.mul (F.add two two) x)) two))) (allZN m)
      = sum ZK G1 (allZN m) :=
    (sum_ext ZK _ _ (fun x => congrArg (leg m) (by
      show _ = F.mul (F.add (F.add x (F.neg two)) two) (sub F (F.mul (F.add x (F.neg two)) (F.add x (F.neg two))) two)
      lib_ring)) _).trans (shift_sum m (F.neg two) G1)
  have e2 : sum ZK (fun x => leg m (F.mul x (F.add (F.add (F.mul x x) (F.mul (F.add two two) x)) two))) (allZN m)
      = sum ZK G2 (allZN m) :=
    (sum_ext ZK _ _ (fun x => congrArg (leg m) (by
      show _ = F.mul (sub F (F.add x two) two) (sub F (F.mul (F.add x two) (F.add x two)) two)
      lib_ring)) _).trans (shift_sum m two G2)
  show ZK.add (sum ZK G1 (allZN m)) (sum ZK G2 (allZN m)) = _
  rw [e1, e2]; rfl

end LibOct256B

#print axioms LibOct256B.stepB
#print axioms LibOct256B.w5_sum

#print axioms LibOct256B.shift_sum
