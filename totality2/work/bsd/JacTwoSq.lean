/-
  bsd/JacTwoSq.lean — BSD goal BB-1h (Jacobsthal's identity for y^2 = x^3 - x): with
  phi(n) = sum_x (x (x^2 + n) / p) (bsd/JacTwist) and a quadratic non-residue g modulo the odd prime p,
      phi(-1)^2 + phi(-g)^2 = 2 p (1 + (-1/p))                                                  (two_sq_phi)
  and since a_p(E32) = -phi(-1),
      a_p(E32)^2 + b^2 = 2 p (1 + (-1/p)) for b = phi(-g)                                        (two_sq_ap)
  so at p = 1 mod 4 the trace is twice one of the two squares of p = a^2 + b^2 (Jacobsthal), and at p = 3 mod 4 it
  is 0. The proof: the twist rule phi(u t^2) = (t/p) phi(u) gives sum_t phi(u t^2)^2 = (p - 1) phi(u)^2 for every u
  (tw_sum_u); reindexing by squares (JacHasse.sq_reindex) and by n -> g n turns u = -1 and u = -g into the sums of
  phi(-n)^2 weighted by 1 + (n/p) and 1 - (n/p) (nonres_sum), which add up to twice the moment of bsd/JacMoment.
    twist_sq_u, tw_sum_u   the twist sums for any u
    nonres_sum             the non-residue half
    two_sq_phi, two_sq_ap  Jacobsthal's identity
  Lean 4 core plus bsd/JacHasse, lib/NonRes, lib/IntOrder. Proofs by hand.
-/
import bsd.JacHasse
import lib.NonRes
import lib.IntOrder

namespace JacTwoSq
open DetChain LibRing LibSum LibSemi LibMod LibZp LibEulerCrit LibLeg LibLegSum LibSqrt LibQuadSum LibChar JacTwist JacHasse

/-- **phi(u t^2)^2 = (1 - [t = 0]) phi(u)^2.** -/
theorem twist_sq_u (m : Nat) (hp : Prime1 (k m)) (u t : ZN (k m)) :
    ZK.mul (phi m ((znR (k m)).mul u ((znR (k m)).mul t t))) (phi m ((znR (k m)).mul u ((znR (k m)).mul t t)))
      = ZK.mul (ZK.add 1 (ZK.mul (-1) (indK ZK (decide (t = (znR (k m)).zero))))) (ZK.mul (phi m u) (phi m u)) := by
  by_cases ht : t = (znR (k m)).zero
  · rw [decide_eq_true ht, ht,
      show (znR (k m)).mul u ((znR (k m)).mul (znR (k m)).zero (znR (k m)).zero) = (znR (k m)).zero by lib_ring, phi_zero m hp]
    generalize (phi m u) = c
    show (0 : Int) * 0 = (1 + -1 * 1) * (c * c)
    lib_int
  · rw [decide_eq_false ht, phi_twist m hp u t ht]
    have s := leg_sq m hp t ht
    rw [leg_mul m hp] at s
    revert s
    generalize leg m t = a
    generalize (phi m u) = c
    intro s
    show a * c * (a * c) = (1 + -1 * 0) * (c * c)
    have e : a * c * (a * c) = (a * a) * (c * c) := by lib_int
    rw [e, s]
    lib_int

/-- **sum_t phi(u t^2)^2 = (p - 1) phi(u)^2.** -/
theorem tw_sum_u (m : Nat) (hp : Prime1 (k m)) (u : ZN (k m)) :
    sum ZK (fun t => ZK.mul (phi m ((znR (k m)).mul u ((znR (k m)).mul t t))) (phi m ((znR (k m)).mul u ((znR (k m)).mul t t)))) (allZN m)
      = ZK.mul (Int.ofNat (k m)) (ZK.mul (phi m u) (phi m u)) := by
  rw [sum_ext ZK _ _ (twist_sq_u m hp u), ← sum_mul, sum_add, ← mul_sum, LibSqrt.cnt_eq]
  have h1 : sum ZK (fun _ => (1 : Int)) (allZN m) = Int.ofNat (allZN m).length := by
    generalize allZN m = l
    induction l with
    | nil => rfl
    | cons a l ih =>
      show (1 : Int) + sum ZK (fun _ => (1 : Int)) l = Int.ofNat (l.length + 1)
      rw [ih]; show (1 : Int) + Int.ofNat l.length = Int.ofNat l.length + 1; lib_int
  rw [h1, LibJac.len_allZN m]
  generalize ZK.mul (phi m u) (phi m u) = c
  show (Int.ofNat (k m) + 1 + -1 * 1) * c = Int.ofNat (k m) * c
  generalize Int.ofNat (k m) = z
  lib_int

theorem nn_to (y : Int) (h : Int.NonNeg y) : ∃ n, y = Int.ofNat n := by
  cases h with
  | mk n => exact ⟨n, rfl⟩

/-- **The non-residue half: sum_n (1 - (n/p)) phi(-n)^2 = (p - 1) phi(-g)^2.** -/
theorem nonres_sum (m : Nat) (hp : Prime1 (k m)) (g : ZN (k m)) (hg0 : g ≠ (znR (k m)).zero) (hg : leg m g = -1) :
    sum ZK (fun n => ZK.mul (ZK.add 1 (ZK.mul (-1) (leg m n))) (ZK.mul (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n)) (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n)))) (allZN m)
      = ZK.mul (Int.ofNat (k m)) (ZK.mul (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) g)) (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) g))) := by
  have E1 := tw_sum_u m hp ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) g)
  have E2 := sq_reindex m hp (fun n => ZK.mul (phi m ((znR (k m)).mul ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) g) n)) (phi m ((znR (k m)).mul ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) g) n)))
  have E3 : sum ZK (fun n => ZK.mul (1 + leg m n) (ZK.mul (phi m ((znR (k m)).mul ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) g) n)) (phi m ((znR (k m)).mul ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) g) n)))) (allZN m)
      = sum ZK (fun n => ZK.mul (ZK.add 1 (ZK.mul (-1) (leg m n))) (ZK.mul (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n)) (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n)))) (allZN m) := by
    have e : ∀ n, ZK.mul (1 + leg m n) (ZK.mul (phi m ((znR (k m)).mul ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) g) n)) (phi m ((znR (k m)).mul ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) g) n)))
        = (fun y => ZK.mul (ZK.add 1 (ZK.mul (-1) (leg m y))) (ZK.mul (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) y)) (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) y)))) ((znR (k m)).mul g n) := by
      intro n
      show ZK.mul (1 + leg m n) (ZK.mul (phi m ((znR (k m)).mul ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) g) n)) (phi m ((znR (k m)).mul ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) g) n)))
        = ZK.mul (ZK.add 1 (ZK.mul (-1) (leg m ((znR (k m)).mul g n)))) (ZK.mul (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) ((znR (k m)).mul g n))) (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) ((znR (k m)).mul g n))))
      have ea : (znR (k m)).mul ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) g) n = ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) ((znR (k m)).mul g n)) := by lib_ring
      rw [ea, leg_mul m hp, hg]
      generalize leg m n = l
      generalize ZK.mul (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) ((znR (k m)).mul g n))) (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) ((znR (k m)).mul g n))) = c
      show (1 + l) * c = (1 + -1 * (-1 * l)) * c
      lib_int
    rw [sum_ext ZK _ _ e]
    exact char_sum_unit m hp LibInt.intR g hg0 (fun y => ZK.mul (ZK.add 1 (ZK.mul (-1) (leg m y))) (ZK.mul (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) y)) (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) y))))
  rw [← E3, ← E2]
  exact E1

/-- **Jacobsthal: phi(-1)^2 + phi(-g)^2 = 2 p (1 + (-1/p)).** -/
theorem two_sq_phi (m : Nat) (hp : Prime1 (k m)) (g : ZN (k m)) (hg0 : g ≠ (znR (k m)).zero) (hg : leg m g = -1) :
    ZK.add (ZK.mul (phi m ((znR (k m)).neg (znR (k m)).one)) (phi m ((znR (k m)).neg (znR (k m)).one))) (ZK.mul (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) g)) (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) g)))
      = ZK.mul 2 (ZK.mul (Int.ofNat (k m + 1)) (ZK.add 1 (leg m ((znR (k m)).neg (znR (k m)).one)))) := by
  have P1 := (sq_reindex m hp (fun n => ZK.mul (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n)) (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n)))).symm.trans (tw_sum m hp)
  have P2 := nonres_sum m hp g hg0 hg
  have S := (char_sum_unit m hp LibInt.intR ((znR (k m)).neg (znR (k m)).one) (CMLegSum.neg_one_ne_zero m) (fun n => ZK.mul (phi m n) (phi m n))).trans
      (JacMoment.moment m hp)
  have L : sum ZK (fun n => ZK.mul (1 + leg m n) (ZK.mul (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n)) (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n)))) (allZN m)
      + sum ZK (fun n => ZK.mul (ZK.add 1 (ZK.mul (-1) (leg m n))) (ZK.mul (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n)) (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n)))) (allZN m)
      = ZK.mul 2 (sum ZK (fun n => ZK.mul (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n)) (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n))) (allZN m)) := by
    show ZK.add (sum ZK _ (allZN m)) (sum ZK _ (allZN m)) = _
    rw [mul_sum, ← sum_add]
    apply sum_ext
    intro n
    generalize ZK.mul (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n)) (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) n)) = G
    generalize leg m n = l
    show (1 + l) * G + (1 + -1 * l) * G = 2 * G
    lib_int
  rw [P1, P2, S] at L
  -- L : k phi(-1)^2 + k phi(-g)^2 = 2 ((k + 1) (k (1 + l)))
  have hs : Int.ofNat (k m + 1) = Int.ofNat (k m) + 1 := rfl
  rw [hs] at L ⊢
  revert L
  generalize ZK.mul (phi m ((znR (k m)).neg (znR (k m)).one)) (phi m ((znR (k m)).neg (znR (k m)).one)) = a
  generalize ZK.mul (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) g)) (phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) g)) = b
  generalize leg m ((znR (k m)).neg (znR (k m)).one) = l
  intro L
  have hk : ∀ D : Int, Int.ofNat (k m) * D = 0 → D = 0 := by
    intro D hD
    have h1 : Int.NonNeg (Int.ofNat (Nat.succ (2 * m + 1)) * D) := by
      show Int.NonNeg (Int.ofNat (k m) * D)
      rw [hD]
      exact Int.NonNeg.mk 0
    have h2 : Int.NonNeg (Int.ofNat (Nat.succ (2 * m + 1)) * (-D)) := by
      show Int.NonNeg (Int.ofNat (k m) * (-D))
      have e : Int.ofNat (k m) * (-D) = -(Int.ofNat (k m) * D) := by lib_int
      rw [e, hD]
      exact Int.NonNeg.mk 0
    exact LibIntOrder.int_antisymm D (nn_to D (nn_cancel (2 * m + 1) D h1)) (nn_to (-D) (nn_cancel (2 * m + 1) (-D) h2))
  revert L
  show Int.ofNat (k m) * a + Int.ofNat (k m) * b = 2 * ((Int.ofNat (k m) + 1) * (Int.ofNat (k m) * (1 + l)))
      → a + b = 2 * ((Int.ofNat (k m) + 1) * (1 + l))
  intro L
  have D0 := hk (a + b - 2 * ((Int.ofNat (k m) + 1) * (1 + l))) (by
    have e : Int.ofNat (k m) * (a + b - 2 * ((Int.ofNat (k m) + 1) * (1 + l)))
        = (Int.ofNat (k m) * a + Int.ofNat (k m) * b) - 2 * ((Int.ofNat (k m) + 1) * (Int.ofNat (k m) * (1 + l))) := by
      lib_int
    rw [e, L]
    lib_int)
  have e2 : a + b = (a + b - 2 * ((Int.ofNat (k m) + 1) * (1 + l))) + 2 * ((Int.ofNat (k m) + 1) * (1 + l)) := by lib_int
  rw [e2, D0]
  lib_int

/-- **Jacobsthal for the trace: a_p(E32)^2 + b^2 = 2 p (1 + (-1/p)) with b = phi(-g).** -/
theorem two_sq_ap (m : Nat) (hp : Prime1 (k m)) :
    ∃ b : Int, Open.BSDF.ap BB1Stmt.e32 (k m + 1) * Open.BSDF.ap BB1Stmt.e32 (k m + 1) + b * b
      = 2 * (Int.ofNat (k m + 1) * (1 + leg m ((znR (k m)).neg (znR (k m)).one))) := by
  obtain ⟨g, hg0, hg1⟩ := LibNonRes.nonres_exists m hp
  have hg := leg_neg m hg0 hg1
  have fe : ∀ x, CMLegSum.fcm m x = (znR (k m)).mul x ((znR (k m)).add ((znR (k m)).mul x x) ((znR (k m)).neg (znR (k m)).one)) := by
    intro x
    rw [ApHasse32.fcm_legF]
    unfold LibLegHasse.legF sub
    lib_ring
  have ea : Open.BSDF.ap BB1Stmt.e32 (k m + 1) = -(phi m ((znR (k m)).neg (znR (k m)).one)) := by
    rw [ApHasse32.ap_leg m hp]
    unfold phi
    rw [sum_ext ZK _ _ (fun x => congrArg (leg m) (fe x))]
  refine ⟨phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) g), ?_⟩
  have T := two_sq_phi m hp g hg0 hg
  rw [ea]
  revert T
  generalize phi m ((znR (k m)).neg (znR (k m)).one) = c
  generalize phi m ((znR (k m)).mul ((znR (k m)).neg (znR (k m)).one) g) = d
  generalize leg m ((znR (k m)).neg (znR (k m)).one) = l
  intro T
  have e : -c * -c + d * d = c * c + d * d := by lib_int
  rw [e]
  exact T

end JacTwoSq

#print axioms JacTwoSq.twist_sq_u
#print axioms JacTwoSq.tw_sum_u
#print axioms JacTwoSq.nn_to
#print axioms JacTwoSq.nonres_sum
#print axioms JacTwoSq.two_sq_phi
#print axioms JacTwoSq.two_sq_ap
