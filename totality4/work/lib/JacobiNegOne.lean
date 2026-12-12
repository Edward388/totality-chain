/-
  lib/JacobiNegOne.lean — T46 shared library (G1702–G1704): Jacobi sums of characters of order ℓ are ≡ −1 (mod π²)
  (p = k m + 1 prime, ℓ = n + 2 prime with ℓ ∣ p − 1, n ≥ 1, π = 1 − ζ, χ_a(x) = ζ^(a·log_g x)).

    prim_shift      α ≡ c (mod π²), ℓ ∣ c − c′ ⇒ α ≡ c′
    prim_pi         α ≡ c (mod π²), α = c′ + πB ⇒ ℓ ∣ c − c′
    lin_chi         χ_a(x) = [x ≠ 0] + π·(a·dx(x)) + π²R,  dx(x) = −log x (x ≠ 0)
    dlog_sum_ell    ℓ ∣ Σ_{x ≠ 0} log_g x      (read Σ χ_1 = 0 modulo π²)
    jacobi_neg_one  J(χ_a, χ_b) ≡ −1 (mod π²)
    jacobi_norm_one N(J(χ_a, χ_b)) ≡ 1 (mod ℓ)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.LinPi
import lib.JacobiFull
import lib.JacobiEps
import lib.WeierChangeCount
import lib.FFInst

namespace LibJacobiNegOne
open DetChain LibRing LibSum LibSemi LibTPoly LibKumFrob LibMonicQuot LibPhiRed LibSigmaPhi LibMod LibEulerCrit
  LibZp LibOrd LibLegSum LibGaussJacobi LibIndChar LibPrimaryMul LibLinPi

section Prim
variable (n : Nat) (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2))

theorem mono_sub (c c' : Int) : mono LibInt.intR n 0 (LibInt.intR.add c (LibInt.intR.neg c'))
    = (phiR n).add (mono LibInt.intR n 0 c) ((phiR n).neg (mono LibInt.intR n 0 c')) :=
  have hm := LibNormHom.c0_hom LibInt.intR n (phig n) (phig_supp n)
  (hm.2.2.1 c _).trans (congrArg ((phiR n).add (mono LibInt.intR n 0 c)) (LibFrobCyc.hom_neg LibInt.intR (phiR n) _ hm c'))

include hn hl in
theorem prim_shift (α : TP Int n) (c c' : Int) (h : Prim n α c)
    (hd : ∃ q : Int, LibInt.intR.add c (LibInt.intR.neg c') = LibInt.intR.mul q (Int.ofNat (n + 2))) : Prim n α c' := by
  obtain ⟨R, hR⟩ := h
  have hm := LibNormHom.c0_hom LibInt.intR n (phig n) (phig_supp n)
  obtain ⟨S, hS⟩ := LibPiCong.pi_sq_int n hn hl (mono LibInt.intR n 0 (LibInt.intR.add c (LibInt.intR.neg c'))) (phiR n).zero _ hd (by
    generalize mono LibInt.intR n 0 (LibInt.intR.add c (LibInt.intR.neg c')) = D; lib_ring)
  refine ⟨(phiR n).add S R, ?_⟩
  have e : mono LibInt.intR n 0 c = (phiR n).add (mono LibInt.intR n 0 c') (mono LibInt.intR n 0 (LibInt.intR.add c (LibInt.intR.neg c'))) := by
    rw [mono_sub n]
    generalize mono LibInt.intR n 0 c = C; generalize mono LibInt.intR n 0 c' = C'; lib_ring
  rw [hR, e, hS]; generalize mono LibInt.intR n 0 c' = C'; generalize LibNormOneMinus.oneSubT n = P; lib_ring

include hn hl in
theorem prim_pi (α B : TP Int n) (c c' : Int) (h : Prim n α c)
    (hB : α = (phiR n).add (mono LibInt.intR n 0 c') ((phiR n).mul (LibNormOneMinus.oneSubT n) B)) :
    ∃ q : Int, LibInt.intR.add c (LibInt.intR.neg c') = LibInt.intR.mul q (Int.ofNat (n + 2)) := by
  obtain ⟨R, hR⟩ := h
  have hm := LibNormHom.c0_hom LibInt.intR n (phig n) (phig_supp n)
  refine LibPiAdic.pi_int n hn hl _ ⟨(phiR n).add B ((phiR n).neg ((phiR n).mul (LibNormOneMinus.oneSubT n) R)), ?_⟩
  rw [mono_sub n]
  have k := hR.symm.trans hB
  have e : mono LibInt.intR n 0 c = (phiR n).add ((phiR n).add (mono LibInt.intR n 0 c)
      ((phiR n).mul ((phiR n).mul (LibNormOneMinus.oneSubT n) (LibNormOneMinus.oneSubT n)) R))
      ((phiR n).neg ((phiR n).mul ((phiR n).mul (LibNormOneMinus.oneSubT n) (LibNormOneMinus.oneSubT n)) R)) := by
    generalize mono LibInt.intR n 0 c = C; lib_ring
  show (phiR n).add (mono LibInt.intR n 0 c) _ = _
  rw [e, k]; generalize mono LibInt.intR n 0 c' = C'; generalize LibNormOneMinus.oneSubT n = P; lib_ring

theorem pw_neg_one_even : ∀ j, pw LibInt.intR (LibInt.intR.neg LibInt.intR.one) (2 * j) = LibInt.intR.one
  | 0 => rfl
  | j + 1 => by
    show LibInt.intR.mul (LibInt.intR.mul (pw LibInt.intR (LibInt.intR.neg LibInt.intR.one) (2 * j)) _) _ = _
    rw [pw_neg_one_even j]; rfl

end Prim

variable (n m : Nat)

def dx (g x : ZN (k m)) : Int :=
  cond (decide (x = (znR (k m)).zero)) LibInt.intR.zero (LibInt.intR.neg (Int.ofNat (LibDLog.dlog (znR (k m)) g (k m) x)))

def cx (x : ZN (k m)) : Int := cond (decide (x = (znR (k m)).zero)) LibInt.intR.zero LibInt.intR.one

theorem lin_chi (a : Nat) (g x : ZN (k m)) :
    Lin n (chiA n m a g x) (cx m x) (LibInt.intR.mul (Int.ofNat a) (dx m g x)) := by
  cases decZN (k m) x (znR (k m)).zero with
  | isTrue hx =>
    rw [hx, chiA_zero]; unfold cx dx; rw [decide_eq_true rfl]
    exact lin_cast n _ _ _ _ _ (lin_zero n) rfl (by show LibInt.intR.zero = LibInt.intR.mul (Int.ofNat a) LibInt.intR.zero; generalize Int.ofNat a = u; lib_ring)
  | isFalse hx =>
    rw [chiA_val n m a g x hx]; unfold cx dx; rw [decide_eq_false hx]
    refine lin_cast n _ _ _ _ _ (lin_tpow n (a * LibDLog.dlog (znR (k m)) g (k m) x)) rfl ?_
    show LibInt.intR.neg (LibInt.intR.mul (Int.ofNat a) (Int.ofNat (LibDLog.dlog (znR (k m)) g (k m) x))) = _
    generalize Int.ofNat a = u; generalize Int.ofNat (LibDLog.dlog (znR (k m)) g (k m) x) = v
    show _ = LibInt.intR.mul u (LibInt.intR.neg v); lib_ring

variable (hn : 1 ≤ n) (hl : LibPrimePow.Prime (n + 2)) (hp : Prime1 (k m)) (M : Nat) (hM : k m = (n + 2) * M)
  (g : ZN (k m)) (hg : g ≠ (znR (k m)).zero) (ho : IsOrd (toSemi (znR (k m))) g (k m))
  (hgen : ∀ x, x ≠ (znR (k m)).zero → ∃ j, j < k m ∧ pw (znR (k m)) g j = x)

include hp hg ho hgen in
theorem dx_one : dx m g (znR (k m)).one = LibInt.intR.zero := by
  have h10 : (znR (k m)).one ≠ (znR (k m)).zero := LibFpData.one_ne m
  unfold dx; rw [decide_eq_false h10]
  have hpos : 0 < k m := Nat.succ_pos _
  obtain ⟨e1, e2⟩ := LibDLog.dlog_spec (znR (k m)) g (k m) (znR (k m)).one (hgen _ h10)
  have hd : LibDLog.dlog (znR (k m)) g (k m) (znR (k m)).one = 0 :=
    LibDLog.pw_inj (znR (k m)) (zp_noZD (k m) hp) hg ho e2 hpos (e1.trans rfl)
  show LibInt.intR.neg (Int.ofNat (LibDLog.dlog (znR (k m)) g (k m) (znR (k m)).one)) = _
  rw [hd]; rfl

include hn hl hp hM hg ho hgen in
/-- **ℓ ∣ Σ_{x ≠ 0} log_g x.** -/
theorem dlog_sum_ell : ∃ q : Int, sum (toSemi LibInt.intR) (dx m g) (allZN m) = LibInt.intR.mul q (Int.ofNat (n + 2)) := by
  have h2 : 2 < n + 2 := Nat.add_lt_add_right hn 2
  have sa := LibJacobiFull.chiA_sum n m hn hl hp M hM g hg ho hgen 1 0 1 (by lib_nat) (Nat.succ_pos 0)
    (Nat.lt_trans (Nat.succ_lt_succ (Nat.succ_pos 0)) h2)
  have L := lin_sum n (chiA n m 1 g) (cx m) (fun x => LibInt.intR.mul (Int.ofNat 1) (dx m g x)) (fun x => lin_chi n m 1 g x) (allZN m)
  rw [sa] at L
  obtain ⟨q, hq⟩ := (lin_digit n hn hl _ _ L).2
  exact ⟨q, (sum_ext (toSemi LibInt.intR) _ _ (fun x => by
    show dx m g x = LibInt.intR.mul LibInt.intR.one (dx m g x); generalize dx m g x = u; lib_ring) _).trans hq⟩

include hn hl hp hM hg ho hgen in
/-- **J(χ_a, χ_b) ≡ −1 (mod π²).** -/
theorem jacobi_neg_one (a b : Nat) :
    Prim n (J (znR (k m)) (phiR n) (allZN m) (chiA n m a g) (chiA n m b g)) (LibInt.intR.neg LibInt.intR.one) := by
  let F := znR (k m)
  have L := lin_sum n (fun x => (phiR n).mul (chiA n m a g x) (chiA n m b g (F.add F.one (F.neg x))))
    (fun x => LibInt.intR.mul (cx m x) (cx m (F.add F.one (F.neg x))))
    (fun x => LibInt.intR.add (LibInt.intR.mul (cx m x) (LibInt.intR.mul (Int.ofNat b) (dx m g (F.add F.one (F.neg x)))))
      (LibInt.intR.mul (cx m (F.add F.one (F.neg x))) (LibInt.intR.mul (Int.ofNat a) (dx m g x))))
    (fun x => lin_mul n _ _ _ _ _ _ (lin_chi n m a g x) (lin_chi n m b g _)) (allZN m)
  have d1 := dx_one m hp g hg ho hgen
  have hd : ∀ x, LibInt.intR.add (LibInt.intR.mul (cx m x) (LibInt.intR.mul (Int.ofNat b) (dx m g (F.add F.one (F.neg x)))))
      (LibInt.intR.mul (cx m (F.add F.one (F.neg x))) (LibInt.intR.mul (Int.ofNat a) (dx m g x)))
      = LibInt.intR.add (LibInt.intR.mul (Int.ofNat b) (dx m g (F.add F.one (F.neg x)))) (LibInt.intR.mul (Int.ofNat a) (dx m g x)) := fun x => by
    cases decZN (k m) x F.zero with
    | isTrue hx =>
      rw [hx, show F.add F.one (F.neg F.zero) = F.one by lib_ring, d1]
      have : dx m g F.zero = LibInt.intR.zero := by unfold dx; rw [decide_eq_true rfl]; rfl
      rw [this]; generalize cx m F.zero = u; generalize cx m F.one = v; generalize Int.ofNat a = A; generalize Int.ofNat b = B; lib_ring
    | isFalse hx =>
      have c1 : cx m x = LibInt.intR.one := by unfold cx; rw [decide_eq_false hx]; rfl
      cases decZN (k m) (F.add F.one (F.neg x)) F.zero with
      | isTrue h1 =>
        have hx1 : x = F.one := by
          have : x = F.neg (F.add (F.add F.one (F.neg x)) (F.neg F.one)) := by lib_ring
          rw [this, h1]; lib_ring
        have : dx m g F.zero = LibInt.intR.zero := by unfold dx; rw [decide_eq_true rfl]; rfl
        rw [c1, h1, this, hx1, d1]; generalize cx m F.zero = u; generalize Int.ofNat a = A; generalize Int.ofNat b = B; lib_ring
      | isFalse h1 =>
        have c2 : cx m (F.add F.one (F.neg x)) = LibInt.intR.one := by unfold cx; rw [decide_eq_false h1]; rfl
        rw [c1, c2]
        generalize dx m g (F.add F.one (F.neg x)) = u; generalize dx m g x = v; generalize Int.ofNat a = A; generalize Int.ofNat b = B
        lib_ring
  obtain ⟨q, hq⟩ := dlog_sum_ell n m hn hl hp M hM g hg ho hgen
  have hrefl : sum (toSemi LibInt.intR) (fun x => dx m g (F.add F.one (F.neg x))) (allZN m) = sum (toSemi LibInt.intR) (dx m g) (allZN m) := by
    have s := LibWeierChangeCount.sum_affine F LibInt.intR (F.neg F.one) F.one (F.neg F.one) (by lib_ring) (allZN m)
      (LibFFInst.dist_allZN m) (LibFFInst.mem_allZN m) (dx m g)
    exact (sum_ext (toSemi LibInt.intR) _ _ (fun x => congrArg (dx m g) (by lib_ring)) _).trans s.symm
  have hD : sum (toSemi LibInt.intR) (fun x => LibInt.intR.add (LibInt.intR.mul (cx m x) (LibInt.intR.mul (Int.ofNat b) (dx m g (F.add F.one (F.neg x)))))
      (LibInt.intR.mul (cx m (F.add F.one (F.neg x))) (LibInt.intR.mul (Int.ofNat a) (dx m g x)))) (allZN m)
      = LibInt.intR.mul (LibInt.intR.add (LibInt.intR.mul (Int.ofNat b) q) (LibInt.intR.mul (Int.ofNat a) q)) (Int.ofNat (n + 2)) := by
    rw [sum_ext (toSemi LibInt.intR) _ _ hd]
    refine (sum_add (toSemi LibInt.intR) (fun x => LibInt.intR.mul (Int.ofNat b) (dx m g (F.add F.one (F.neg x))))
      (fun x => LibInt.intR.mul (Int.ofNat a) (dx m g x)) (allZN m)).trans ?_
    rw [show sum (toSemi LibInt.intR) (fun x => LibInt.intR.mul (Int.ofNat b) (dx m g (F.add F.one (F.neg x)))) (allZN m)
        = LibInt.intR.mul (Int.ofNat b) (sum (toSemi LibInt.intR) (fun x => dx m g (F.add F.one (F.neg x))) (allZN m))
        from (mul_sum (toSemi LibInt.intR) (Int.ofNat b) (fun x => dx m g (F.add F.one (F.neg x))) (allZN m)).symm,
      show sum (toSemi LibInt.intR) (fun x => LibInt.intR.mul (Int.ofNat a) (dx m g x)) (allZN m)
        = LibInt.intR.mul (Int.ofNat a) (sum (toSemi LibInt.intR) (dx m g) (allZN m))
        from (mul_sum (toSemi LibInt.intR) (Int.ofNat a) (dx m g) (allZN m)).symm, hrefl, hq]
    show LibInt.intR.add (LibInt.intR.mul (Int.ofNat b) _) (LibInt.intR.mul (Int.ofNat a) _) = _
    generalize Int.ofNat a = A; generalize Int.ofNat b = B; generalize Int.ofNat (n + 2) = E; lib_ring
  have hP := lin_prim n hn hl _ _ _ L ⟨_, hD⟩
  obtain ⟨T, G, hpG⟩ := LibPhiDomain.ell_field n hn hl
  obtain ⟨B, hB⟩ := LibJacobiEps.jacobi_eps n hn G hpG m (chiA n m a g) (chiA n m b g)
    (fun y => a * LibDLog.dlog (znR (k m)) g (k m) y) (fun y => b * LibDLog.dlog (znR (k m)) g (k m) y)
    (chiA_zero n m a g) (chiA_zero n m b g) (fun x hx => chiA_val n m a g x hx) (fun x hx => chiA_val n m b g x hx) M hM
  have hm := LibNormHom.c0_hom LibInt.intR n (phig n) (phig_supp n)
  have hB' : J (znR (k m)) (phiR n) (allZN m) (chiA n m a g) (chiA n m b g)
      = (phiR n).add (mono LibInt.intR n 0 (LibInt.intR.neg LibInt.intR.one)) ((phiR n).mul (LibNormOneMinus.oneSubT n) B) := by
    rw [hB, LibFrobCyc.hom_neg LibInt.intR (phiR n) _ hm, show mono LibInt.intR n 0 LibInt.intR.one = (phiR n).one from hm.2.1]
  exact prim_shift n hn hl _ _ _ hP (prim_pi n hn hl _ B _ _ hP hB')

include hn hl hp hM hg ho hgen in
/-- **N(J(χ_a, χ_b)) ≡ 1 (mod ℓ).** -/
theorem jacobi_norm_one (a b : Nat) : ∃ q : Int,
    LibInt.intR.add (LibNormPhi.nP n (J (znR (k m)) (phiR n) (allZN m) (chiA n m a g) (chiA n m b g))) (LibInt.intR.neg LibInt.intR.one)
      = LibInt.intR.mul q (Int.ofNat (n + 2)) := by
  obtain ⟨j, hj⟩ := LibFrobEll.prime_odd n hn hl
  have e := LibPrimaryMore.norm_primary n hn hl _ _ (jacobi_neg_one n m hn hl hp M hM g hg ho hgen a b)
  rw [show n + 1 = 2 * j from Nat.succ.inj hj, pw_neg_one_even] at e
  exact e

end LibJacobiNegOne

#print axioms LibJacobiNegOne.mono_sub
#print axioms LibJacobiNegOne.prim_shift
#print axioms LibJacobiNegOne.prim_pi
#print axioms LibJacobiNegOne.pw_neg_one_even
#print axioms LibJacobiNegOne.lin_chi
#print axioms LibJacobiNegOne.dx_one
#print axioms LibJacobiNegOne.dlog_sum_ell
#print axioms LibJacobiNegOne.jacobi_neg_one
#print axioms LibJacobiNegOne.jacobi_norm_one
