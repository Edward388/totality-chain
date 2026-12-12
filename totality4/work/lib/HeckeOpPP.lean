/-
  lib/HeckeOpPP.lean — T46 shared library (G1482d2, agent1 T51): the operator Hecke relation at prime powers, divisor-sum form.

    hkr_comm_same   T_(p^r) T_(p^s) = T_(p^s) T_(p^r)       (recursive operators, same p, every sequence)
    OS c a m n x    Σ_{d ∣ gcd(m,n)} c(d)·(T_(mn/d²) a)(x)
    os_comm         OS m n = OS n m
    pp_rel          p prime, c completely multiplicative, c 1 = 1, 0 < x:
                      T_(p^e)(T_(p^t) a)(x) = Σ_{d ∣ gcd(p^e, p^t)} c(d)·T_(p^e p^t/d²) a (x)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckePowT
import lib.HeckeOpLin
import lib.HeckePowOpRel

namespace LibHeckeOpPP
open DetChain LibRing LibMod LibSum LibDivs LibDivSum LibFastGcd LibCRTList LibHeckeOp LibHeckeRelSplit
open LibHeckeOpMul LibHeckePowOp LibHeckePowComm LibHeckePowOpRel

variable {R : Type} (K : CRing R)

theorem hkr_comm_same2 (p : Nat) (c : R) (s : Nat) :
    ∀ r (a : Nat → R), (∀ n, hkr K p c r (hkr K p c s a) n = hkr K p c s (hkr K p c r a) n)
      ∧ (∀ n, hkr K p c (r + 1) (hkr K p c s a) n = hkr K p c s (hkr K p c (r + 1) a) n)
  | 0, a => ⟨fun _ => rfl, fun n => (hk_hkr K p c a s n).symm⟩
  | r + 1, a => by
    obtain ⟨ih0, ih1⟩ := hkr_comm_same2 p c s r a
    refine ⟨ih1, fun n => ?_⟩
    show K.add (hk K p c (hkr K p c (r + 1) (hkr K p c s a)) n) (K.neg (K.mul c (hkr K p c r (hkr K p c s a) n)))
      = hkr K p c s (hkr K p c (r + 2) a) n
    rw [hk_ext K p c _ _ ih1 n, ih0 n, ← hk_hkr K p c (hkr K p c (r + 1) a) s n,
      hkr_ext K p c (hkr K p c (r + 2) a)
        (fun i => K.add (hk K p c (hkr K p c (r + 1) a) i) (K.neg (K.mul c (hkr K p c r a i)))) (fun _ => rfl) s n,
      hkr_comb K p c c]

theorem hkr_comm_same (p : Nat) (c : R) (r s : Nat) (a : Nat → R) (n : Nat) :
    hkr K p c r (hkr K p c s a) n = hkr K p c s (hkr K p c r a) n :=
  (hkr_comm_same2 K p c s r a).1 n

def OS (c a : Nat → R) (m n x : Nat) : R :=
  sum (toSemi K) (fun d => K.mul (c d) (T K c (cof m d * cof n d) a x)) (divs (fgcd m n))

theorem os_comm (c a : Nat → R) {m n : Nat} (hm : 0 < m) (hn : 0 < n) (x : Nat) : OS K c a m n x = OS K c a n m x := by
  unfold OS
  rw [LibHeckeRel.fgcd_comm hm hn]
  exact sum_ext (toSemi K) _ _ (fun d => by
    show K.mul (c d) (T K c (cof m d * cof n d) a x) = K.mul (c d) (T K c (cof n d * cof m d) a x)
    rw [Nat.mul_comm (cof m d) (cof n d)]) _

theorem lhs_hkr {p : Nat} (hp : LibPrimePow.Prime p) (c a : Nat → R) (hc1 : c 1 = K.one)
    (hcm : ∀ x y, c (x * y) = K.mul (c x) (c y)) (e t : Nat) {x : Nat} (hx : 0 < x) :
    T K c (p ^ e) (T K c (p ^ t) a) x = hkr K p (c p) e (hkr K p (c p) t a) x := by
  have hp0 : 0 < p := Nat.lt_trans (Nat.zero_lt_succ 0) hp.1
  rw [LibHeckePowT.T_pow_hkr K hp c _ hc1 hcm e hx]
  exact LibHeckeOpLin.hkr_congr K hp0 (c p) _ _ (fun y hy => LibHeckePowT.T_pow_hkr K hp c a hc1 hcm t hy) e hx

theorem os_pp_aux {p : Nat} (hp : LibPrimePow.Prime p) (c a : Nat → R) (hc1 : c 1 = K.one)
    (hcm : ∀ x y, c (x * y) = K.mul (c x) (c y)) (d : Nat) {x : Nat} (hx : 0 < x) :
    ∀ s, sum (toSemi K) (fun j => K.mul (c (p ^ j)) (T K c (cof (p ^ (d + s)) (p ^ j) * cof (p ^ s) (p ^ j)) a x)) (rng (s + 1))
      = hso K p (c p) d a x s
  | 0 => by
    show K.add (K.mul (c (p ^ 0)) (T K c (cof (p ^ (d + 0)) (p ^ 0) * cof (p ^ 0) (p ^ 0)) a x)) K.zero = hkr K p (c p) d a x
    rw [Nat.pow_zero, LibHeckeRelPP.cof_one, LibHeckeRelPP.cof_one, hc1, Nat.add_zero, Nat.mul_one,
      LibHeckePowT.T_pow_hkr K hp c a hc1 hcm d hx]
    generalize hkr K p (c p) d a x = X
    lib_ring
  | s + 1 => by
    have hp0 : 0 < p := Nat.lt_trans (Nat.zero_lt_succ 0) hp.1
    have ih := os_pp_aux hp c a hc1 hcm d hx s
    show _ = K.add (hkr K p (c p) (d + s + s + 2) a x) (K.mul (c p) (hso K p (c p) d a x s))
    rw [← ih, show s + 1 + 1 = 1 + (s + 1) by lib_nat, sum_rng_add (toSemi K) _ 1 (s + 1)]
    have hA : sum (toSemi K) (fun j => K.mul (c (p ^ j)) (T K c (cof (p ^ (d + (s + 1))) (p ^ j) * cof (p ^ (s + 1)) (p ^ j)) a x))
        (rng 1) = hkr K p (c p) (d + s + s + 2) a x := by
      show K.add (K.mul (c (p ^ 0)) (T K c (cof (p ^ (d + (s + 1))) (p ^ 0) * cof (p ^ (s + 1)) (p ^ 0)) a x)) K.zero = _
      rw [Nat.pow_zero, LibHeckeRelPP.cof_one, LibHeckeRelPP.cof_one, hc1, ← LibHeckeRelPP.pow_add',
        show d + (s + 1) + (s + 1) = d + s + s + 2 by lib_nat, LibHeckePowT.T_pow_hkr K hp c a hc1 hcm _ hx]
      generalize hkr K p (c p) (d + s + s + 2) a x = X
      lib_ring
    have hB : sum (toSemi K) (fun j => K.mul (c (p ^ (1 + j)))
          (T K c (cof (p ^ (d + (s + 1))) (p ^ (1 + j)) * cof (p ^ (s + 1)) (p ^ (1 + j))) a x)) (rng (s + 1))
        = K.mul (c p) (sum (toSemi K) (fun j => K.mul (c (p ^ j)) (T K c (cof (p ^ (d + s)) (p ^ j) * cof (p ^ s) (p ^ j)) a x))
            (rng (s + 1))) := by
      refine Eq.trans ?_ (mul_sum (toSemi K) (c p) _ _).symm
      refine sum_ext_mem (toSemi K) _ _ _ (fun j _ => ?_)
      have hpj : 0 < p ^ j := LibPrimePow.pow_pos hp0 j
      show K.mul (c (p ^ (1 + j))) (T K c (cof (p ^ (d + (s + 1))) (p ^ (1 + j)) * cof (p ^ (s + 1)) (p ^ (1 + j))) a x)
        = K.mul (c p) (K.mul (c (p ^ j)) (T K c (cof (p ^ (d + s)) (p ^ j) * cof (p ^ s) (p ^ j)) a x))
      rw [show 1 + j = j + 1 by lib_nat]
      show K.mul (c (p ^ j * p)) (T K c (cof (p ^ (d + s) * p) (p ^ j * p) * cof (p ^ s * p) (p ^ j * p)) a x) = _
      rw [LibHeckeRelPP.cof_cancel hpj hp0, LibHeckeRelPP.cof_cancel hpj hp0, hcm]
      generalize c p = C1
      generalize c (p ^ j) = C2
      generalize T K c (cof (p ^ (d + s)) (p ^ j) * cof (p ^ s) (p ^ j)) a x = A
      lib_ring
    exact (congrArg (fun z => K.add z _) hA).trans (congrArg (K.add _) hB)

theorem pp_rel_ge {p : Nat} (hp : LibPrimePow.Prime p) (c a : Nat → R) (hc1 : c 1 = K.one)
    (hcm : ∀ x y, c (x * y) = K.mul (c x) (c y)) (d s : Nat) {x : Nat} (hx : 0 < x) :
    T K c (p ^ (d + s)) (T K c (p ^ s) a) x = OS K c a (p ^ (d + s)) (p ^ s) x := by
  have hp0 : 0 < p := Nat.lt_trans (Nat.zero_lt_succ 0) hp.1
  rw [lhs_hkr K hp c a hc1 hcm _ _ hx, op_mul_rel K p (c p) d a x s]
  unfold OS
  rw [LibHeckeRelPP.fgcd_pow hp0 d s, LibDirConvPow.divs_pow_sum K hp _ s]
  exact (os_pp_aux K hp c a hc1 hcm d hx s).symm

theorem pp_rel {p : Nat} (hp : LibPrimePow.Prime p) (c a : Nat → R) (hc1 : c 1 = K.one)
    (hcm : ∀ x y, c (x * y) = K.mul (c x) (c y)) (e t : Nat) {x : Nat} (hx : 0 < x) :
    T K c (p ^ e) (T K c (p ^ t) a) x = OS K c a (p ^ e) (p ^ t) x := by
  have hp0 : 0 < p := Nat.lt_trans (Nat.zero_lt_succ 0) hp.1
  cases Nat.lt_or_ge e t with
  | inl hlt =>
    obtain ⟨d, hd⟩ := LibHeckeRel.ex_add (Nat.le_of_lt hlt)
    subst hd
    rw [lhs_hkr K hp c a hc1 hcm _ _ hx, hkr_comm_same, ← lhs_hkr K hp c a hc1 hcm _ _ hx, pp_rel_ge K hp c a hc1 hcm d e hx,
      os_comm K c a (LibPrimePow.pow_pos hp0 _) (LibPrimePow.pow_pos hp0 _)]
  | inr hge =>
    obtain ⟨d, hd⟩ := LibHeckeRel.ex_add hge
    subst hd
    exact pp_rel_ge K hp c a hc1 hcm d t hx

end LibHeckeOpPP

#print axioms LibHeckeOpPP.hkr_comm_same2
#print axioms LibHeckeOpPP.hkr_comm_same
#print axioms LibHeckeOpPP.os_comm
#print axioms LibHeckeOpPP.lhs_hkr
#print axioms LibHeckeOpPP.os_pp_aux
#print axioms LibHeckeOpPP.pp_rel_ge
#print axioms LibHeckeOpPP.pp_rel
