/-
  lib/HeckeOpMul.lean — T46 shared library (G1482a, agent1 T51): T_m T_n = T_(mn) for coprime m, n, on every sequence.

    T c n a x      (T_n a)(x) = Σ_{d ∣ gcd(x,n)} c(d)·a((x/d)·(n/d))          (= HeckeRelSplit.HS c a x n)
    gcd_cancel     cop u n ⇒ gcd(v·u, n) = gcd(v, n)
    gcd_mul_cop    cop m n ⇒ gcd(x, m·n) = gcd(x, m)·gcd(x, n)
    op_mul_cop     c multiplicative on coprime pairs, cop m n, 0 < m, n ⇒ T_m (T_n a) (x) = T_(mn) a (x)
  No eigenvector hypothesis: an identity of operators on arbitrary coefficient sequences.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeTn

namespace LibHeckeOpMul
open DetChain LibRing LibSum LibDivs LibDivSum LibFastGcd LibCRTList LibCopDiv LibCopDivSum LibHeckeRelSplit

variable {R : Type} (K : CRing R)

/-- the Hecke operator T_n on coefficient sequences. -/
def T (c : Nat → R) (n : Nat) (a : Nat → R) (x : Nat) : R := HS K c a x n

theorem gcd_cancel {v u n : Nat} (hn : 0 < n) (hc : cop u n) : fgcd (v * u) n = fgcd v n :=
  (fgcd_eq_bez hn (dvd_trans' (fgcd_dvd_left v n) (dvd_mul_r v u)) (fgcd_dvd_right v n) (fun _ h1 h2 =>
    dvd_fgcd (LibGcd.gauss (cop_sub (cop_symm hc) h2 (dvd_self' u)) h1) h2)).symm

theorem cop_mul_dvd {g h x : Nat} (hc : cop g h) (hg : g ∣ x) (hh : h ∣ x) : g * h ∣ x := by
  obtain ⟨k, hk⟩ := hg
  have hk' : h ∣ k * g := by rw [show k * g = g * k by lib_nat, ← hk]; exact hh
  obtain ⟨j, hj⟩ := LibGcd.gauss (cop_symm hc) hk'
  exact ⟨j, by rw [hk, hj]; lib_nat⟩

theorem gcd_mul_cop {x m n : Nat} (hm : 0 < m) (hn : 0 < n) (hc : cop m n) :
    fgcd x (m * n) = fgcd x m * fgcd x n := by
  have hg : cop (fgcd x m) (fgcd x n) := cop_sub hc (fgcd_dvd_right x m) (fgcd_dvd_right x n)
  refine (fgcd_eq_bez (Nat.mul_pos hm hn) (cop_mul_dvd hg (fgcd_dvd_left x m) (fgcd_dvd_left x n))
    (mul_dvd_mul' (fgcd_dvd_right x m) (fgcd_dvd_right x n)) (fun e h1 h2 => ?_)).symm
  rw [split_dvd hm hn hc h2]
  exact mul_dvd_mul' (dvd_fgcd (dvd_trans' (fgcd_dvd_left e m) h1) (fgcd_dvd_right e m))
    (dvd_fgcd (dvd_trans' (fgcd_dvd_left e n) h1) (fgcd_dvd_right e n))

theorem cof_dd {d : Nat} (hd : 0 < d) : cof d d = 1 := by
  have h := LibHeckeTn.cof_pu (u := 1) hd; rw [Nat.mul_one] at h; exact h

theorem cof_r1 {y z e : Nat} (he : 0 < e) (h : e ∣ y) : cof (y * z) e = cof y e * z := by
  have h2 := LibDirConv.cof_mul (m := y) (n := z) he (Nat.zero_lt_succ 0) h ⟨z, (Nat.one_mul z).symm⟩
  rw [Nat.mul_one, LibHeckeRelPP.cof_one] at h2
  exact h2

theorem op_mul_cop (c a : Nat → R) (hcm : ∀ x y, cop x y → c (x * y) = K.mul (c x) (c y))
    {m n x : Nat} (hm : 0 < m) (hn : 0 < n) (hc : cop m n) :
    T K c m (T K c n a) x = T K c (m * n) a x := by
  have hg : cop (fgcd x m) (fgcd x n) := cop_sub hc (fgcd_dvd_right x m) (fgcd_dvd_right x n)
  show HS K c (fun y => HS K c a y n) x m = HS K c a x (m * n)
  unfold HS
  rw [gcd_mul_cop hm hn hc, divsum_mul K _ (fgcd_pos hm) (fgcd_pos hn) hg]
  refine sum_ext_mem (toSemi K) _ _ _ (fun d hd => ?_)
  obtain ⟨p1, q1⟩ := mem_divs hd
  have dx : d ∣ x := dvd_trans' q1 (fgcd_dvd_left x m)
  have dm : d ∣ m := dvd_trans' q1 (fgcd_dvd_right x m)
  have hdn : cop d n := cop_sub hc dm (dvd_self' n)
  have hmd : cop (cof m d) n := cop_sub hc (cof_dvd p1 dm) (dvd_self' n)
  have hy : d * cof x d = x := cof_spec p1 dx
  have e1 : fgcd (cof x d * cof m d) n = fgcd x n := by
    rw [gcd_cancel hn hmd]
    conv => rhs; rw [← hy, Nat.mul_comm]
    rw [gcd_cancel hn hdn]
  show K.mul (c d) (sum (toSemi K) (fun e => K.mul (c e) (a (cof (cof x d * cof m d) e * cof n e)))
      (divs (fgcd (cof x d * cof m d) n)))
    = sum (toSemi K) (fun e => K.mul (c (d * e)) (a (cof x (d * e) * cof (m * n) (d * e)))) (divs (fgcd x n))
  rw [e1]
  refine Eq.trans (mul_sum (toSemi K) (c d) _ _) ?_
  refine sum_ext_mem (toSemi K) _ _ _ (fun e he => ?_)
  obtain ⟨p2, q2⟩ := mem_divs he
  have ex : e ∣ x := dvd_trans' q2 (fgcd_dvd_left x n)
  have en : e ∣ n := dvd_trans' q2 (fgcd_dvd_right x n)
  have hde : cop d e := cop_sub hc dm en
  have ey : e ∣ cof x d := by
    have h' : e ∣ cof x d * d := by rw [Nat.mul_comm, hy]; exact ex
    exact LibGcd.gauss (cop_symm hde) h'
  have k1 : cof x (d * e) = cof (cof x d) e := by
    conv => lhs; rw [← hy]
    rw [LibDirConv.cof_mul p1 p2 (dvd_self' d) ey, cof_dd p1, Nat.one_mul]
  show K.mul (c d) (K.mul (c e) (a (cof (cof x d * cof m d) e * cof n e)))
    = K.mul (c (d * e)) (a (cof x (d * e) * cof (m * n) (d * e)))
  rw [cof_r1 p2 ey, k1, LibDirConv.cof_mul p1 p2 dm en, hcm d e hde,
    show cof (cof x d) e * cof m d * cof n e = cof (cof x d) e * (cof m d * cof n e) by lib_nat]
  generalize c d = C1
  generalize c e = C2
  generalize a (cof (cof x d) e * (cof m d * cof n e)) = A
  lib_ring

end LibHeckeOpMul

#print axioms LibHeckeOpMul.gcd_cancel
#print axioms LibHeckeOpMul.cop_mul_dvd
#print axioms LibHeckeOpMul.gcd_mul_cop
#print axioms LibHeckeOpMul.cof_dd
#print axioms LibHeckeOpMul.cof_r1
#print axioms LibHeckeOpMul.op_mul_cop
