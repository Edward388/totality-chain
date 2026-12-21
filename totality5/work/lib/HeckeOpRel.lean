/-
  lib/HeckeOpRel.lean — T46 shared library (G1482d3, agent1 T51): the Hecke relation for the operators T_n.

    op_rel   c completely multiplicative, c 1 = 1, 0 < m, n, x:
               T_m (T_n a) (x) = Σ_{d ∣ gcd(m,n)} c(d)·(T_(mn/d²) a)(x)
             on every coefficient sequence a (no eigenvector hypothesis): the Hecke algebra relation.
  Proof: strong induction on m; split off the p-part of m and n for a prime p ∣ m
  (HeckeOpMul.op_mul_cop, HeckeOpPP.pp_rel, HeckeOpLin linearity and locality, HeckeRelSplit.fgcd_mul).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeOpPP

namespace LibHeckeOpRel
open DetChain LibRing LibMod LibSum LibDivs LibDivSum LibFastGcd LibCRTList LibCopDiv LibCopDivSum LibHeckeRelSplit
open LibHeckeOpMul LibHeckeOpLin LibHeckeOpPP

variable {R : Type} (K : CRing R)

theorem T_ext (c : Nat → R) (n : Nat) (f g : Nat → R) (h : ∀ y, f y = g y) (x : Nat) : T K c n f x = T K c n g x :=
  sum_ext (toSemi K) _ _ (fun d => by
    show K.mul (c d) (f (cof x d * cof n d)) = K.mul (c d) (g (cof x d * cof n d))
    rw [h]) _

theorem T_one (c : Nat → R) (hc1 : c 1 = K.one) (b : Nat → R) (x : Nat) : T K c 1 b x = b x :=
  LibHeckePowT.hs_one_right K c b hc1
    (LibCopDiv.fgcd_eq_bez (Nat.zero_lt_succ 0) ⟨x, (Nat.one_mul x).symm⟩ ⟨1, rfl⟩ (fun _ _ h => h)).symm

theorem os_one (c a : Nat → R) (hc1 : c 1 = K.one) {n : Nat} (hn : 0 < n) (x : Nat) : OS K c a 1 n x = T K c n a x := by
  unfold OS
  rw [LibHeckeRel.fgcd_one hn, show divs 1 = [1] by decide]
  show K.add (K.mul (c 1) (T K c (cof 1 1 * cof n 1) a x)) K.zero = T K c n a x
  rw [LibHeckeRelPP.cof_one, LibHeckeRelPP.cof_one, Nat.one_mul, hc1]
  generalize T K c n a x = X
  lib_ring

/-- the coprime splitting of OS: OS(m₁m₂, n₁n₂) = Σ_{d₁} Σ_{d₂} c(d₁)c(d₂)·T_(P_{d₁}·Q_{d₂}). -/
theorem os_split (c a : Nat → R) (hcm : ∀ x y, c (x * y) = K.mul (c x) (c y))
    {m₁ m₂ n₁ n₂ : Nat} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hc : cop (m₁ * n₁) (m₂ * n₂)) (x : Nat) :
    OS K c a (m₁ * m₂) (n₁ * n₂) x
      = sum (toSemi K) (fun d₁ => K.mul (c d₁) (sum (toSemi K) (fun d₂ => K.mul (c d₂)
          (T K c ((cof m₁ d₁ * cof n₁ d₁) * (cof m₂ d₂ * cof n₂ d₂)) a x)) (divs (fgcd m₂ n₂)))) (divs (fgcd m₁ n₁)) := by
  have hg : cop (fgcd m₁ n₁) (fgcd m₂ n₂) :=
    cop_sub hc (dvd_trans' (fgcd_dvd_left m₁ n₁) (dvd_mul_r m₁ n₁)) (dvd_trans' (fgcd_dvd_left m₂ n₂) (dvd_mul_r m₂ n₂))
  unfold OS
  rw [fgcd_mul hm₁ hm₂ hn₁ hn₂ hc, divsum_mul K _ (fgcd_pos hn₁) (fgcd_pos hn₂) hg]
  refine sum_ext_mem (toSemi K) _ _ _ (fun d₁ hd₁ => ?_)
  refine Eq.trans ?_ (mul_sum (toSemi K) (c d₁) _ _).symm
  refine sum_ext_mem (toSemi K) _ _ _ (fun d₂ hd₂ => ?_)
  obtain ⟨p1, q1⟩ := mem_divs hd₁
  obtain ⟨p2, q2⟩ := mem_divs hd₂
  have dm1 : d₁ ∣ m₁ := dvd_trans' q1 (fgcd_dvd_left m₁ n₁)
  have dn1 : d₁ ∣ n₁ := dvd_trans' q1 (fgcd_dvd_right m₁ n₁)
  have dm2 : d₂ ∣ m₂ := dvd_trans' q2 (fgcd_dvd_left m₂ n₂)
  have dn2 : d₂ ∣ n₂ := dvd_trans' q2 (fgcd_dvd_right m₂ n₂)
  show K.mul (c (d₁ * d₂)) (T K c (cof (m₁ * m₂) (d₁ * d₂) * cof (n₁ * n₂) (d₁ * d₂)) a x)
    = K.mul (c d₁) (K.mul (c d₂) (T K c ((cof m₁ d₁ * cof n₁ d₁) * (cof m₂ d₂ * cof n₂ d₂)) a x))
  rw [LibDirConv.cof_mul p1 p2 dm1 dm2, LibDirConv.cof_mul p1 p2 dn1 dn2,
    show cof m₁ d₁ * cof m₂ d₂ * (cof n₁ d₁ * cof n₂ d₂) = (cof m₁ d₁ * cof n₁ d₁) * (cof m₂ d₂ * cof n₂ d₂) by lib_nat, hcm]
  generalize c d₁ = C1
  generalize c d₂ = C2
  generalize T K c ((cof m₁ d₁ * cof n₁ d₁) * (cof m₂ d₂ * cof n₂ d₂)) a x = A
  lib_ring

theorem op_rel_aux (c a : Nat → R) (hc1 : c 1 = K.one) (hcm : ∀ x y, c (x * y) = K.mul (c x) (c y)) :
    ∀ N m n x, m ≤ N → 0 < m → 0 < n → 0 < x → T K c m (T K c n a) x = OS K c a m n x
  | 0, _, _, _, hmN, hm, _, _ => absurd (Nat.lt_of_lt_of_le hm hmN) (Nat.lt_irrefl 0)
  | N + 1, m, n, x, hmN, hm, hn, hx => by
    have hcop' : ∀ u v, cop u v → c (u * v) = K.mul (c u) (c v) := fun u v _ => hcm u v
    cases Nat.lt_or_ge m 2 with
    | inl hm2 =>
      have e1 : m = 1 := Nat.le_antisymm (Nat.le_of_lt_succ hm2) hm
      subst e1
      rw [T_one K c hc1, os_one K c a hc1 hn]
    | inr hm2 =>
      obtain ⟨p, hp, hpm⟩ := LibPrimePow.exists_prime_dvd m m (Nat.le_refl m) hm2
      have hp0 : 0 < p := Nat.lt_trans (Nat.zero_lt_succ 0) hp.1
      obtain ⟨e, m', hme, hm'⟩ := LibPrimePow.split_q hp m m (Nat.le_refl m) hm
      obtain ⟨t, n', hnt, hn'⟩ := LibPrimePow.split_q hp n n (Nat.le_refl n) hn
      have hpe : 0 < p ^ e := LibPrimePow.pow_pos hp0 e
      have hpt : 0 < p ^ t := LibPrimePow.pow_pos hp0 t
      have hm'0 : 0 < m' := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at hme; exact Nat.lt_irrefl 0 (hme ▸ hm))
      have hn'0 : 0 < n' := Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at hnt; exact Nat.lt_irrefl 0 (hnt ▸ hn))
      have he : 0 < e := Nat.pos_of_ne_zero (fun h => by
        rw [h, Nat.pow_zero, Nat.one_mul] at hme; rw [hme] at hpm; exact hm' hpm)
      have hlt : m' < m := by
        obtain ⟨e', he'⟩ := LibHeckeRel.ex_add he
        rw [hme, he', Nat.pow_succ]
        have h2 : 2 * m' ≤ p ^ e' * p * m' :=
          Nat.mul_le_mul_right m' (Nat.le_trans (Nat.mul_le_mul_right 2 (LibPrimePow.pow_pos hp0 e')) (Nat.mul_le_mul_left _ hp.1))
        have h3 : m' < 2 * m' := by rw [Nat.two_mul]; exact Nat.lt_add_of_pos_right hm'0
        exact Nat.lt_of_lt_of_le h3 h2
      have ih : ∀ y, 0 < y → T K c m' (T K c n' a) y = OS K c a m' n' y := fun y hy =>
        op_rel_aux c a hc1 hcm N m' n' y (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hmN)) hm'0 hn'0 hy
      have cpm : cop (p ^ e) m' := LibHeckeRel.cop_pp hp hm' e
      have cpn : cop (p ^ t) n' := LibHeckeRel.cop_pp hp hn' t
      have cpm' : cop (p ^ t) m' := LibHeckeRel.cop_pp hp hm' t
      have hcop : cop (p ^ e * p ^ t) (m' * n') := by
        rw [← LibHeckeRelPP.pow_add']
        exact LibHeckeRel.cop_pp hp (LibHeckeRel.not_dvd_mul hp hm' hn') (e + t)
      -- left side: T_(p^e m') T_(p^t n') = T_(p^e) T_(p^t) (T_m' T_n')
      have L1 : T K c m (T K c n a) x = T K c (p ^ e) (T K c (p ^ t) (T K c m' (T K c n' a))) x := by
        rw [hme, ← op_mul_cop K c _ hcop' hpe hm'0 cpm]
        refine T_ext K c _ _ _ (fun y => ?_) x
        rw [hnt, T_ext K c m' _ (T K c (p ^ t) (T K c n' a)) (fun z => (op_mul_cop K c a hcop' hpt hn'0 cpn (x := z)).symm) y]
        have q1 := op_mul_cop K c (T K c n' a) hcop' hm'0 hpt (LibCopDiv.cop_symm cpm') (x := y)
        have q2 := op_mul_cop K c (T K c n' a) hcop' hpt hm'0 cpm' (x := y)
        rw [q1, Nat.mul_comm, ← q2]
      rw [L1]
      -- prime-power relation on b = T_m' T_n' a
      rw [pp_rel K hp c _ hc1 hcm e t hx]
      -- right side split
      rw [hme, hnt, os_split K c a hcm hpe hm'0 hpt hn'0 hcop x]
      unfold OS
      refine sum_ext_mem (toSemi K) _ _ _ (fun d₁ hd₁ => ?_)
      obtain ⟨p1, q1⟩ := mem_divs hd₁
      have hP : 0 < cof (p ^ e) d₁ * cof (p ^ t) d₁ :=
        Nat.mul_pos (cof_pos hpe p1 (dvd_trans' q1 (fgcd_dvd_left _ _))) (cof_pos hpt p1 (dvd_trans' q1 (fgcd_dvd_right _ _)))
      have hPd : cof (p ^ e) d₁ * cof (p ^ t) d₁ ∣ p ^ e * p ^ t :=
        mul_dvd_mul' (cof_dvd p1 (dvd_trans' q1 (fgcd_dvd_left _ _))) (cof_dvd p1 (dvd_trans' q1 (fgcd_dvd_right _ _)))
      show K.mul (c d₁) (T K c (cof (p ^ e) d₁ * cof (p ^ t) d₁) (T K c m' (T K c n' a)) x) = _
      rw [T_congr K c hP hx _ _ ih]
      unfold OS
      rw [T_sum K c _ (fun d₂ y => K.mul (c d₂) (T K c (cof m' d₂ * cof n' d₂) a y)) x]
      refine congrArg (K.mul (c d₁)) (sum_ext_mem (toSemi K) _ _ _ (fun d₂ hd₂ => ?_))
      obtain ⟨p2, q2⟩ := mem_divs hd₂
      have hQd : cof m' d₂ * cof n' d₂ ∣ m' * n' :=
        mul_dvd_mul' (cof_dvd p2 (dvd_trans' q2 (fgcd_dvd_left _ _))) (cof_dvd p2 (dvd_trans' q2 (fgcd_dvd_right _ _)))
      have hQ : 0 < cof m' d₂ * cof n' d₂ :=
        Nat.mul_pos (cof_pos hm'0 p2 (dvd_trans' q2 (fgcd_dvd_left _ _))) (cof_pos hn'0 p2 (dvd_trans' q2 (fgcd_dvd_right _ _)))
      show T K c (cof (p ^ e) d₁ * cof (p ^ t) d₁) (fun y => K.mul (c d₂) (T K c (cof m' d₂ * cof n' d₂) a y)) x
        = K.mul (c d₂) (T K c ((cof (p ^ e) d₁ * cof (p ^ t) d₁) * (cof m' d₂ * cof n' d₂)) a x)
      rw [T_smul, op_mul_cop K c a hcop' hP hQ (cop_sub hcop hPd hQd)]

theorem op_rel (c a : Nat → R) (hc1 : c 1 = K.one) (hcm : ∀ x y, c (x * y) = K.mul (c x) (c y))
    {m n x : Nat} (hm : 0 < m) (hn : 0 < n) (hx : 0 < x) :
    T K c m (T K c n a) x
      = sum (toSemi K) (fun d => K.mul (c d) (T K c (cof m d * cof n d) a x)) (divs (fgcd m n)) :=
  op_rel_aux K c a hc1 hcm m m n x (Nat.le_refl m) hm hn hx

end LibHeckeOpRel

#print axioms LibHeckeOpRel.T_ext
#print axioms LibHeckeOpRel.T_one
#print axioms LibHeckeOpRel.os_one
#print axioms LibHeckeOpRel.os_split
#print axioms LibHeckeOpRel.op_rel_aux
#print axioms LibHeckeOpRel.op_rel
