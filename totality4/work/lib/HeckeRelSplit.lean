/-
  lib/HeckeRelSplit.lean — T46 shared library (G1470–G1471, agent1 T51): coprime splitting of the two-variable Hecke sum.

    fgcd_mul   cop (m₁n₁) (m₂n₂) ⇒ gcd(m₁m₂, n₁n₂) = gcd(m₁, n₁)·gcd(m₂, n₂)
    HS m n     Σ_{d ∣ gcd(m,n)} c(d)·a((m/d)·(n/d))
    hs_split   c, a multiplicative on coprime pairs, cop (m₁n₁) (m₂n₂) ⇒ HS(m₁m₂, n₁n₂) = HS(m₁, n₁)·HS(m₂, n₂)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.DirConv

namespace LibHeckeRelSplit
open DetChain LibRing LibSum LibDivs LibDivSum LibFastGcd LibCRTList LibCopDiv LibCopDivSum

variable {R : Type} (K : CRing R)

theorem dvd_self' (n : Nat) : n ∣ n := ⟨1, by lib_nat⟩
theorem dvd_mul_r (a b : Nat) : a ∣ a * b := ⟨b, rfl⟩
theorem dvd_mul_l (a b : Nat) : b ∣ a * b := ⟨a, by lib_nat⟩

theorem fgcd_mul {m₁ m₂ n₁ n₂ : Nat} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hc : cop (m₁ * n₁) (m₂ * n₂)) : fgcd (m₁ * m₂) (n₁ * n₂) = fgcd m₁ n₁ * fgcd m₂ n₂ := by
  have c12 : cop m₁ m₂ := cop_sub hc (dvd_mul_r m₁ n₁) (dvd_mul_r m₂ n₂)
  have c1n2 : cop m₁ n₂ := cop_sub hc (dvd_mul_r m₁ n₁) (dvd_mul_l m₂ n₂)
  have c2n1 : cop m₂ n₁ := cop_symm (cop_sub hc (dvd_mul_l m₁ n₁) (dvd_mul_r m₂ n₂))
  refine (fgcd_eq_bez (Nat.mul_pos hn₁ hn₂) (mul_dvd_mul' (fgcd_dvd_left m₁ n₁) (fgcd_dvd_left m₂ n₂))
    (mul_dvd_mul' (fgcd_dvd_right m₁ n₁) (fgcd_dvd_right m₂ n₂)) ?_).symm
  intro e he1 he2
  have hsplit := split_dvd hm₁ hm₂ c12 he1
  have h1 : fgcd e m₁ ∣ n₁ := by
    have hc' : cop (fgcd e m₁) n₂ := cop_sub c1n2 (fgcd_dvd_right e m₁) (dvd_self' n₂)
    exact LibGcd.gauss hc' (dvd_trans' (fgcd_dvd_left e m₁) he2)
  have h2 : fgcd e m₂ ∣ n₂ := by
    have hc' : cop (fgcd e m₂) n₁ := cop_sub c2n1 (fgcd_dvd_right e m₂) (dvd_self' n₁)
    have he2' : e ∣ n₂ * n₁ := by rw [show n₂ * n₁ = n₁ * n₂ by lib_nat]; exact he2
    exact LibGcd.gauss hc' (dvd_trans' (fgcd_dvd_left e m₂) he2')
  rw [hsplit]
  exact mul_dvd_mul' (dvd_fgcd (fgcd_dvd_right e m₁) h1) (dvd_fgcd (fgcd_dvd_right e m₂) h2)

def HS (c a : Nat → R) (m n : Nat) : R :=
  sum (toSemi K) (fun d => K.mul (c d) (a (cof m d * cof n d))) (divs (fgcd m n))

theorem hs_split (c a : Nat → R) (hcm : ∀ x y, cop x y → c (x * y) = K.mul (c x) (c y))
    (hmul : ∀ x y, 0 < x → 0 < y → cop x y → a (x * y) = K.mul (a x) (a y))
    {m₁ m₂ n₁ n₂ : Nat} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hc : cop (m₁ * n₁) (m₂ * n₂)) :
    HS K c a (m₁ * m₂) (n₁ * n₂) = K.mul (HS K c a m₁ n₁) (HS K c a m₂ n₂) := by
  have hg : cop (fgcd m₁ n₁) (fgcd m₂ n₂) :=
    cop_sub hc (dvd_trans' (fgcd_dvd_left m₁ n₁) (dvd_mul_r m₁ n₁)) (dvd_trans' (fgcd_dvd_left m₂ n₂) (dvd_mul_r m₂ n₂))
  unfold HS
  rw [fgcd_mul hm₁ hm₂ hn₁ hn₂ hc, divsum_mul K _ (fgcd_pos hn₁) (fgcd_pos hn₂) hg]
  have hms := sum_mul_sum (toSemi K) (fun d => K.mul (c d) (a (cof m₁ d * cof n₁ d)))
    (fun d => K.mul (c d) (a (cof m₂ d * cof n₂ d))) (divs (fgcd m₁ n₁)) (divs (fgcd m₂ n₂))
  refine Eq.trans ?_ hms.symm
  refine sum_ext_mem (toSemi K) _ _ _ (fun d₁ hd₁ => sum_ext_mem (toSemi K) _ _ _ (fun d₂ hd₂ => ?_))
  obtain ⟨p1, q1⟩ := mem_divs hd₁
  obtain ⟨p2, q2⟩ := mem_divs hd₂
  have dm1 : d₁ ∣ m₁ := dvd_trans' q1 (fgcd_dvd_left m₁ n₁)
  have dn1 : d₁ ∣ n₁ := dvd_trans' q1 (fgcd_dvd_right m₁ n₁)
  have dm2 : d₂ ∣ m₂ := dvd_trans' q2 (fgcd_dvd_left m₂ n₂)
  have dn2 : d₂ ∣ n₂ := dvd_trans' q2 (fgcd_dvd_right m₂ n₂)
  have hX1 : 0 < cof m₁ d₁ * cof n₁ d₁ := Nat.mul_pos (cof_pos hm₁ p1 dm1) (cof_pos hn₁ p1 dn1)
  have hX2 : 0 < cof m₂ d₂ * cof n₂ d₂ := Nat.mul_pos (cof_pos hm₂ p2 dm2) (cof_pos hn₂ p2 dn2)
  have hXc : cop (cof m₁ d₁ * cof n₁ d₁) (cof m₂ d₂ * cof n₂ d₂) :=
    cop_sub hc (mul_dvd_mul' (cof_dvd p1 dm1) (cof_dvd p1 dn1)) (mul_dvd_mul' (cof_dvd p2 dm2) (cof_dvd p2 dn2))
  show K.mul (c (d₁ * d₂)) (a (cof (m₁ * m₂) (d₁ * d₂) * cof (n₁ * n₂) (d₁ * d₂)))
    = K.mul (K.mul (c d₁) (a (cof m₁ d₁ * cof n₁ d₁))) (K.mul (c d₂) (a (cof m₂ d₂ * cof n₂ d₂)))
  rw [LibDirConv.cof_mul p1 p2 dm1 dm2, LibDirConv.cof_mul p1 p2 dn1 dn2,
    show cof m₁ d₁ * cof m₂ d₂ * (cof n₁ d₁ * cof n₂ d₂) = (cof m₁ d₁ * cof n₁ d₁) * (cof m₂ d₂ * cof n₂ d₂) by lib_nat,
    hmul _ _ hX1 hX2 hXc, hcm d₁ d₂ (cop_sub hg q1 q2)]
  generalize c d₁ = C1
  generalize c d₂ = C2
  generalize a (cof m₁ d₁ * cof n₁ d₁) = A1
  generalize a (cof m₂ d₂ * cof n₂ d₂) = A2
  lib_ring

end LibHeckeRelSplit

#print axioms LibHeckeRelSplit.fgcd_mul
#print axioms LibHeckeRelSplit.hs_split

#print axioms LibHeckeRelSplit.dvd_self'
#print axioms LibHeckeRelSplit.dvd_mul_r
#print axioms LibHeckeRelSplit.dvd_mul_l
