/-
  lib/DirConv.lean — T46 shared library, cycle 771 (G688–G690): Dirichlet convolution and multiplicativity.

    dconv f g n     Σ_{d∣n} f(d) g(n/d)       (n/d = LibDivSum.cof n d)
    dconv_comm      f ⋆ g = g ⋆ f             (n > 0)
    cof_mul         d₁∣m, d₂∣n ⇒ mn/(d₁d₂) = (m/d₁)(n/d₂)
    cop_dvd         cop m n, a∣m, b∣n ⇒ cop a b
    Mult f          multiplicative (coprime a, b > 0 ⇒ f(ab) = f(a) f(b))
    dconv_mult      f, g multiplicative ⇒ f ⋆ g multiplicative
  Lean 4 core only, no axioms.
-/
import lib.TPTwist
import lib.CopDivSum
import lib.DivSum

namespace LibDirConv
open DetChain LibRing LibSum LibDivs LibDivSum LibCRTList

variable {R : Type} (K : CRing R)

def dconv (f g : Nat → R) (n : Nat) : R := sum (toSemi K) (fun d => K.mul (f d) (g (cof n d))) (divs n)

/-- **Commutativity.** -/
theorem dconv_comm [DecidableEq R] (f g : Nat → R) (n : Nat) (hn : 0 < n) : dconv K f g n = dconv K g f n := by
  unfold dconv
  rw [divsum_flip K n hn]
  apply sum_ext_mem (toSemi K); intro d hd
  have ⟨h1, h2⟩ := mem_divs hd
  show K.mul (f (cof n d)) (g (cof n (cof n d))) = K.mul (g d) (f (cof n d))
  rw [cof_inv hn h1 h2]; exact K.mul_comm _ _

theorem cof_mul {m n a b : Nat} (ha : 0 < a) (hb : 0 < b) (hm : a ∣ m) (hn : b ∣ n) :
    cof (m * n) (a * b) = cof m a * cof n b := by
  have hab : 0 < a * b := Nat.mul_pos ha hb
  have hd : a * b ∣ m * n := by
    have ⟨c, hc⟩ := hm; have ⟨e, he⟩ := hn
    exact ⟨c * e, by rw [hc, he]; lib_nat⟩
  apply Nat.eq_of_mul_eq_mul_left hab
  rw [cof_spec hab hd]
  have e1 := cof_spec ha hm; have e2 := cof_spec hb hn
  calc m * n = (a * cof m a) * (b * cof n b) := by rw [e1, e2]
    _ = a * b * (cof m a * cof n b) := by lib_nat

theorem cop_dvd {m n a b : Nat} (hc : cop m n) (hm : a ∣ m) (hn : b ∣ n) : cop a b :=
  fun e h1 h2 => hc e (dvd_trans' h1 hm) (dvd_trans' h2 hn)

def Mult (f : Nat → R) : Prop := ∀ a b, 0 < a → 0 < b → cop a b → f (a * b) = K.mul (f a) (f b)

/-- **f, g multiplicative ⇒ f ⋆ g multiplicative.** -/
theorem dconv_mult (f g : Nat → R) (hf : Mult K f) (hg : Mult K g) (m n : Nat) (hm : 0 < m) (hn : 0 < n) (hc : cop m n) :
    dconv K f g (m * n) = K.mul (dconv K f g m) (dconv K f g n) := by
  unfold dconv
  rw [LibCopDivSum.divsum_mul K _ hm hn hc]
  refine Eq.trans ?_ (sum_mul_sum (toSemi K) (fun d => K.mul (f d) (g (cof m d))) (fun d => K.mul (f d) (g (cof n d))) (divs m) (divs n)).symm
  apply sum_ext_mem (toSemi K); intro a ha
  apply sum_ext_mem (toSemi K); intro b hb
  have ⟨ha1, ha2⟩ := mem_divs ha
  have ⟨hb1, hb2⟩ := mem_divs hb
  show K.mul (f (a * b)) (g (cof (m * n) (a * b))) = K.mul (K.mul (f a) (g (cof m a))) (K.mul (f b) (g (cof n b)))
  rw [cof_mul ha1 hb1 ha2 hb2, hf a b ha1 hb1 (cop_dvd hc ha2 hb2),
    hg _ _ (cof_pos hm ha1 ha2) (cof_pos hn hb1 hb2) (cop_dvd hc (cof_dvd ha1 ha2) (cof_dvd hb1 hb2))]
  generalize f a = x; generalize f b = y; generalize g (cof m a) = u; generalize g (cof n b) = v; lib_ring

end LibDirConv

#print axioms LibDirConv.dconv_comm
#print axioms LibDirConv.cof_mul
#print axioms LibDirConv.dconv_mult

#print axioms LibDirConv.cop_dvd
