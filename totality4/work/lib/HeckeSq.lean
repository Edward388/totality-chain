/-
  lib/HeckeSq.lean — T46 shared library (G1478–G1479, agent1 T51 / Sym²): squares of Hecke eigenvalues.

    fgcd_self     gcd(n, n) = n                                       (0 < n)
    dconv_comm_m  f, g multiplicative ⇒ f ⋆ g = g ⋆ f on n > 0        (no decidable equality needed)
    sq_rel        a(n)² = Σ_{d ∣ n} c(d)·a((n/d)²)   i.e.  a² = c ⋆ a(·²)
    sqa_mult      n ↦ a(n²) multiplicative;  asq_mult: n ↦ a(n)² multiplicative
    sq_inv        a(n²) = Σ_{d ∣ n} μ(d)c(d)·a(n/d)²   i.e.  a(·²) = (μc) ⋆ a²
  for a normalized eigenvector a of every T_p with completely multiplicative factor c.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeRel
import lib.DirCMultInv
import lib.DirAssoc

namespace LibHeckeSq
open DetChain LibRing LibSum LibDivs LibDivSum LibFastGcd LibCRTList LibCopDiv LibHeckeOp LibDirConv LibPrimePow

variable {R : Type} (K : CRing R)

theorem fgcd_self {n : Nat} (hn : 0 < n) : fgcd n n = n :=
  (fgcd_eq_bez hn ⟨1, (Nat.mul_one n).symm⟩ ⟨1, (Nat.mul_one n).symm⟩ (fun _ h _ => h)).symm

theorem dconv_comm_m (f g : Nat → R) (hf : Mult K f) (hg : Mult K g) {n : Nat} (hn : 0 < n) :
    dconv K f g n = dconv K g f n :=
  LibMultUnique.mult_unique K _ _ (dconv_mult K f g hf hg) (dconv_mult K g f hg hf)
    (fun p k hp => by
      rw [LibDirConvPow.dconv_pow K hp, LibDirConvPow.dconv_pow K hp]
      exact LibCvAlg.cv_comm K k _ _) n n (Nat.le_refl n) hn

/-- f ⋆ G only reads G on positive arguments. -/
theorem dconv_congr_r (f G H : Nat → R) (h : ∀ x, 0 < x → G x = H x) {n : Nat} (hn : 0 < n) :
    dconv K f G n = dconv K f H n :=
  sum_ext_mem (toSemi K) _ _ _ (fun d hd => by
    obtain ⟨p1, q1⟩ := mem_divs hd
    show K.mul (f d) (G (cof n d)) = K.mul (f d) (H (cof n d))
    rw [h _ (cof_pos hn p1 q1)])

theorem dconv_congr_l (F G h : Nat → R) (hFG : ∀ x, 0 < x → F x = G x) (n : Nat) :
    dconv K F h n = dconv K G h n :=
  sum_ext_mem (toSemi K) _ _ _ (fun d hd => by
    obtain ⟨p1, _⟩ := mem_divs hd
    show K.mul (F d) (h (cof n d)) = K.mul (G d) (h (cof n d))
    rw [hFG d p1])

theorem cop_sq {x y : Nat} (h : cop x y) : cop (x * x) (y * y) :=
  cop_symm (cop_mul (cop_symm (cop_mul h h)) (cop_symm (cop_mul h h)))

theorem sq_rel (c a : Nat → R)
    (heig : ∀ q, Prime q → ∀ n, hk K q (c q) a n = K.mul (a q) (a n)) (h1 : a 1 = K.one)
    (hc1 : c 1 = K.one) (hcm : ∀ x y, c (x * y) = K.mul (c x) (c y))
    {n : Nat} (hn : 0 < n) : K.mul (a n) (a n) = dconv K c (fun k => a (k * k)) n := by
  have h := LibHeckeRel.hecke_rel K c a heig h1 hc1 hcm hn hn
  rw [fgcd_self hn] at h
  exact h

theorem sqa_mult (c a : Nat → R)
    (heig : ∀ q, Prime q → ∀ n, hk K q (c q) a n = K.mul (a q) (a n)) (h1 : a 1 = K.one)
    : Mult K (fun k => a (k * k)) := fun x y hx hy hc => by
  show a (x * y * (x * y)) = K.mul (a (x * x)) (a (y * y))
  rw [show x * y * (x * y) = x * x * (y * y) by lib_nat]
  exact LibHeckeRel.mult_cop K c a heig h1 (Nat.mul_pos hx hx) (cop_sq hc)

theorem asq_mult (c a : Nat → R)
    (heig : ∀ q, Prime q → ∀ n, hk K q (c q) a n = K.mul (a q) (a n)) (h1 : a 1 = K.one)
    : Mult K (fun k => K.mul (a k) (a k)) := fun x y hx _ hc => by
  show K.mul (a (x * y)) (a (x * y)) = K.mul (K.mul (a x) (a x)) (K.mul (a y) (a y))
  rw [LibHeckeRel.mult_cop K c a heig h1 hx hc]
  generalize a x = A
  generalize a y = B
  lib_ring

theorem sq_inv (c a : Nat → R)
    (heig : ∀ q, Prime q → ∀ n, hk K q (c q) a n = K.mul (a q) (a n)) (h1 : a 1 = K.one)
    (hc1 : c 1 = K.one) (hcm : ∀ x y, c (x * y) = K.mul (c x) (c y))
    {n : Nat} (hn : 0 < n) :
    a (n * n) = dconv K (LibDirCMultInv.muA K c) (fun k => K.mul (a k) (a k)) n := by
  have hC : LibDirTwist.CMult K c := ⟨hc1, hcm⟩
  have mc : Mult K c := LibDirTwist.cmult_mult K c hC
  have mmu : Mult K (LibDirCMultInv.muA K c) := LibDirCMultInv.muA_mult K c hC
  have mg : Mult K (fun k => a (k * k)) := sqa_mult K c a heig h1
  -- (μc) ⋆ a² = (μc) ⋆ (c ⋆ g)
  rw [dconv_congr_r K _ _ _ (fun x hx => sq_rel K c a heig h1 hc1 hcm hx) hn,
    ← LibDirAssoc.dconv_assoc K _ _ _ mmu mc mg n hn,
    dconv_congr_l K _ (LibDirInverse.ed K) _ (fun x hx => by
      rw [dconv_comm_m K _ _ mmu mc hx]; exact LibDirCMultInv.cmult_inv K c hC x hx) n,
    dconv_comm_m K _ _ (LibDirInverse.ed_mult K) mg hn,
    LibDirAssoc.dconv_unit K _ mg (by show a (1 * 1) = K.one; exact h1) n hn]

end LibHeckeSq

#print axioms LibHeckeSq.fgcd_self
#print axioms LibHeckeSq.dconv_comm_m
#print axioms LibHeckeSq.dconv_congr_r
#print axioms LibHeckeSq.dconv_congr_l
#print axioms LibHeckeSq.cop_sq
#print axioms LibHeckeSq.sq_rel
#print axioms LibHeckeSq.sqa_mult
#print axioms LibHeckeSq.asq_mult
#print axioms LibHeckeSq.sq_inv
