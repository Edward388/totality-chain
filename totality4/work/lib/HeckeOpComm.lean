/-
  lib/HeckeOpComm.lean — T46 shared library (G1483, G1484, G1486; agent1 T51): consequences of the operator Hecke relation.

    op_comm      T_m T_n = T_n T_m                      (every sequence, x > 0; c completely multiplicative)
    eig_pres     T_p a = λ·a (on x > 0) ⇒ T_p (T_n a) = λ·T_n a
    op_sq        T_n T_n = Σ_{d ∣ n} c(d)·T_((n/d)²)
    tn_at_one    (T_n a)(1) = a(n)
    eigval_coef  T_n a = λ_n·a for all n and a_1 = 1 ⇒ λ_n = a(n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeOpRel
import lib.HeckeSq

namespace LibHeckeOpComm
open DetChain LibRing LibMod LibSum LibDivs LibDivSum LibFastGcd LibHeckeRelSplit LibHeckeOpMul LibHeckeOpLin LibHeckeOpPP

variable {R : Type} (K : CRing R)

theorem op_comm (c a : Nat → R) (hc1 : c 1 = K.one) (hcm : ∀ x y, c (x * y) = K.mul (c x) (c y))
    {m n x : Nat} (hm : 0 < m) (hn : 0 < n) (hx : 0 < x) :
    T K c m (T K c n a) x = T K c n (T K c m a) x := by
  rw [LibHeckeOpRel.op_rel K c a hc1 hcm hm hn hx, LibHeckeOpRel.op_rel K c a hc1 hcm hn hm hx]
  exact os_comm K c a hm hn x

theorem eig_pres (c a : Nat → R) (hc1 : c 1 = K.one) (hcm : ∀ x y, c (x * y) = K.mul (c x) (c y))
    {p n : Nat} (hp : 0 < p) (hn : 0 < n) (l : R) (heig : ∀ y, 0 < y → T K c p a y = K.mul l (a y))
    {x : Nat} (hx : 0 < x) : T K c p (T K c n a) x = K.mul l (T K c n a x) := by
  rw [op_comm K c a hc1 hcm hp hn hx, T_congr K c hn hx _ (fun y => K.mul l (a y)) heig, T_smul]

theorem op_sq (c a : Nat → R) (hc1 : c 1 = K.one) (hcm : ∀ x y, c (x * y) = K.mul (c x) (c y))
    {n x : Nat} (hn : 0 < n) (hx : 0 < x) :
    T K c n (T K c n a) x = sum (toSemi K) (fun d => K.mul (c d) (T K c (cof n d * cof n d) a x)) (divs n) := by
  rw [LibHeckeOpRel.op_rel K c a hc1 hcm hn hn hx, LibHeckeSq.fgcd_self hn]

theorem tn_at_one (c a : Nat → R) (hc1 : c 1 = K.one) {n : Nat} (hn : 0 < n) : T K c n a 1 = a n :=
  LibHeckeRel.hs_one K c a hc1 hn

theorem eigval_coef (c a : Nat → R) (hc1 : c 1 = K.one) (h1 : a 1 = K.one) (l : Nat → R)
    (heig : ∀ n, 0 < n → ∀ y, 0 < y → T K c n a y = K.mul (l n) (a y)) {n : Nat} (hn : 0 < n) : l n = a n := by
  have h := heig n hn 1 (Nat.zero_lt_succ 0)
  rw [tn_at_one K c a hc1 hn, h1] at h
  rw [h]
  generalize l n = L
  lib_ring

end LibHeckeOpComm

#print axioms LibHeckeOpComm.op_comm
#print axioms LibHeckeOpComm.eig_pres
#print axioms LibHeckeOpComm.op_sq
#print axioms LibHeckeOpComm.tn_at_one
#print axioms LibHeckeOpComm.eigval_coef
