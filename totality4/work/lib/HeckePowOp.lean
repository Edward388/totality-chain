/-
  lib/HeckePowOp.lean — T46 shared library (G1454, agent1 T51): the operators T_{p^r} on coefficient sequences.

    hkr p c r    T_1 = id, T_p = LibHeckeOp.hk, T_{p^(r+2)} = T_p T_{p^(r+1)} − c·T_{p^r}
    us l c r     the eigenvalue sequence 1, l, l·us(r+1) − c·us(r)
    hk_ext, hk_comb   T_p respects pointwise equality and the combinations f − s·g
    hkr_eig      a T_p-eigenvector (eigenvalue l) is a T_{p^r}-eigenvector with eigenvalue us l c r
    hkr_comm     T_{p^r} T_q = T_q T_{p^r} for distinct primes p, q
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckeLin

namespace LibHeckePowOp
open DetChain LibRing LibMod LibHeckeOp LibHeckeLin

variable {R : Type} (K : CRing R)

def hkr (p : Nat) (c : R) : Nat → (Nat → R) → Nat → R
  | 0, a => a
  | 1, a => hk K p c a
  | r + 2, a => fun n => K.add (hk K p c (hkr p c (r + 1) a) n) (K.neg (K.mul c (hkr p c r a n)))

def us (l c : R) : Nat → R
  | 0 => K.one
  | 1 => l
  | r + 2 => K.add (K.mul l (us l c (r + 1))) (K.neg (K.mul c (us l c r)))

theorem hk_ext (p : Nat) (c : R) (a b : Nat → R) (h : ∀ i, a i = b i) (n : Nat) :
    hk K p c a n = hk K p c b n := by
  unfold hk
  rw [h, h]

theorem hk_comb (p : Nat) (c s : R) (f g : Nat → R) (n : Nat) :
    hk K p c (fun i => K.add (f i) (K.neg (K.mul s (g i)))) n
      = K.add (hk K p c f n) (K.neg (K.mul s (hk K p c g n))) := by
  rw [hk_ext K p c _ (fun i => K.add (f i) (K.mul (K.neg s) (g i))) (fun i => by lib_ring) n,
    hk_add K p c f _ n, hk_smul K p c (K.neg s) g n]
  lib_ring

theorem hkr_eig2 (p : Nat) (c l : R) (a : Nat → R) (heig : ∀ n, hk K p c a n = K.mul l (a n)) :
    ∀ r, (∀ n, hkr K p c r a n = K.mul (us K l c r) (a n)) ∧ (∀ n, hkr K p c (r + 1) a n = K.mul (us K l c (r + 1)) (a n))
  | 0 => ⟨fun n => by show a n = K.mul K.one (a n); lib_ring, fun n => heig n⟩
  | r + 1 => by
    obtain ⟨ih0, ih1⟩ := hkr_eig2 p c l a heig r
    refine ⟨ih1, fun n => ?_⟩
    show K.add (hk K p c (hkr K p c (r + 1) a) n) (K.neg (K.mul c (hkr K p c r a n)))
      = K.mul (K.add (K.mul l (us K l c (r + 1))) (K.neg (K.mul c (us K l c r)))) (a n)
    rw [hk_ext K p c _ _ ih1 n, hk_smul K p c _ a n, heig n, ih0 n]
    lib_ring

theorem hkr_eig (p : Nat) (c l : R) (a : Nat → R) (heig : ∀ n, hk K p c a n = K.mul l (a n)) (r n : Nat) :
    hkr K p c r a n = K.mul (us K l c r) (a n) :=
  (hkr_eig2 K p c l a heig r).1 n

theorem hkr_comm2 {p q : Nat} (hp1 : 1 < p) (hq1 : 1 < q) (hp : ∀ d, d ∣ p → d = 1 ∨ d = p)
    (hq : ∀ d, d ∣ q → d = 1 ∨ d = q) (hne : p ≠ q) (cp cq : R) (a : Nat → R) :
    ∀ r, (∀ n, hkr K p cp r (hk K q cq a) n = hk K q cq (hkr K p cp r a) n)
      ∧ (∀ n, hkr K p cp (r + 1) (hk K q cq a) n = hk K q cq (hkr K p cp (r + 1) a) n)
  | 0 => ⟨fun _ => rfl, fun n => hk_comm K hp1 hq1 hp hq hne cp cq a n⟩
  | r + 1 => by
    obtain ⟨ih0, ih1⟩ := hkr_comm2 hp1 hq1 hp hq hne cp cq a r
    refine ⟨ih1, fun n => ?_⟩
    show K.add (hk K p cp (hkr K p cp (r + 1) (hk K q cq a)) n) (K.neg (K.mul cp (hkr K p cp r (hk K q cq a) n)))
      = hk K q cq (fun i => K.add (hk K p cp (hkr K p cp (r + 1) a) i) (K.neg (K.mul cp (hkr K p cp r a i)))) n
    rw [hk_comb K q cq cp, hk_ext K p cp _ _ ih1 n, ih0 n, hk_comm K hp1 hq1 hp hq hne cp cq _ n]

theorem hkr_comm {p q : Nat} (hp1 : 1 < p) (hq1 : 1 < q) (hp : ∀ d, d ∣ p → d = 1 ∨ d = p)
    (hq : ∀ d, d ∣ q → d = 1 ∨ d = q) (hne : p ≠ q) (cp cq : R) (a : Nat → R) (r n : Nat) :
    hkr K p cp r (hk K q cq a) n = hk K q cq (hkr K p cp r a) n :=
  (hkr_comm2 K hp1 hq1 hp hq hne cp cq a r).1 n

end LibHeckePowOp

#print axioms LibHeckePowOp.hk_ext
#print axioms LibHeckePowOp.hk_comb
#print axioms LibHeckePowOp.hkr_eig
#print axioms LibHeckePowOp.hkr_comm

#print axioms LibHeckePowOp.hkr_eig2
#print axioms LibHeckePowOp.hkr_comm2
