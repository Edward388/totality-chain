/-
  lib/HeckePowComm.lean — T46 shared library (G1455, agent1 T51): commutativity of T_{p^r} and T_{q^s}.

    hkr_ext, hkr_comb   T_{p^r} respects pointwise equality and the combinations f − s·g
    hkr_comm_pp         T_{p^r} T_{q^s} = T_{q^s} T_{p^r} for distinct primes p, q (LibHeckePowOp.hkr)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.HeckePowOp

namespace LibHeckePowComm
open DetChain LibRing LibMod LibHeckeOp LibHeckeLin LibHeckePowOp

variable {R : Type} (K : CRing R)

theorem hkr_ext2 (p : Nat) (c : R) (a b : Nat → R) (h : ∀ i, a i = b i) :
    ∀ r, (∀ n, hkr K p c r a n = hkr K p c r b n) ∧ (∀ n, hkr K p c (r + 1) a n = hkr K p c (r + 1) b n)
  | 0 => ⟨h, fun n => hk_ext K p c a b h n⟩
  | r + 1 => by
    obtain ⟨ih0, ih1⟩ := hkr_ext2 p c a b h r
    refine ⟨ih1, fun n => ?_⟩
    show K.add (hk K p c (hkr K p c (r + 1) a) n) (K.neg (K.mul c (hkr K p c r a n)))
      = K.add (hk K p c (hkr K p c (r + 1) b) n) (K.neg (K.mul c (hkr K p c r b n)))
    rw [hk_ext K p c _ _ ih1 n, ih0 n]

theorem hkr_ext (p : Nat) (c : R) (a b : Nat → R) (h : ∀ i, a i = b i) (r n : Nat) :
    hkr K p c r a n = hkr K p c r b n :=
  (hkr_ext2 K p c a b h r).1 n

theorem hkr_comb2 (p : Nat) (c s : R) (f g : Nat → R) :
    ∀ r, (∀ n, hkr K p c r (fun i => K.add (f i) (K.neg (K.mul s (g i)))) n
            = K.add (hkr K p c r f n) (K.neg (K.mul s (hkr K p c r g n))))
      ∧ (∀ n, hkr K p c (r + 1) (fun i => K.add (f i) (K.neg (K.mul s (g i)))) n
            = K.add (hkr K p c (r + 1) f n) (K.neg (K.mul s (hkr K p c (r + 1) g n))))
  | 0 => ⟨fun _ => rfl, fun n => hk_comb K p c s f g n⟩
  | r + 1 => by
    obtain ⟨ih0, ih1⟩ := hkr_comb2 p c s f g r
    refine ⟨ih1, fun n => ?_⟩
    show K.add (hk K p c (hkr K p c (r + 1) (fun i => K.add (f i) (K.neg (K.mul s (g i))))) n)
        (K.neg (K.mul c (hkr K p c r (fun i => K.add (f i) (K.neg (K.mul s (g i)))) n)))
      = K.add (K.add (hk K p c (hkr K p c (r + 1) f) n) (K.neg (K.mul c (hkr K p c r f n))))
          (K.neg (K.mul s (K.add (hk K p c (hkr K p c (r + 1) g) n) (K.neg (K.mul c (hkr K p c r g n))))))
    rw [hk_ext K p c _ _ ih1 n, hk_comb K p c s, ih0 n]
    generalize hk K p c (hkr K p c (r + 1) f) n = A
    generalize hk K p c (hkr K p c (r + 1) g) n = B
    generalize hkr K p c r f n = C
    generalize hkr K p c r g n = D
    lib_ring

theorem hkr_comb (p : Nat) (c s : R) (f g : Nat → R) (r n : Nat) :
    hkr K p c r (fun i => K.add (f i) (K.neg (K.mul s (g i)))) n
      = K.add (hkr K p c r f n) (K.neg (K.mul s (hkr K p c r g n))) :=
  (hkr_comb2 K p c s f g r).1 n

theorem hkr_comm_pp2 {p q : Nat} (hp1 : 1 < p) (hq1 : 1 < q) (hp : ∀ d, d ∣ p → d = 1 ∨ d = p)
    (hq : ∀ d, d ∣ q → d = 1 ∨ d = q) (hne : p ≠ q) (cp cq : R) (s : Nat) (a : Nat → R) :
    ∀ r, (∀ n, hkr K p cp r (hkr K q cq s a) n = hkr K q cq s (hkr K p cp r a) n)
      ∧ (∀ n, hkr K p cp (r + 1) (hkr K q cq s a) n = hkr K q cq s (hkr K p cp (r + 1) a) n)
  | 0 => ⟨fun _ => rfl, fun n => (hkr_comm K hq1 hp1 hq hp (fun e => hne e.symm) cq cp a s n).symm⟩
  | r + 1 => by
    obtain ⟨ih0, ih1⟩ := hkr_comm_pp2 hp1 hq1 hp hq hne cp cq s a r
    refine ⟨ih1, fun n => ?_⟩
    show K.add (hk K p cp (hkr K p cp (r + 1) (hkr K q cq s a)) n) (K.neg (K.mul cp (hkr K p cp r (hkr K q cq s a) n)))
      = hkr K q cq s (fun i => K.add (hk K p cp (hkr K p cp (r + 1) a) i) (K.neg (K.mul cp (hkr K p cp r a i)))) n
    rw [hkr_comb K q cq cp, hk_ext K p cp _ _ ih1 n, ih0 n,
      ← hkr_comm K hq1 hp1 hq hp (fun e => hne e.symm) cq cp _ s n]

theorem hkr_comm_pp {p q : Nat} (hp1 : 1 < p) (hq1 : 1 < q) (hp : ∀ d, d ∣ p → d = 1 ∨ d = p)
    (hq : ∀ d, d ∣ q → d = 1 ∨ d = q) (hne : p ≠ q) (cp cq : R) (a : Nat → R) (r s n : Nat) :
    hkr K p cp r (hkr K q cq s a) n = hkr K q cq s (hkr K p cp r a) n :=
  (hkr_comm_pp2 K hp1 hq1 hp hq hne cp cq s a r).1 n

end LibHeckePowComm

#print axioms LibHeckePowComm.hkr_ext
#print axioms LibHeckePowComm.hkr_comb
#print axioms LibHeckePowComm.hkr_comm_pp

#print axioms LibHeckePowComm.hkr_ext2
#print axioms LibHeckePowComm.hkr_comb2
#print axioms LibHeckePowComm.hkr_comm_pp2
