/-
  lang/FpEmb — T49 (residue fields of degree f > 1): **the embedding 𝔽_p → F into any ring of characteristic p**,
  a ↦ a·1. With lang/CycBase it carries 𝔽_p[C_ℓ]/(N) into F[C_ℓ]/(N), so a field F ⊇ 𝔽_p containing an element of
  order ℓ gives the residue map at a prime above p of any degree.
    emb_md     (md n)·1 = n·1          (p·1 = 0)
    emb_add, emb_mul, emb_one          a ↦ a·1 is a ring map 𝔽_p → F
  Lean 4 core only, proofs by hand, no axioms.
-/
import lang.Frobenius
import lang.ZMod

namespace FpEmb

open FTAChain ZMod DetChain Frobenius

variable {T : Type} (F : CRing T) (m : Nat) (hp : nsm F (m + 1) F.one = F.zero)

/-- a ↦ a·1. -/
def emb (a : Zp m) : T := nsm F a.val F.one

include hp in
theorem emb_md (n : Nat) : nsm F (md m n) F.one = nsm F n F.one := by
  obtain ⟨q, hq⟩ := md_spec m n
  calc nsm F (md m n) F.one = F.add (nsm F (md m n) F.one) F.zero := by
        rw [F.add_comm]
        exact (F.zero_add _).symm
    _ = F.add (nsm F (md m n) F.one) (nsm F (q * (m + 1)) F.one) := by rw [nsm_char F (m + 1) q hp F.one]
    _ = nsm F (md m n + q * (m + 1)) F.one := (nsm_add F _ _ _).symm
    _ = nsm F n F.one := by rw [← hq]

include hp in
theorem emb_add (a b : Zp m) : emb F m ((ring m).add a b) = F.add (emb F m a) (emb F m b) := by
  show nsm F (md m (a.val + b.val)) F.one = _
  rw [emb_md F m hp]
  exact nsm_add F a.val b.val F.one

include hp in
theorem emb_mul (a b : Zp m) : emb F m ((ring m).mul a b) = F.mul (emb F m a) (emb F m b) := by
  show nsm F (md m (a.val * b.val)) F.one = _
  rw [emb_md F m hp, nsm_mul_nat F a.val F.one b.val, nsm_eq_mul F b.val]
  exact F.mul_comm _ _

include hp in
theorem emb_one : emb F m (ring m).one = F.one := by
  show nsm F (md m 1) F.one = F.one
  rw [emb_md F m hp]
  exact nsm_one F F.one

end FpEmb

#print axioms FpEmb.emb_md
#print axioms FpEmb.emb_add
#print axioms FpEmb.emb_mul
#print axioms FpEmb.emb_one
