/-
  lib/WittVFpS.lean — T46 shared library: V F ≈ F V ≈ p on Witt vectors over a commutative ring up to equivalence
  with p ≈ 0 (lib/WittFrobPS, lib/WittPS, lib/WittFVS).
    vf_charp_s        p · x ≈ V(F x)
    fv_comm_charp_s   F(V x) ≈ V(F x)
  Here p = k + 2 is prime.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittProjS

namespace LibWittVFpS
open DetChain LibRing LibZp LibCReal LibSRingEv LibWittSR LibWittGhostS LibWittFS LibWittVshS LibWittPS LibWittFVS
  LibWittFrobPS

variable {T : Type} (S : SRing T) {k : Nat} (hp : Prime1 (k + 1)) (hc : S.eqv (natS S (k + 2)) S.zero)

include hc in
/-- **p ≈ V F when p ≈ 0.** -/
theorem vf_charp_s (x : Nat → T) (n : Nat) : S.eqv (pW_s S hp x n) (vsh_s S (Fw_s S hp x) n) :=
  S.trans (pW_charp_s S hp hc x n) (vsh_congr_s S _ _ (fun i => S.symm (fw_charp_s S hp hc x i)) n)

include hc in
/-- **F V ≈ V F when p ≈ 0.** -/
theorem fv_comm_charp_s (x : Nat → T) (n : Nat) : S.eqv (Fw_s S hp (vsh_s S x) n) (vsh_s S (Fw_s S hp x) n) :=
  S.trans (fw_vsh_s S hp x n) (vf_charp_s S hp hc x n)

end LibWittVFpS

#print axioms LibWittVFpS.vf_charp_s
#print axioms LibWittVFpS.fv_comm_charp_s
