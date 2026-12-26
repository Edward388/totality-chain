/-
  lib/acc/AccMixMod3Clu.lean — T46 shared library, P vs NP cell 5' (round 801). **The equal-mod-3 cluster case.** A
  cluster of gates in the MOD_3 part, all reading the same weighted sum sigma mod 3 (gate k reads Psi_k (a_k + e_k
  sigma), e_k = 1 or 2 for a sign flip), has XOR F sigma of period 3 (cF_per). If F vanishes at three residues
  s, s + r, s + 2r (large sets S, S - a, S - {a, b} with a, b of the same residue r) then F vanishes everywhere
  (cluster_mod3), in particular on every pair. Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccMixMod3Kap
namespace LibAccMixMod3Clu
set_option autoImplicit false
open LibAccMixW3 (K3)
open LibAccMixMod3Kap (per3_mul)
open LibAccMod3Cover (cover3)

structure Cg where
  psi : Nat → Bool
  a : Nat
  e : Nat

def cF : List Cg → Nat → Bool
  | [], _ => false
  | c :: cs, s => xor (c.psi (c.a + c.e * s)) (cF cs s)

theorem one_per (c : Cg) (h : K3 c.psi) (s : Nat) : c.psi (c.a + c.e * (s + 3)) = c.psi (c.a + c.e * s) := by
  have e1 : c.a + c.e * (s + 3) = c.a + c.e * s + 3 * c.e := by
    rw [Nat.mul_add, Nat.mul_comm c.e 3, Nat.add_assoc]
  rw [e1]; exact per3_mul c.psi h _ c.e

/-- **The cluster XOR has period 3.** -/
theorem cF_per : ∀ cs : List Cg, (∀ c, c ∈ cs → K3 c.psi) → ∀ s, cF cs (s + 3) = cF cs s
  | [], _, _ => rfl
  | c :: cs, h, s => by
    show xor (c.psi (c.a + c.e * (s + 3))) (cF cs (s + 3)) = xor (c.psi (c.a + c.e * s)) (cF cs s)
    rw [one_per c (h c (List.Mem.head cs)) s, cF_per cs (fun d hd => h d (List.Mem.tail c hd)) s]

/-- **Vanishing at three residues forces the cluster XOR to vanish everywhere.** -/
theorem cluster_mod3 (cs : List Cg) (h : ∀ c, c ∈ cs → K3 c.psi) (s r : Nat) (hr : r = 1 ∨ r = 2)
    (z0 : cF cs s = false) (z1 : cF cs (s + r) = false) (z2 : cF cs (s + 2 * r) = false) : ∀ x, cF cs x = false :=
  cover3 (cF cs) (cF_per cs h) s r hr z0 z1 z2

end LibAccMixMod3Clu

#print axioms LibAccMixMod3Clu.cF
#print axioms LibAccMixMod3Clu.one_per
#print axioms LibAccMixMod3Clu.cF_per
#print axioms LibAccMixMod3Clu.cluster_mod3
