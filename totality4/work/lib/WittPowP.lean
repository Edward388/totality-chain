/-
  lib/WittPowP.lean — T46 shared library: in characteristic p, p^i · [a] = V^i [a^(p^i)] on Witt vectors
  (lib/WittVFp, lib/WittExpand).
    pN i x            p^i · x (iterated Witt multiple)
    vsh_vshN          V (V^i y) = V^i (V y)
    pw_vshN           (V^i t)^p coordinatewise = V^i (t^p)
    pN_teich          p^i · [a] = V^i [a^(p^i)]  when p = 0
  Here p = k + 2 is prime.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittExpand
import lib.WittVFp

namespace LibWittPowP
open DetChain LibRing LibZp LibWittAny LibWittVT LibWittTeich LibWittFVp LibWittVFp LibWittExpand

variable {k : Nat} (hp : Prime1 (k + 1)) {S : Type} (L : CRing S)

/-- p^i · x. -/
def pN : Nat → (Nat → S) → Nat → S
  | 0, x => x
  | i + 1, x => pW hp L (pN i x)

theorem vsh_vshN : ∀ i (y : Nat → S) j, vsh L (vshN L i y) j = vshN L i (vsh L y) j
  | 0, _, _ => rfl
  | i + 1, y, j => vsh_vshN i (vsh L y) j

theorem pw_vshN (m : Nat) (hm : 0 < m) : ∀ i (t : Nat → S) j, pw L (vshN L i t j) m = vshN L i (fun j => pw L (t j) m) j
  | 0, _, _ => rfl
  | i + 1, t, j => (pw_vshN m hm i (vsh L t) j).trans (vshN_congr L i _ _ (fun j' => by
      cases j' with
      | zero => exact pw_zero_pos L m hm
      | succ j' => rfl) j)

theorem pw_teich (m : Nat) (hm : 0 < m) (a : S) : ∀ j, pw L (teich L a j) m = teich L (pw L a m) j
  | 0 => rfl
  | _ + 1 => pw_zero_pos L m hm

/-- **p^i · [a] = V^i [a^(p^i)] in characteristic p.** -/
theorem pN_teich (hc : castN L (k + 2) = L.zero) (a : S) :
    ∀ i n, pN hp L i (teich L a) n = vshN L i (teich L (pw L a (Nat.pow (k + 2) i))) n
  | 0, n => by
    show teich L a n = teich L (pw L a 1) n
    rw [show pw L a 1 = a by show L.mul L.one a = a; exact L.one_mul a]
  | i + 1, n => by
    have hp0 : 0 < k + 2 := Nat.zero_lt_succ _
    show pW hp L (pN hp L i (teich L a)) n = _
    rw [pW_charp hp L hc]
    refine (vsh_congr L _ _ (fun j => by rw [pN_teich hc a i j]) n).trans ?_
    refine (vsh_congr L _ _ (fun j => pw_vshN L (k + 2) hp0 i _ j) n).trans ?_
    refine (vsh_vshN L i _ n).trans ?_
    show vshN L i (vsh L _) n = vshN L i (vsh L (teich L (pw L a (Nat.pow (k + 2) i * (k + 2))))) n
    refine vshN_congr L i _ _ (vsh_congr L _ _ (fun j => ?_)) n
    rw [pw_teich L (k + 2) hp0, LibEuler.pw_mul_r]

end LibWittPowP

#print axioms LibWittPowP.pN
#print axioms LibWittPowP.vsh_vshN
#print axioms LibWittPowP.pw_vshN
#print axioms LibWittPowP.pw_teich
#print axioms LibWittPowP.pN_teich
