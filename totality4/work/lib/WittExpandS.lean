/-
  lib/WittExpandS.lean — T46 shared library: the finite Teichmuller expansion and p^i [a] = V^i [a^(p^i)] for Witt
  vectors over a commutative ring up to equivalence (lib/CReal's SRing; lib/WittSplit, lib/WittPS).
    vshN_s, vshN_congr_s, vshN_add_s     V^m up to equivalence
    tsum_s, expand_s                     x ≈ Σ_(i<m) V^i [x_i] + V^m(x_m, x_(m+1), …)
    pwS_add, pwS_mul_r                   a^(u+v) ≈ a^u a^v,  a^(m n) ≈ (a^m)^n
    pN_s, pN_teich_s                     p^i · [a] ≈ V^i [a^(p^i)]  when p ≈ 0
  Here p = k + 2 is prime.  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.WittPowP

namespace LibWittExpandS
open DetChain LibRing LibZp LibCReal LibSRingEv LibWittAny LibWittSR LibWittMapS LibWittGhostS LibWittVshS LibWittSplit LibWittPS

variable {T : Type} (S : SRing T)

/-- V^m. -/
def vshN_s : Nat → (Nat → T) → Nat → T
  | 0, x => x
  | m + 1, x => vshN_s m (vsh_s S x)

theorem vshN_congr_s : ∀ m (f g : Nat → T), (∀ i, S.eqv (f i) (g i)) → ∀ i, S.eqv (vshN_s S m f i) (vshN_s S m g i)
  | 0, _, _, h => h
  | m + 1, f, g, h => vshN_congr_s m _ _ (vsh_congr_s S f g h)

theorem vsh_vshN_s : ∀ i (y : Nat → T) j, vsh_s S (vshN_s S i y) j = vshN_s S i (vsh_s S y) j
  | 0, _, _ => rfl
  | i + 1, y, j => vsh_vshN_s i (vsh_s S y) j

theorem teich_congr_s {a b : T} (h : S.eqv a b) : ∀ j, S.eqv (teich_s S a j) (teich_s S b j)
  | 0 => h
  | _ + 1 => S.refl _

theorem pwS_add (a : T) (u : Nat) : ∀ v, S.eqv (pwS S a (u + v)) (S.mul (pwS S a u) (pwS S a v))
  | 0 => S.symm (S.trans (S.mul_comm _ _) (S.one_mul _))
  | v + 1 => S.trans (S.mul_congr (pwS_add a u v) (S.refl _)) (S.mul_assoc _ _ _)

theorem pwS_mul_r (a : T) (m : Nat) : ∀ n, S.eqv (pwS S a (m * n)) (pwS S (pwS S a m) n)
  | 0 => S.refl _
  | n + 1 => S.trans (pwS_add S a (m * n) m) (S.mul_congr (pwS_mul_r a m n) (S.refl _))

theorem pwS_zero_pos : ∀ m, 0 < m → S.eqv (pwS S S.zero m) S.zero
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | _ + 1, _ => mul_zero_s S _

theorem pw_vshN_s (m : Nat) (hm : 0 < m) : ∀ i (t : Nat → T) j,
    S.eqv (pwS S (vshN_s S i t j) m) (vshN_s S i (fun j => pwS S (t j) m) j)
  | 0, _, _ => S.refl _
  | i + 1, t, j => S.trans (pw_vshN_s m hm i (vsh_s S t) j) (vshN_congr_s S i _ _ (fun j' => by
      cases j' with
      | zero => exact pwS_zero_pos S m hm
      | succ j' => exact S.refl _) j)

theorem pw_teich_s (m : Nat) (hm : 0 < m) (a : T) : ∀ j, S.eqv (pwS S (teich_s S a j) m) (teich_s S (pwS S a m) j)
  | 0 => S.refl _
  | _ + 1 => pwS_zero_pos S m hm

variable {k : Nat} (hp : Prime1 (k + 1))

theorem vshN_add_s : ∀ m (a b : Nat → T) i,
    S.eqv (vshN_s S m (wadd_s hp S a b) i) (wadd_s hp S (vshN_s S m a) (vshN_s S m b) i)
  | 0, _, _, _ => S.refl _
  | m + 1, a, b, i => S.trans (vshN_congr_s S m _ _ (vsh_add_s S hp a b) i) (vshN_add_s m _ _ i)

/-- Σ_(i<m) V^i [x_i]. -/
def tsum_s (x : Nat → T) : Nat → Nat → T
  | 0 => wzero_s S
  | m + 1 => wadd_s hp S (tsum_s x m) (vshN_s S m (teich_s S (x m)))

/-- **x ≈ Σ_(i<m) V^i [x_i] + V^m(x_m, x_(m+1), …).** -/
theorem expand_s (x : Nat → T) : ∀ m n, S.eqv (x n) (wadd_s hp S (tsum_s S hp x m) (vshN_s S m (fun i => x (i + m))) n)
  | 0, n => S.symm (ws_zero_add hp S _ n)
  | m + 1, n => by
    let y : Nat → T := fun i => x (i + m)
    have hy : ∀ i, S.eqv (y i) (wadd_s hp S (teich_s S (x m)) (vsh_s S (fun i => x (i + (m + 1)))) i) := fun i =>
      S.trans (split_s hp S y i) (wadd_congr_s hp S (fun j => by
        cases j with
        | zero => show S.eqv (x (0 + m)) (x m); rw [Nat.zero_add]; exact S.refl _
        | succ j => exact S.refl _) (vsh_congr_s S _ _ (fun j => by
          show S.eqv (x (j + 1 + m)) (x (j + (m + 1)))
          rw [show j + 1 + m = j + (m + 1) by lib_nat]; exact S.refl _)) i)
    refine S.trans (expand_s x m n) (S.trans (wadd_congr_s hp S (fun _ => S.refl _)
      (fun i => S.trans (vshN_congr_s S m _ _ hy i) (vshN_add_s S hp m _ _ i)) n) ?_)
    exact S.symm (ws_add_assoc hp S _ _ _ n)

/-- p^i · x. -/
def pN_s : Nat → (Nat → T) → Nat → T
  | 0, x => x
  | i + 1, x => pW_s S hp (pN_s i x)

/-- **p^i · [a] ≈ V^i [a^(p^i)] when p ≈ 0.** -/
theorem pN_teich_s (hc : S.eqv (natS S (k + 2)) S.zero) (a : T) :
    ∀ i n, S.eqv (pN_s S hp i (teich_s S a) n) (vshN_s S i (teich_s S (pwS S a (Nat.pow (k + 2) i))) n)
  | 0, n => teich_congr_s S (S.symm (S.one_mul a)) n
  | i + 1, n => by
    have hp0 : 0 < k + 2 := Nat.zero_lt_succ _
    refine S.trans (pW_charp_s S hp hc _ n) ?_
    refine S.trans (vsh_congr_s S _ _ (fun j => pwS_congr S (pN_teich_s hc a i j) _) n) ?_
    refine S.trans (vsh_congr_s S _ _ (fun j => pw_vshN_s S (k + 2) hp0 i _ j) n) ?_
    refine S.trans (vsh_congr_s S _ _ (vshN_congr_s S i _ _ (pw_teich_s S (k + 2) hp0 _)) n) ?_
    rw [vsh_vshN_s]
    exact vshN_congr_s S i _ _ (vsh_congr_s S _ _ (teich_congr_s S (S.symm (pwS_mul_r S a (Nat.pow (k + 2) i) (k + 2))))) n

end LibWittExpandS

#print axioms LibWittExpandS.vshN_s
#print axioms LibWittExpandS.vshN_congr_s
#print axioms LibWittExpandS.vsh_vshN_s
#print axioms LibWittExpandS.teich_congr_s
#print axioms LibWittExpandS.pwS_add
#print axioms LibWittExpandS.pwS_mul_r
#print axioms LibWittExpandS.pwS_zero_pos
#print axioms LibWittExpandS.pw_vshN_s
#print axioms LibWittExpandS.pw_teich_s
#print axioms LibWittExpandS.vshN_add_s
#print axioms LibWittExpandS.tsum_s
#print axioms LibWittExpandS.expand_s
#print axioms LibWittExpandS.pN_s
#print axioms LibWittExpandS.pN_teich_s
