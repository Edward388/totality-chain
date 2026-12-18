/-
  lib/EsymAltKQBin.lean — T46 shared library: exterior powers of symmetric powers of GL2 in trace form,
    e_(k+1)(Sym^(n+k) [a, b]) = (a b)^tri(k) · h_(k+1)(Sym^n [a, b])
  i.e. tr Lambda^(k+1) Sym^(n+k) = det^(k(k+1)/2) · tr Sym^(k+1) Sym^n  (the q-binomial symmetry, homogenized).
    e1_h1      e_1 = h_1
    E, E_rec   E N k = e_k(Sym^N roots);  E (N+1) (k+1) = b^(k+1) E N (k+1) + a^(N+1) b^k E N k
    EH         the identity above, for all n and k (outer induction on k, inner on n, with LibEsymHermite.H_rec1)
    altk_symk_tr   tr Lambda^(k+1)(Sym^(n+k)) = (ab)^tri(k) · tr Sym^(k+1)(Sym^n)
    alt3_sym       tr Lambda^3(Sym^(n+2)) = (ab)^3 · tr Sym^3(Sym^n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymHermite
import lib.EsymSymDetTop
import lib.EsymAltK

namespace LibEsymAltKQBin
open DetChain LibRing LibNewton LibHDual LibTlatSymEsym LibEsymSymPow LibEsymSymPowH LibEsymHermite LibEsymSymDet

section
variable {V : Type} (K : CRing V)

theorem e1_h1 : ∀ L : List V, esym K L 1 = hh K L 1
  | [] => rfl
  | c :: L => by
    show K.add (esym K L 1) (K.mul c (esym K L 0)) = K.add (hh K L 1) (K.mul c (hh K L 0))
    rw [e1_h1 L, LibEsymRevL.esym_nil_zero, hh_zero]

variable (a b : V)

def E (N k : Nat) : V := esym K (rts K a b N 0) k

theorem E_rec (N k : Nat) :
    E K a b (N + 1) (k + 1) = K.add (K.mul (LibTlatUpPow.pw K b (k + 1)) (E K a b N (k + 1)))
      (K.mul (K.mul (LibTlatUpPow.pw K a (N + 1)) (LibTlatUpPow.pw K b 0)) (K.mul (LibTlatUpPow.pw K b k) (E K a b N k))) := by
  show esym K (rts K a b (N + 1) 0) (k + 1) = _
  rw [LibEsymCGStep.rts_succ_split K a b N]
  show K.add (esym K ((rts K a b N 0).map (K.mul b)) (k + 1))
    (K.mul (K.mul (LibTlatUpPow.pw K a (N + 1)) (LibTlatUpPow.pw K b 0)) (esym K ((rts K a b N 0).map (K.mul b)) k)) = _
  rw [LibTlatSymScale.esym_map_scale, LibTlatSymScale.esym_map_scale]
  rfl

theorem EH_zero (n : Nat) : E K a b (n + 0) 1 = K.mul (LibTlatUpPow.pw K (K.mul a b) (tri 0)) (H K a b n 1) := by
  show esym K (rts K a b n 0) 1 = K.mul K.one (hh K (rts K a b n 0) 1)
  rw [e1_h1]; lib_ring

theorem EH_succ (k : Nat)
    (ih : ∀ n, E K a b (n + k) (k + 1) = K.mul (LibTlatUpPow.pw K (K.mul a b) (tri k)) (H K a b n (k + 1))) :
    ∀ n, E K a b (n + (k + 1)) (k + 1 + 1) = K.mul (LibTlatUpPow.pw K (K.mul a b) (tri (k + 1))) (H K a b n (k + 1 + 1))
  | 0 => by
    rw [show 0 + (k + 1) = k + 1 from by lib_nat, H_base]
    show esym K (rts K a b (k + 1) 0) (k + 1 + 1) = _
    rw [LibEsymSymDetTop.esym_top_rts]; lib_ring
  | n + 1 => by
    have h1 : E K a b (n + 1 + k) (k + 1 + 1)
        = K.mul (LibTlatUpPow.pw K (K.mul a b) (tri (k + 1))) (H K a b n (k + 1 + 1)) := by
      rw [show n + 1 + k = n + (k + 1) from by lib_nat]; exact EH_succ k ih n
    have h2 := ih (n + 1)
    show E K a b (n + 1 + k + 1) (k + 1 + 1) = _
    rw [E_rec, h1, h2, H_rec1 K a b n (k + 1),
      show LibTlatUpPow.pw K a (n + 1 + k + 1) = K.mul (LibTlatUpPow.pw K a (n + 1)) (LibTlatUpPow.pw K a (k + 1))
        from pw_add K a (n + 1) (k + 1),
      show LibTlatUpPow.pw K (K.mul a b) (tri (k + 1))
        = K.mul (LibTlatUpPow.pw K (K.mul a b) (tri k)) (LibTlatUpPow.pw K (K.mul a b) (k + 1))
        from pw_add K (K.mul a b) (tri k) (k + 1),
      pw_mul K a b (k + 1), show LibTlatUpPow.pw K b 0 = K.one from rfl]
    show _ = K.mul _ (K.add _ (K.mul (K.mul (LibTlatUpPow.pw K a (n + 1)) K.one) _))
    lib_ring

/-- **e_(k+1)(Sym^(n+k)) = (ab)^tri(k) h_(k+1)(Sym^n).** -/
theorem EH : ∀ (k n : Nat), E K a b (n + k) (k + 1) = K.mul (LibTlatUpPow.pw K (K.mul a b) (tri k)) (H K a b n (k + 1))
  | 0, n => EH_zero K a b n
  | k + 1, n => EH_succ K a b k (EH k) n

/-- **tr Lambda^(k+1)(Sym^(n+k)) = det^tri(k) · tr Sym^(k+1)(Sym^n).** -/
theorem altk_symk_tr (n k : Nat) :
    tr K (LibEsymAltK.altk K (rts K a b (n + k) 0) (k + 1))
      = K.mul (LibTlatUpPow.pw K (K.mul a b) (tri k)) (tr K (symk K (symk K [a, b] n) (k + 1))) := by
  rw [LibEsymAltK.tr_altk, symk_std K, tr_symk]
  exact EH K a b k n

theorem alt3_sym (n : Nat) :
    tr K (LibEsymAltK.altk K (rts K a b (n + 2) 0) 3)
      = K.mul (LibTlatUpPow.pw K (K.mul a b) 3) (tr K (symk K (symk K [a, b] n) 3)) :=
  altk_symk_tr K a b n 2
end

end LibEsymAltKQBin

#print axioms LibEsymAltKQBin.e1_h1
#print axioms LibEsymAltKQBin.E_rec
#print axioms LibEsymAltKQBin.EH_zero
#print axioms LibEsymAltKQBin.EH_succ
#print axioms LibEsymAltKQBin.EH
#print axioms LibEsymAltKQBin.altk_symk_tr
#print axioms LibEsymAltKQBin.alt3_sym
