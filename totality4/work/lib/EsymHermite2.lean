/-
  lib/EsymHermite2.lean — T46 shared library: trace form of Hermite reciprocity for m = 2,
    tr Sym^n(Sym^2 [a, b]) = tr Sym^2(Sym^n [a, b])        (every n)
  i.e. h_n(a^2, ab, b^2) = Σ_j (ab)^(2j) h_(2n-4j)(a, b).
    esym_tr    e_1 = trace
    pw_mul2    (x x)^k = x^(k+k)
    S_rec      tr Sym^(m+2) = a^(m+2) + b^(m+2) + ab · tr Sym^m
    P_rec      tr pl (n+1) = h_(n+1)(a^2, b^2) + ab · tr pl n   (two-step induction)
    hermite2   the trace identity
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymSymPowTr
import lib.EsymPlethClosed
import lib.SymPerm

namespace LibEsymHermite2
open DetChain LibRing LibNewton LibHDual LibTlatSymEsym LibEsymSym2Alt2 LibEsymSymPow LibEsymSymPowH
  LibEsymSymPowTr LibEsymPlethClosed

section
variable {V : Type} (K : CRing V)

theorem esym_tr : ∀ L : List V, esym K L 1 = tr K L
  | [] => rfl
  | x :: L => by
    rw [esym_cons]
    show K.add (esym K L 1) (K.mul x (esym K L 0)) = K.add x (tr K L)
    rw [esym_tr L, LibEsymCancel.esym_zero' K L]; lib_ring

theorem pw_mul2 (x : V) : ∀ k, LibTlatUpPow.pw K (K.mul x x) k = LibTlatUpPow.pw K x (k + k)
  | 0 => rfl
  | k + 1 => by
    rw [show k + 1 + (k + 1) = k + k + 1 + 1 from by lib_nat]
    show K.mul (LibTlatUpPow.pw K (K.mul x x) k) (K.mul x x)
      = K.mul (K.mul (LibTlatUpPow.pw K x (k + k)) x) x
    rw [pw_mul2 x k]; lib_ring

theorem S_rec (a b : V) (m : Nat) :
    tr K (rts K a b (m + 2) 0) = K.add (K.add (LibTlatUpPow.pw K a (m + 2)) (LibTlatUpPow.pw K b (m + 2)))
      (K.mul (K.mul a b) (tr K (rts K a b m 0))) := by
  rw [tr_perm K (LibEsymSymLBridge.rts_two K a b m), tr_app, tr_map]
  show K.add (K.add (LibTlatUpPow.pw K a (m + 2)) (K.add (LibTlatUpPow.pw K b (m + 2)) K.zero)) _ = _
  lib_ring

theorem S_idx (a b : V) {m m' : Nat} (h : m = m') : tr K (rts K a b m 0) = tr K (rts K a b m' 0) := by rw [h]

/-- h_m(a^2, b^2) as a trace of the Sym^m root list of (a^2, b^2). -/
theorem H_tr (a b : V) (m : Nat) :
    hh K [K.mul a a, K.mul b b] m = tr K (rts K (K.mul a a) (K.mul b b) m 0) := by
  rw [← tr_symk K, symk_std K]

theorem P_rec (a b : V) : ∀ n : Nat,
    tr K (pl K a b (n + 1)) = K.add (hh K [K.mul a a, K.mul b b] (n + 1)) (K.mul (K.mul a b) (tr K (pl K a b n)))
  | 0 => by
    rw [H_tr]
    show tr K (rts K a b (0 + 2) 0) = K.add (tr K (rts K (K.mul a a) (K.mul b b) 1 0))
      (K.mul (K.mul a b) (tr K (rts K a b 0 0)))
    rw [S_rec]
    show K.add (K.add (K.mul (K.mul K.one a) a) (K.mul (K.mul K.one b) b))
        (K.mul (K.mul a b) (K.add K.one K.zero))
      = K.add (K.add (K.mul (K.mul K.one (K.mul a a)) K.one) (K.add (K.mul K.one (K.mul b b)) K.zero))
        (K.mul (K.mul a b) (K.add K.one K.zero))
    lib_ring
  | 1 => by
    rw [H_tr]
    show tr K (rts K a b (0 + 0 + 4) 0 ++ (((rts K a b 0 0).map (K.mul (K.mul a b))).map (K.mul (K.mul a b))))
      = K.add (tr K (rts K (K.mul a a) (K.mul b b) (0 + 2) 0)) (K.mul (K.mul a b) (tr K (rts K a b (0 + 2) 0)))
    rw [tr_app, S_rec K (K.mul a a), S_idx K a b (show 0 + 0 + 4 = 2 + 2 from rfl), S_rec K a b 2, S_rec K a b 0, tr_map, tr_map,
      pw_mul2, pw_mul2]
    show K.add (K.add (K.add (LibTlatUpPow.pw K a 4) (LibTlatUpPow.pw K b 4)) (K.mul (K.mul a b)
        (K.add (K.add (LibTlatUpPow.pw K a 2) (LibTlatUpPow.pw K b 2)) (K.mul (K.mul a b) (K.add K.one K.zero)))))
        (K.mul (K.mul a b) (K.mul (K.mul a b) (K.add K.one K.zero)))
      = K.add (K.add (K.add (LibTlatUpPow.pw K a 4) (LibTlatUpPow.pw K b 4))
          (K.mul (K.mul (K.mul a a) (K.mul b b)) (K.add K.one K.zero)))
        (K.mul (K.mul a b) (K.add (K.add (LibTlatUpPow.pw K a 2) (LibTlatUpPow.pw K b 2))
          (K.mul (K.mul a b) (K.add K.one K.zero))))
    lib_ring
  | n + 2 => by
    have ih := P_rec a b n
    rw [H_tr] at ih ⊢
    show tr K (rts K a b (n + 1 + (n + 1) + 4) 0
        ++ ((pl K a b (n + 1)).map (K.mul (K.mul a b))).map (K.mul (K.mul a b)))
      = K.add (tr K (rts K (K.mul a a) (K.mul b b) (n + 1 + 2) 0)) (K.mul (K.mul a b)
        (tr K (rts K a b (n + n + 4) 0 ++ ((pl K a b n).map (K.mul (K.mul a b))).map (K.mul (K.mul a b)))))
    rw [tr_app, tr_app, S_idx K a b (show n + 1 + (n + 1) + 4 = (n + n + 4) + 2 from by lib_nat), S_rec K a b (n + n + 4),
      S_rec K (K.mul a a), tr_map, tr_map, tr_map, tr_map, ih, pw_mul2, pw_mul2,
      show n + 1 + 2 + (n + 1 + 2) = n + n + 4 + 2 from by lib_nat]
    lib_ring

/-- **Hermite reciprocity (trace form, m = 2): tr Sym^n(Sym^2) = tr Sym^2(Sym^n).** -/
theorem hermite2 (a b : V) : ∀ n : Nat,
    tr K (symk K (sym2L K [a, b]) n) = tr K (sym2L K (symk K [a, b] n)) := by
  intro n
  rw [symk_std K, ← esym_tr K (sym2L K _), sym2_closed K a b n 1, esym_tr, tr_symk]
  show hh K [K.mul a a, K.mul a b, K.mul b b] n = _
  rw [LibSymPerm.hh_perm K (List.Perm.swap (K.mul a b) (K.mul a a) [K.mul b b]) n]
  induction n with
  | zero => rw [hh_zero]; show K.one = K.add K.one K.zero; lib_ring
  | succ n ih =>
    show K.add (hh K [K.mul a a, K.mul b b] (n + 1)) (K.mul (K.mul a b) (hh K [K.mul a b, K.mul a a, K.mul b b] n)) = _
    rw [ih, P_rec K a b n]
end

end LibEsymHermite2

#print axioms LibEsymHermite2.esym_tr
#print axioms LibEsymHermite2.pw_mul2
#print axioms LibEsymHermite2.S_rec
#print axioms LibEsymHermite2.H_tr
#print axioms LibEsymHermite2.P_rec
#print axioms LibEsymHermite2.hermite2

#print axioms LibEsymHermite2.S_idx
