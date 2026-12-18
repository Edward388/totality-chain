/-
  lib/EsymChiBridge.lean — T46 shared library: the bridge between Sym^n root lists (lib/TlatSymEsym.rts)
  and the SU(2) characters chi_n(t, d) of lib/SU2Char.
    tr_rts_shift  tr(rts a b i (j+1)) = b · tr(rts a b i j)
    tr_rts_succ   S_(n+1) = a^(n+1) + b S_n          (S_n = tr Sym^n [a, b])
    chi_succ      chi_(n+1)(a+b, ab) = a^(n+1) + b chi_n(a+b, ab)
    rts_chi       tr Sym^n [a, b] = chi_n(a + b, ab)
    pj_rts_chi    p_j(Sym^N [a, b]) = chi_N(a^j + b^j, (ab)^j)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymAdams3
import lib.SU2Char

namespace LibEsymChiBridge
open DetChain LibRing LibNewton LibEsymAltKChar LibTlatSymEsym LibSU2Char LibEsymSymPowH

section
variable {V : Type} (K : CRing V) (a b : V)

theorem tr_rts_shift : ∀ (i j : Nat), tr K (rts K a b i (j + 1)) = K.mul b (tr K (rts K a b i j))
  | 0, j => by
    show K.add (K.mul (LibTlatUpPow.pw K b j) b) K.zero = K.mul b (K.add (LibTlatUpPow.pw K b j) K.zero)
    lib_ring
  | i + 1, j => by
    show K.add (K.mul (LibTlatUpPow.pw K a (i + 1)) (K.mul (LibTlatUpPow.pw K b j) b)) (tr K (rts K a b i (j + 1 + 1)))
      = K.mul b (K.add (K.mul (LibTlatUpPow.pw K a (i + 1)) (LibTlatUpPow.pw K b j)) (tr K (rts K a b i (j + 1))))
    rw [tr_rts_shift i (j + 1)]
    lib_ring

theorem tr_rts_succ (n : Nat) :
    tr K (rts K a b (n + 1) 0) = K.add (LibTlatUpPow.pw K a (n + 1)) (K.mul b (tr K (rts K a b n 0))) := by
  show K.add (K.mul (LibTlatUpPow.pw K a (n + 1)) K.one) (tr K (rts K a b n (0 + 1))) = _
  rw [tr_rts_shift]
  lib_ring

theorem chi_succ_pair : ∀ n : Nat,
    And (chi K (K.add a b) (K.mul a b) (n + 1) = K.add (LibTlatUpPow.pw K a (n + 1)) (K.mul b (chi K (K.add a b) (K.mul a b) n)))
      (chi K (K.add a b) (K.mul a b) (n + 2) = K.add (LibTlatUpPow.pw K a (n + 2)) (K.mul b (chi K (K.add a b) (K.mul a b) (n + 1))))
  | 0 => by
    have h1 : chi K (K.add a b) (K.mul a b) 1 = K.add (LibTlatUpPow.pw K a 1) (K.mul b (chi K (K.add a b) (K.mul a b) 0)) := by
      show K.add (K.mul (K.add a b) K.one) (K.neg (K.mul (K.mul a b) K.zero)) = K.add (K.mul K.one a) (K.mul b K.one)
      lib_ring
    refine ⟨h1, ?_⟩
    rw [chi_rec, h1]
    show _ = K.add (K.mul (K.mul K.one a) a) (K.mul b (K.add (K.mul K.one a) (K.mul b K.one)))
    show K.add (K.mul (K.add a b) (K.add (K.mul K.one a) (K.mul b K.one))) (K.neg (K.mul (K.mul a b) K.one)) = _
    lib_ring
  | n + 1 => by
    have ⟨_, h1⟩ := chi_succ_pair n
    refine ⟨h1, ?_⟩
    rw [chi_rec, h1]
    show K.add (K.mul (K.add a b) (K.add (K.mul (LibTlatUpPow.pw K a (n + 1)) a) (K.mul b (chi K (K.add a b) (K.mul a b) (n + 1)))))
        (K.neg (K.mul (K.mul a b) (chi K (K.add a b) (K.mul a b) (n + 1))))
      = K.add (K.mul (K.mul (LibTlatUpPow.pw K a (n + 1)) a) a)
          (K.mul b (K.add (K.mul (LibTlatUpPow.pw K a (n + 1)) a) (K.mul b (chi K (K.add a b) (K.mul a b) (n + 1)))))
    lib_ring

theorem chi_succ (n : Nat) :
    chi K (K.add a b) (K.mul a b) (n + 1) = K.add (LibTlatUpPow.pw K a (n + 1)) (K.mul b (chi K (K.add a b) (K.mul a b) n)) :=
  (chi_succ_pair K a b n).1

/-- **The bridge: the trace of Sym^n [a, b] is the SU(2) character chi_n(a + b, ab).** -/
theorem rts_chi : ∀ n : Nat, tr K (rts K a b n 0) = chi K (K.add a b) (K.mul a b) n
  | 0 => by show K.add K.one K.zero = K.one; lib_ring
  | n + 1 => by rw [tr_rts_succ, chi_succ, rts_chi n]

/-- **Adams operations on SU(2) characters.** -/
theorem pj_rts_chi (N j : Nat) :
    pj K (rts K a b N 0) j
      = chi K (K.add (LibTlatUpPow.pw K a j) (LibTlatUpPow.pw K b j)) (LibTlatUpPow.pw K (K.mul a b) j) N := by
  rw [LibEsymAdams3.pj_rts, rts_chi, pw_hom]
end

end LibEsymChiBridge

#print axioms LibEsymChiBridge.tr_rts_shift
#print axioms LibEsymChiBridge.tr_rts_succ
#print axioms LibEsymChiBridge.chi_succ_pair
#print axioms LibEsymChiBridge.chi_succ
#print axioms LibEsymChiBridge.rts_chi
#print axioms LibEsymChiBridge.pj_rts_chi
