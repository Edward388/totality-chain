/-
  lib/EsymChiBridge2.lean — T46 shared library: symmetric-power traces in the language of SU(2) characters
  chi_n = chi_n(t, d), t = a + b, d = ab (lib/EsymChiBridge.rts_chi).
    pow_chi       a^(n+2) + b^(n+2) = chi_(n+2) − d chi_n
    Tq, Tq_rec    T_0 = 1, T_1 = chi_2, T_(n+2) = chi_(2n+4) + d^2 T_n
    tr_pl         tr (pl n) = T_n      (pl = lib/EsymPlethClosed.pl)
    sym2_chi      tr Sym^2(Sym^n [a, b]) = T_n
    alt2_chi      tr Lambda^2(Sym^(n+1) [a, b]) = d T_n
    cg_chi        chi_(m+n) chi_n = tr (cgl m n), and tr (cgl m (n+1)) = chi_(m+2n+2) + d tr (cgl m n)
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.EsymChiBridge
import lib.EsymAlt2Closed
import lib.EsymCGAdams
import lib.EsymHermite2

namespace LibEsymChiBridge2
open DetChain LibRing LibNewton LibEsymAltKChar LibTlatSymEsym LibSU2Char LibEsymSymPowH LibEsymChiBridge
  LibEsymPlethClosed LibEsymCGAll

section
variable {V : Type} (K : CRing V) (a b : V)

/-- abbreviation for chi_n(a + b, ab). -/
def X (n : Nat) : V := chi K (K.add a b) (K.mul a b) n

theorem pow_chi (n : Nat) :
    K.add (LibTlatUpPow.pw K a (n + 2)) (LibTlatUpPow.pw K b (n + 2))
      = K.add (X K a b (n + 2)) (K.neg (K.mul (K.mul a b) (X K a b n))) := by
  show _ = K.add (chi K (K.add a b) (K.mul a b) (n + 2)) (K.neg (K.mul (K.mul a b) (chi K (K.add a b) (K.mul a b) n)))
  rw [← rts_chi, ← rts_chi, LibEsymHermite2.S_rec]
  lib_ring

/-- The Sym^2(Sym^n) trace sequence in characters. -/
def Tq : Nat → V
  | 0 => K.one
  | 1 => X K a b 2
  | n + 2 => K.add (X K a b (n + n + 4)) (K.mul (K.mul (K.mul a b) (K.mul a b)) (Tq n))

theorem Tq_rec (n : Nat) :
    Tq K a b (n + 2) = K.add (X K a b (n + n + 4)) (K.mul (K.mul (K.mul a b) (K.mul a b)) (Tq K a b n)) := rfl

theorem tr_pl : ∀ n : Nat, tr K (pl K a b n) = Tq K a b n
  | 0 => by show tr K (rts K a b 0 0) = K.one; rw [rts_chi]; rfl
  | 1 => by show tr K (rts K a b 2 0) = X K a b 2; rw [rts_chi]; rfl
  | n + 2 => by
    show tr K (rts K a b (n + n + 4) 0 ++ ((pl K a b n).map (K.mul (K.mul a b))).map (K.mul (K.mul a b))) = _
    rw [tr_app, tr_map, tr_map, tr_pl n, rts_chi]
    show K.add (X K a b (n + n + 4)) _ = _
    rw [Tq_rec]; lib_ring

theorem sym2_chi (n : Nat) : tr K (LibEsymSym2Alt2.sym2L K (rts K a b n 0)) = Tq K a b n := by
  rw [← e1_tr, LibEsymAlt2Closed.sym2_trace_rts, e1_tr, tr_pl]

theorem alt2_chi (n : Nat) :
    tr K (LibEsymSym2Alt2.alt2L K (rts K a b (n + 1) 0)) = K.mul (K.mul a b) (Tq K a b n) := by
  rw [← e1_tr, LibEsymAlt2Closed.alt2_closed K a b n 1, e1_tr, tr_map, tr_pl]

theorem cg_chi (m n : Nat) :
    K.mul (X K a b (m + n)) (X K a b n) = tr K (cgl K a b m n) := by
  show K.mul (chi K (K.add a b) (K.mul a b) (m + n)) (chi K (K.add a b) (K.mul a b) n) = _
  rw [← rts_chi, ← rts_chi, ← LibEsymSymPowTr.tr_prod]
  exact LibEsymSymPowTr.tr_perm K (cg_perm K a b n m)

theorem cgl_chi_succ (m n : Nat) :
    tr K (cgl K a b m (n + 1)) = K.add (X K a b (m + n + n + 2)) (K.mul (K.mul a b) (tr K (cgl K a b m n))) := by
  show tr K (rts K a b (m + n + n + 2) 0 ++ (cgl K a b m n).map (K.mul (K.mul a b))) = _
  rw [tr_app, tr_map, rts_chi]; rfl
end

end LibEsymChiBridge2

#print axioms LibEsymChiBridge2.pow_chi
#print axioms LibEsymChiBridge2.Tq_rec
#print axioms LibEsymChiBridge2.tr_pl
#print axioms LibEsymChiBridge2.sym2_chi
#print axioms LibEsymChiBridge2.alt2_chi
#print axioms LibEsymChiBridge2.cg_chi
#print axioms LibEsymChiBridge2.cgl_chi_succ
