/-
  lang/HenselDegSeq — the degree-preserving Hensel lifting as a sequence (P2d-0.c2''). A state at level k holds a monic
  first factor g1 ++ [1] of fixed degree r, a second factor G2 and explicit error terms (lists, no choice) with
      g = G1 G2 + m^(k+1) e + H f,       a G1 + b G2 = 1 + m d + H t      (in polRing, found/Mot60),
  with a, b fixed. One step (lang/HenselDeg) gives the state at level k + 1; the first factors of consecutive
  levels differ by m^(k+1) ρ_k (coefficientwise), and every level keeps degree r.
    hb_alg           the Bezout relation after a step (any commutative ring)
    DSt, rhoOf, qOf  states and the remainder/quotient of b e by G1
    dStep            the next state;  dStep_hg, dStep_hb  its two identities
    dSeq             the sequence from a state at level 0;  dSeq_len  degree kept;  dSeq_g1  the correction
  Lean 4 core plus lang/HenselDeg; proofs by hand (lib_ring), no axioms.
-/
import lang.HenselDeg

namespace HenselDegSeq

open DetChain LibRing HenselDeg
open Found.Mot58 (addR scal mulR)
open Found.Mot60 (ZTest PolT mk polRing mk_val)

/-- the Bezout relation after one step (any commutative ring), P = CQ·CM. -/
theorem hb_alg {S : Type} (K : CRing S) (A B X1 X2 Rh Y CQ CM CH D T P : S) (hP : P = K.mul CQ CM)
    (hb : K.add (K.mul A X1) (K.mul B X2) = K.add K.one (K.add (K.mul CM D) (K.mul CH T))) :
    K.add (K.mul A (K.add X1 (K.mul P Rh))) (K.mul B (K.add X2 (K.mul P Y)))
      = K.add K.one (K.add (K.mul CM (K.add D (K.mul CQ (K.add (K.mul A Rh) (K.mul B Y))))) (K.mul CH T)) := by
  subst hP
  calc _ = K.add (K.add (K.mul A X1) (K.mul B X2)) (K.mul (K.mul CQ CM) (K.add (K.mul A Rh) (K.mul B Y))) := by
        lib_ring
    _ = _ := by rw [hb]; lib_ring

section
variable {R : Type} (K : CRing R) (Z : ZTest K)

/-- a lifting state at level k: G1 = g1 ++ [1] monic of degree r. -/
structure DSt (g a b : List R) (m H : R) (r k : Nat) where
  g1 : List R
  len : g1.length = r
  G2 : List R
  e : List R
  f : List R
  d : List R
  t : List R
  hg : mk K Z g = (polRing K Z).add ((polRing K Z).mul (mk K Z (g1 ++ [K.one])) (mk K Z G2))
    ((polRing K Z).add ((polRing K Z).mul (mk K Z [pw K m (k + 1)]) (mk K Z e))
      ((polRing K Z).mul (mk K Z [H]) (mk K Z f)))
  hb : (polRing K Z).add ((polRing K Z).mul (mk K Z a) (mk K Z (g1 ++ [K.one])))
      ((polRing K Z).mul (mk K Z b) (mk K Z G2))
    = (polRing K Z).add (polRing K Z).one ((polRing K Z).add ((polRing K Z).mul (mk K Z [m]) (mk K Z d))
      ((polRing K Z).mul (mk K Z [H]) (mk K Z t)))

variable {K Z}
variable {g a b : List R} {m H : R} {r k : Nat}

/-- the remainder of b e modulo G1. -/
def rhoOf (S : DSt K Z g a b m H r k) : List R := (MonicDiv.divM K S.g1 (mulR K b S.e)).2
/-- the quotient of b e by G1. -/
def qOf (S : DSt K Z g a b m H r k) : List R := (MonicDiv.divM K S.g1 (mulR K b S.e)).1

/-- the correction to the second factor, a e + q G2. -/
def yOf (S : DSt K Z g a b m H r k) : List R := addR K (mulR K a S.e) (mulR K (qOf S) S.G2)

/-- Y = a e + q G2 in polRing. -/
def yP (S : DSt K Z g a b m H r k) : PolT K Z :=
  (polRing K Z).add ((polRing K Z).mul (mk K Z a) (mk K Z S.e)) ((polRing K Z).mul (mk K Z (qOf S)) (mk K Z S.G2))

theorem len_rho (S : DSt K Z g a b m H r k) : (scal K (pw K m (k + 1)) (rhoOf S)).length = S.g1.length := by
  rw [len_scal]; exact MonicDiv.divM_len K S.g1 (mulR K b S.e)

theorem hd_of (S : DSt K Z g a b m H r k) :
    (polRing K Z).mul (mk K Z b) (mk K Z S.e)
      = (polRing K Z).add ((polRing K Z).mul (mk K Z (qOf S)) (mk K Z (S.g1 ++ [K.one]))) (mk K Z (rhoOf S)) := by
  rw [← mk_mul, ← mk_mul, ← mk_add]
  exact Found.Mot60.mk_eq K Z _ _ (MonicDiv.divM_ext K S.g1 (mulR K b S.e))

theorem dStep_hg (S : DSt K Z g a b m H r k) :
    mk K Z g = (polRing K Z).add ((polRing K Z).mul
        (mk K Z (addR K S.g1 (scal K (pw K m (k + 1)) (rhoOf S)) ++ [K.one]))
        (mk K Z (addR K S.G2 (scal K (pw K m (k + 1)) (yOf S)))))
      ((polRing K Z).add ((polRing K Z).mul (mk K Z [pw K m (k + 2)])
          ((polRing K Z).add ((polRing K Z).neg ((polRing K Z).mul (mk K Z S.d) (mk K Z S.e)))
            ((polRing K Z).neg ((polRing K Z).mul (mk K Z [pw K m k]) ((polRing K Z).mul (mk K Z (rhoOf S)) (yP S))))))
        ((polRing K Z).mul (mk K Z [H]) ((polRing K Z).add (mk K Z S.f)
          ((polRing K Z).neg ((polRing K Z).mul (mk K Z [pw K m (k + 1)]) ((polRing K Z).mul (mk K Z S.t) (mk K Z S.e))))))) := by
  rw [← addR_monic K K.one S.g1 _ (len_rho S), mk_add, mk_add, mk_scal, mk_scal]
  show _ = (polRing K Z).add ((polRing K Z).mul
        ((polRing K Z).add (mk K Z (S.g1 ++ [K.one])) ((polRing K Z).mul (mk K Z [pw K m (k + 1)]) (mk K Z (rhoOf S))))
        ((polRing K Z).add (mk K Z S.G2) ((polRing K Z).mul (mk K Z [pw K m (k + 1)])
          (mk K Z (addR K (mulR K a S.e) (mulR K (qOf S) S.G2)))))) _
  rw [mk_add, mk_mul, mk_mul]
  exact step_alg (polRing K Z) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (mk_cmul K Z (pw K m k) m) (mk_cmul K Z (pw K m (k + 1)) m) S.hg S.hb (hd_of S)

theorem dStep_hb (S : DSt K Z g a b m H r k) :
    (polRing K Z).add ((polRing K Z).mul (mk K Z a)
        (mk K Z (addR K S.g1 (scal K (pw K m (k + 1)) (rhoOf S)) ++ [K.one])))
      ((polRing K Z).mul (mk K Z b) (mk K Z (addR K S.G2 (scal K (pw K m (k + 1)) (yOf S)))))
    = (polRing K Z).add (polRing K Z).one ((polRing K Z).add ((polRing K Z).mul (mk K Z [m])
        ((polRing K Z).add (mk K Z S.d) ((polRing K Z).mul (mk K Z [pw K m k])
          ((polRing K Z).add ((polRing K Z).mul (mk K Z a) (mk K Z (rhoOf S)))
            ((polRing K Z).mul (mk K Z b) (yP S))))))
      ((polRing K Z).mul (mk K Z [H]) (mk K Z S.t))) := by
  rw [← addR_monic K K.one S.g1 _ (len_rho S), mk_add, mk_add, mk_scal, mk_scal]
  show (polRing K Z).add ((polRing K Z).mul (mk K Z a)
        ((polRing K Z).add (mk K Z (S.g1 ++ [K.one])) ((polRing K Z).mul (mk K Z [pw K m (k + 1)]) (mk K Z (rhoOf S)))))
      ((polRing K Z).mul (mk K Z b) ((polRing K Z).add (mk K Z S.G2) ((polRing K Z).mul (mk K Z [pw K m (k + 1)])
        (mk K Z (addR K (mulR K a S.e) (mulR K (qOf S) S.G2)))))) = _
  rw [mk_add, mk_mul, mk_mul]
  exact hb_alg (polRing K Z) _ _ _ _ _ _ _ _ _ _ _ _ (mk_cmul K Z (pw K m k) m) S.hb

/-- **one degree-preserving lifting step**. -/
def dStep (S : DSt K Z g a b m H r k) : DSt K Z g a b m H r (k + 1) where
  g1 := addR K S.g1 (scal K (pw K m (k + 1)) (rhoOf S))
  len := (len_addR K _ _ (len_rho S)).trans S.len
  G2 := addR K S.G2 (scal K (pw K m (k + 1)) (yOf S))
  e := ((polRing K Z).add ((polRing K Z).neg ((polRing K Z).mul (mk K Z S.d) (mk K Z S.e)))
      ((polRing K Z).neg ((polRing K Z).mul (mk K Z [pw K m k]) ((polRing K Z).mul (mk K Z (rhoOf S)) (yP S))))).1
  f := ((polRing K Z).add (mk K Z S.f)
      ((polRing K Z).neg ((polRing K Z).mul (mk K Z [pw K m (k + 1)]) ((polRing K Z).mul (mk K Z S.t) (mk K Z S.e))))).1
  d := ((polRing K Z).add (mk K Z S.d) ((polRing K Z).mul (mk K Z [pw K m k])
      ((polRing K Z).add ((polRing K Z).mul (mk K Z a) (mk K Z (rhoOf S))) ((polRing K Z).mul (mk K Z b) (yP S))))).1
  t := S.t
  hg := by rw [mk_val, mk_val]; exact dStep_hg S
  hb := by rw [mk_val]; exact dStep_hb S

/-- the lifting sequence from a state at level 0. -/
def dSeq (S0 : DSt K Z g a b m H r 0) : (k : Nat) → DSt K Z g a b m H r k
  | 0 => S0
  | k + 1 => dStep (dSeq S0 k)

/-- every level keeps the degree r of the first factor. -/
theorem dSeq_len (S0 : DSt K Z g a b m H r 0) (k : Nat) : (dSeq S0 k).g1.length = r := (dSeq S0 k).len

/-- consecutive first factors differ by m^(k+1) ρ_k. -/
theorem dSeq_g1 (S0 : DSt K Z g a b m H r 0) (k : Nat) :
    (dSeq S0 (k + 1)).g1 = addR K (dSeq S0 k).g1 (scal K (pw K m (k + 1)) (rhoOf (dSeq S0 k))) := rfl

end

end HenselDegSeq

#print axioms HenselDegSeq.hb_alg
#print axioms HenselDegSeq.DSt
#print axioms HenselDegSeq.rhoOf
#print axioms HenselDegSeq.qOf
#print axioms HenselDegSeq.yOf
#print axioms HenselDegSeq.yP
#print axioms HenselDegSeq.len_rho
#print axioms HenselDegSeq.hd_of
#print axioms HenselDegSeq.dStep_hg
#print axioms HenselDegSeq.dStep_hb
#print axioms HenselDegSeq.dStep
#print axioms HenselDegSeq.dSeq
#print axioms HenselDegSeq.dSeq_len
#print axioms HenselDegSeq.dSeq_g1
